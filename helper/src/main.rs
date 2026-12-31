//! What the `cronch` tactic asks a node, since Lean has no HTTP client.
//!
//! cronch answer <node URL> <goal> <objects dir> <answer dir>
//!
//! Sends the node an unsigned `solve` of `<goal>`, read from `<objects dir>/<goal>`, as the
//! translator wrote it. A node answers an unsigned `solve` from its store only, by identity, and
//! starts no task. The `solve` carries the objects in `<objects dir>` that the goal links, at any
//! depth, except those a language in the node's descriptor reaches, which the node has already
//! (protocol `docs/2026-12-23-solve-carries-objects.md`). For a goal about a definition of the
//! file, say `double`, that is the definition, so the node can read the goal, keep it and give it
//! a page, though no node has read the file. If the node answers `missing`, listing objects it
//! lacks, the `solve` is sent once more, carrying those objects and every local object they reach
//! too (protocol `docs/2026-12-23-missing-objects.md`). A `solve` larger than the node's descriptor
//! says it takes (protocol `http.md`, Section 3.1) carries nothing instead: a goal about the real
//! numbers links 4 MB of definitions, and a node that has its answer needs none of them. If the node answers with a construction, the goals
//! that construction cites are solved the same way, and so on. An answer may carry the objects its
//! construction reaches (protocol `core.md`, Section 6.1), and every object they reach that neither
//! an answer carried nor `<objects dir>` has is fetched by its CID, one level of links at a time, up to
//! 8 fetches at once. Then `<answer dir>` is written, all at once:
//!
//! - `pairs`: one line `<construction> <goal>` per goal, a cited goal's line before the lines of
//!   the goals that cite it, `<goal>`'s line last (the pairs file of `cronch-compose`);
//! - one file per object the node gave, named by its CID.
//!
//! `cronch one`, with the same arguments, asks for `<goal>` alone: `pairs` has its line only, and
//! the goals its answer cites are the tactic's to find (`Cronch/Local.lean`).
//!
//! It prints `answered <construction>`, or, if the node has no answer for `<goal>` or for a goal its
//! answer cites, the node's reason, such as `unsolved` or `signed/v1:required`, and writes nothing. Nothing here is trusted: the tactic checks
//! the answer with Lean's kernel before it uses it.

use cronch_protocol::http::{Descriptor, WELL_KNOWN};
use cronch_protocol::signed::{self, PerAlgorithm, SecretKey};
use cronch_protocol::{accept, Call, Envelope, Goal, Hash, Object, Outcome, Payload, Reason, Solve};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::exit;
use std::str::FromStr;
use std::sync::atomic::{AtomicUsize, Ordering};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [v] if v == "--version" => println!("cronch {}", env!("CARGO_PKG_VERSION")),
        [cmd] if cmd == "login" => login(API),
        [cmd, api] if cmd == "login" => login(api),
        [cmd] if cmd == "key" => println!("{}", signed::public_key(&own_key().1)),
        [cmd, node, goal, objects, answer] if cmd == "answer" || cmd == "one" => {
            let goal = Hash::from_str(goal).unwrap_or_else(|_| fail(&format!("{goal} isn't a CID")));
            let mut asker = Asker {
                node: node.clone(),
                // Room for every `fetch_many` connection to stay open for the next level: the
                // default keeps 3, so the rest would each start with a new TLS handshake (~0.3 s).
                http: ureq::Agent::config_builder()
                    .max_idle_connections_per_host(FETCHES_AT_ONCE)
                    .build()
                    .into(),
                local: PathBuf::from(objects),
                fetched: BTreeMap::new(),
                answered: BTreeSet::new(),
                pairs: Vec::new(),
                descriptor: None,
                cited: cmd == "answer",
                key: read_key(),
            };
            match asker.answer(&goal) {
                Ok(None) => {
                    write(&asker, Path::new(answer));
                    println!("answered {}", asker.pairs.last().expect("an answer").0);
                }
                Ok(Some(why)) => println!("{}", why.as_str()),
                Err(why) => fail(&why),
            }
        }
        _ => {
            eprintln!("usage: cronch answer <node URL> <goal> <objects dir> <answer dir>");
            eprintln!("       cronch login [<API URL>]");
            eprintln!("       cronch key");
            exit(2);
        }
    }
}

struct Asker {
    node: String,
    /// One HTTP client for every call, so they share a connection: a new TLS handshake per call
    /// took ~0.3 s, and a stored answer's linked objects are fetched one call each.
    http: ureq::Agent,
    /// The objects the tactic's translation wrote.
    local: PathBuf,
    /// The objects the node gave, carried by an answer or fetched, by CID.
    fetched: BTreeMap<Hash, Vec<u8>>,
    /// The goals already answered or being answered.
    answered: BTreeSet<Hash>,
    /// `(construction, goal)`, cited goals first.
    pairs: Vec<(Hash, Hash)>,
    /// The languages in the node's descriptor and the largest message it takes, once read: none
    /// and any if it has no descriptor.
    descriptor: Option<(BTreeSet<Hash>, u64)>,
    /// Whether to ask for the goals an answer cites too: `answer`, not `one`.
    cited: bool,
    /// The key that signs every call, from `cronch login`; none if the user hasn't logged in.
    key: Option<SecretKey>,
}

impl Asker {
    /// None if `goal` and every goal its answer cites, recursively, have answers, or else the
    /// node's reason for the first that has none. A goal that cites itself, directly or not, ends
    /// here too; the kernel then refuses the answer.
    fn answer(&mut self, goal: &Hash) -> Result<Option<Reason>, String> {
        if !self.answered.insert(*goal) {
            return Ok(None);
        }
        let Object::Goal(g) = self.object(goal)? else {
            return Err(format!("{goal} isn't a goal"));
        };
        let mut carried = self.carried(goal)?;
        if !self.takes(goal, &g, &carried)? {
            carried.clear();
        }
        let mut outcome = self.solve(goal, &g, carried.clone())?;
        if let Outcome::Failure(f) = &outcome {
            // A malformed `missing` is discarded, as `unsolved`.
            if let Some(Ok(lacks)) = f.lacks() {
                match self.resend(&carried, &lacks)? {
                    Some(more) if self.takes(goal, &g, &more)? => outcome = self.solve(goal, &g, more)?,
                    _ => return Ok(Some(Reason::Missing)),
                }
            }
        }
        let construction = match outcome {
            Outcome::Object(o @ Object::Construction(_)) => o,
            Outcome::Object(_) => return Err(format!("the node answered {goal} with no construction")),
            Outcome::Failure(f) => return Ok(Some(f.reason)),
            _ => return Ok(Some(Reason::Unsolved)),
        };
        let bytes = construction.encode();
        let c = Hash::of(&bytes);
        self.fetched.insert(c, bytes);
        let links = if self.cited { construction.links() } else { Vec::new().into_iter().collect() };
        self.fetch_many(&links)?;
        for link in links {
            if let Object::Goal(_) = self.object(&link)? {
                if let Some(why) = self.answer(&link)? {
                    return Ok(Some(why));
                }
            }
        }
        self.reach(&construction)?;
        self.pairs.push((c, *goal));
        Ok(None)
    }

    /// The node's answer to a `solve` of `goal` carrying `objects`.
    fn solve(&mut self, h: &Hash, goal: &Goal, objects: Vec<Object>) -> Result<Outcome, String> {
        let (outcome, carried) = self.call(solve_call(h, goal, objects)?)?;
        self.keep(carried);
        Ok(outcome)
    }

    /// Whether the node takes a message as large as a `solve` of `goal` carrying `objects`.
    fn takes(&mut self, h: &Hash, goal: &Goal, objects: &[Object]) -> Result<bool, String> {
        let call = solve_call(h, goal, objects.to_vec())?;
        let size = Envelope::new(vec![0; NONCE], Payload::Call(call)).encode().len();
        Ok(size as u64 <= self.descriptor().1)
    }

    /// What to carry when the node answered `missing` with `lacks`: `carried`, each listed object,
    /// and every local object a listed object reaches. A node that lacks an object its language
    /// reaches doesn't have that language's objects, so none of them is left out here but the
    /// languages themselves. `None` if a listed object isn't local, or was carried already: one
    /// more `solve` wouldn't get it the object.
    fn resend(&mut self, carried: &[Object], lacks: &BTreeSet<Hash>) -> Result<Option<Vec<Object>>, String> {
        let sent: BTreeSet<Hash> = carried.iter().map(Object::content_hash).collect();
        if lacks.iter().any(|h| sent.contains(h)) {
            return Ok(None);
        }
        let languages = self.descriptor().0.clone();
        let mut more = carried.to_vec();
        let mut todo: Vec<Hash> = lacks.iter().copied().collect();
        let mut seen = sent;
        while let Some(h) = todo.pop() {
            if languages.contains(&h) || !seen.insert(h) {
                continue;
            }
            match self.local(&h)? {
                Some(o) => {
                    todo.extend(o.links());
                    more.push(o);
                }
                None if lacks.contains(&h) => return Ok(None),
                None => {}
            }
        }
        Ok(Some(more))
    }

    /// The objects in `local` that `goal` reaches, except `goal` and the objects a language of the
    /// node reaches. Empty if `goal` isn't local: then it came from the node.
    fn carried(&mut self, goal: &Hash) -> Result<Vec<Object>, String> {
        let languages: Vec<Hash> = self.descriptor().0.iter().copied().collect();
        let known = self.local_reach(languages);
        let Some(g) = self.local(goal)? else { return Ok(Vec::new()) };
        let mut carried = Vec::new();
        for h in self.local_reach(g.links()) {
            if !known.contains(&h) {
                carried.extend(self.local(&h)?);
            }
        }
        Ok(carried)
    }

    /// `from` and every object they reach through objects in `local`.
    fn local_reach(&self, from: Vec<Hash>) -> BTreeSet<Hash> {
        let mut todo = from;
        let mut seen = BTreeSet::new();
        while let Some(h) = todo.pop() {
            if seen.insert(h) {
                if let Ok(Some(o)) = self.local(&h) {
                    todo.extend(o.links());
                }
            }
        }
        seen
    }

    /// The object `h` in `local`, if it's there.
    fn local(&self, h: &Hash) -> Result<Option<Object>, String> {
        let Ok(bytes) = std::fs::read(self.local.join(h.to_string())) else { return Ok(None) };
        if Hash::of(&bytes) != *h {
            return Err(format!("the object given for {h} is another object"));
        }
        Object::decode(&bytes).map(Some).map_err(|e| format!("{h}: {e:?}"))
    }

    /// The languages the node's descriptor lists and the largest message it takes, read once from
    /// `/.well-known/cronch` at the node's origin. A node with no descriptor lists no language, so
    /// the solve carries every object.
    fn descriptor(&mut self) -> &(BTreeSet<Hash>, u64) {
        if self.descriptor.is_none() {
            let url = format!("{}{WELL_KNOWN}", origin(&self.node));
            let descriptor = self.http.get(&url)
                .call()
                .ok()
                .and_then(|mut r| r.body_mut().with_config().limit(1 << 20).read_to_vec().ok())
                .and_then(|b| Descriptor::decode(&b).ok())
                .map(|d| (d.languages().clone(), d.max_message_bytes()))
                .unwrap_or((BTreeSet::new(), u64::MAX));
            self.descriptor = Some(descriptor);
        }
        self.descriptor.as_ref().expect("read above")
    }

    /// Fetches every object `from` reaches that is neither local nor fetched yet, one level of links
    /// at a time, each level with `fetch_many`.
    fn reach(&mut self, from: &Object) -> Result<(), String> {
        let mut seen = BTreeSet::new();
        let mut level: BTreeSet<Hash> = from.links().into_iter().collect();
        while !level.is_empty() {
            self.fetch_many(&level)?;
            seen.extend(level.iter().copied());
            let mut next = BTreeSet::new();
            for h in &level {
                next.extend(self.object(h)?.links().into_iter().filter(|l| !seen.contains(l)));
            }
            level = next;
        }
        Ok(())
    }

    /// Fetches each of `hashes` that is neither local nor fetched yet, up to `FETCHES_AT_ONCE` calls
    /// at a time, all on `http`'s connections. Every fetch goes through here: one round trip is
    /// ~0.1 s, and a stored answer links ~25 objects, ~3 s one after another. An error is the first
    /// failed fetch's, in `hashes`' order.
    fn fetch_many<'a>(&mut self, hashes: impl IntoIterator<Item = &'a Hash>) -> Result<(), String> {
        let mut todo = Vec::new();
        for h in hashes {
            if !self.fetched.contains_key(h) && self.local(h)?.is_none() && !todo.contains(h) {
                todo.push(*h);
            }
        }
        let next = AtomicUsize::new(0);
        let this = &*self;
        let mut done: Vec<_> = std::thread::scope(|s| {
            let workers: Vec<_> = (0..FETCHES_AT_ONCE.min(todo.len()))
                .map(|_| s.spawn(|| {
                    let mut done = Vec::new();
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some(h) = todo.get(i) else { return done };
                        done.push((i, this.call(Call::Fetch(*h))));
                    }
                }))
                .collect();
            workers.into_iter().flat_map(|w| w.join().expect("a fetch doesn't panic")).collect()
        });
        done.sort_by_key(|(i, _)| *i);
        for (i, result) in done {
            let h = todo[i];
            let (outcome, carried) = result?;
            self.keep(carried);
            let Outcome::Object(o) = outcome else {
                return Err(format!("the node doesn't serve {h}, which its answer links"));
            };
            self.fetched.insert(h, o.encode());
        }
        Ok(())
    }

    /// Keeps `objects`, each under the CID of its bytes.
    fn keep(&mut self, objects: Vec<Object>) {
        for object in objects {
            let bytes = object.encode();
            self.fetched.insert(Hash::of(&bytes), bytes);
        }
    }

    /// The object `h`: local, fetched already, or fetched now.
    fn object(&mut self, h: &Hash) -> Result<Object, String> {
        if let Some(o) = self.local(h)? {
            return Ok(o);
        }
        self.fetch_many([h])?;
        let bytes = &self.fetched[h];
        if Hash::of(bytes) != *h {
            return Err(format!("the object given for {h} is another object"));
        }
        Object::decode(bytes).map_err(|e| format!("{h}: {e:?}"))
    }

    /// The node's answer to `call`, signed with the login's key if there is one, and the objects
    /// the response carries: `Envelope::decode` has refused any its result doesn't reach.
    fn call(&self, call: Call) -> Result<(Outcome, Vec<Object>), String> {
        let mut nonce = [0u8; NONCE];
        getrandom::fill(&mut nonce).map_err(|e| e.to_string())?;
        let mut request = Envelope::new(nonce.to_vec(), Payload::Call(call));
        if let Some(key) = &self.key {
            signed::sign(&mut request, key, None, true).ok_or("couldn't sign the call")?;
        }
        let mut reply = self.http.post(&self.node)
            .header("content-type", "application/cbor")
            .send(&request.encode()[..])
            .map_err(|e| format!("{}: {e}", self.node))?;
        let body = reply.body_mut().with_config().limit(16 << 20).read_to_vec()
            .map_err(|e| format!("{}: {e}", self.node))?;
        let Payload::Response(response) = Envelope::decode(&body)
            .map_err(|e| format!("{}: {e:?}", self.node))?
            .payload
        else {
            return Err(format!("{} answered with no response", self.node));
        };
        let outcome = accept(&request, &response)
            .cloned()
            .map_err(|m| format!("{} answered another call ({m:?})", self.node))?;
        Ok((outcome, response.objects().to_vec()))
    }
}

/// Where `cronch login` registers the key by default.
const API: &str = "https://api.cronch.org";

/// The file holding the login's secret key: `$CRONCH_KEY`, or `cronch/key` in the user's config
/// directory (`%APPDATA%` on Windows, `$XDG_CONFIG_HOME` or `~/.config` elsewhere). It is outside
/// any project, so it can't be committed with one.
fn key_path() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("CRONCH_KEY") {
        return Some(PathBuf::from(p));
    }
    let config = std::env::var_os("APPDATA")
        .or_else(|| std::env::var_os("XDG_CONFIG_HOME"))
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".config")))?;
    Some(config.join("cronch").join("key"))
}

/// The login's secret key, written by `cronch login`: one line per algorithm, its name and its
/// 32-byte seed in hex. None if there's no such file; one that can't be read or parsed fails, since
/// carrying on unsigned would get only `signed/v1:required`.
fn read_key() -> Option<SecretKey> {
    let path = key_path()?;
    let text = match std::fs::read_to_string(&path) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return None,
        Err(e) => fail(&format!("{}: {e}", path.display())),
    };
    let mut seeds = BTreeMap::new();
    for line in text.lines().filter(|l| !l.trim().is_empty()) {
        let (name, hex) = line.split_once(' ').unwrap_or((line, ""));
        let seed = unhex(hex.trim()).unwrap_or_else(|| fail(&format!("{}: bad seed for {name}", path.display())));
        seeds.insert(name.to_string(), seed);
    }
    PerAlgorithm::new(seeds.get("ed25519").copied(), seeds.get("ml-dsa-65").copied())
        .or_else(|| fail(&format!("{}: no key in it", path.display())))
}

fn unhex(s: &str) -> Option<[u8; 32]> {
    let mut out = [0u8; 32];
    if s.len() != 64 {
        return None;
    }
    for (i, b) in out.iter_mut().enumerate() {
        *b = u8::from_str_radix(s.get(2 * i..2 * i + 2)?, 16).ok()?;
    }
    Some(out)
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// `cronch key` prints this machine's public key, made first if there is none, in `signed/v1`'s
/// text form: what an agent signed in to cronch.org's MCP registers with `register_key`, in place
/// of `cronch login`.
///
/// `cronch login`: makes a key on this machine, unless there is one, and registers its public half
/// to the user named by an API key from cronch.org/app (`POST /keys`), read from `$CRONCH_API_KEY`
/// or the first line of standard input. The API key is used once and not kept. Logging in again
/// registers the same key, which changes nothing.
fn login(api: &str) {
    let (path, key) = own_key();
    let api_key = std::env::var("CRONCH_API_KEY").ok().filter(|k| !k.is_empty()).unwrap_or_else(|| {
        eprintln!("Paste an API key from https://cronch.org/app, then press Enter:");
        let mut line = String::new();
        std::io::stdin().read_line(&mut line).unwrap_or_else(|e| fail(&e.to_string()));
        line.trim().to_string()
    });
    let public = signed::public_key(&key).to_string();
    let body = format!("{{\"key\":\"{public}\"}}");
    let url = format!("{}/keys", api.trim_end_matches('/'));
    match ureq::post(&url)
        .header("authorization", &format!("Bearer {api_key}"))
        .header("content-type", "application/json")
        .send(body.as_bytes())
    {
        Ok(_) => println!("logged in: `by cronch` now signs its calls with the key in {}", path.display()),
        Err(ureq::Error::StatusCode(401)) => fail("that API key wasn't accepted: make one at https://cronch.org/app"),
        Err(ureq::Error::StatusCode(409)) => fail(&format!("another account holds the key in {}, or yours has 16 keys", path.display())),
        Err(e) => fail(&format!("{url}: {e}")),
    }
}

/// This machine's key file and its key, made there first if there is none.
fn own_key() -> (PathBuf, SecretKey) {
    let path = key_path().unwrap_or_else(|| fail("no config directory: set CRONCH_KEY to a file path"));
    let key = read_key().unwrap_or_else(|| {
        let mut ed25519 = [0u8; 32];
        let mut ml_dsa_65 = [0u8; 32];
        getrandom::fill(&mut ed25519).and_then(|_| getrandom::fill(&mut ml_dsa_65))
            .unwrap_or_else(|e| fail(&e.to_string()));
        let text = format!("ed25519 {}\nml-dsa-65 {}\n", hex(&ed25519), hex(&ml_dsa_65));
        if let Some(dir) = path.parent() {
            std::fs::create_dir_all(dir).unwrap_or_else(|e| fail(&format!("{}: {e}", dir.display())));
        }
        write_private(&path, text.as_bytes());
        PerAlgorithm::new(Some(ed25519), Some(ml_dsa_65)).expect("two seeds")
    });
    (path, key)
}

/// Writes `bytes` to `path`, readable only by its owner where the system has such modes.
fn write_private(path: &Path, bytes: &[u8]) {
    use std::io::Write;
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    let mut file = options.open(path).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
    file.write_all(bytes).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
}

/// The size of a request's nonce.
const NONCE: usize = 16;

/// How many fetches `fetch_many` runs at once.
const FETCHES_AT_ONCE: usize = 8;

/// A `solve` of `goal`, whose hash is `h`, carrying `objects`.
fn solve_call(h: &Hash, goal: &Goal, objects: Vec<Object>) -> Result<Call, String> {
    Solve::carrying(goal.clone(), objects).map(Call::Solve).map_err(|e| format!("{h}: {e:?}"))
}

/// `scheme://authority` of `url`.
fn origin(url: &str) -> &str {
    let start = url.find("://").map_or(0, |i| i + 3);
    url[start..].find('/').map_or(url, |i| &url[..start + i])
}

/// Writes the answer into a new directory beside `dir`, then renames it to `dir`, so a build never
/// sees half an answer.
fn write(asker: &Asker, dir: &Path) {
    let part = dir.with_extension("part");
    let _ = std::fs::remove_dir_all(&part);
    std::fs::create_dir_all(&part).unwrap_or_else(|e| fail(&format!("{}: {e}", part.display())));
    let pairs: String = asker.pairs.iter().map(|(c, g)| format!("{c} {g}\n")).collect();
    let mut files = vec![("pairs".to_string(), pairs.into_bytes())];
    files.extend(asker.fetched.iter().map(|(h, b)| (h.to_string(), b.clone())));
    for (name, bytes) in files {
        std::fs::write(part.join(&name), bytes)
            .unwrap_or_else(|e| fail(&format!("{}: {e}", part.join(&name).display())));
    }
    let _ = std::fs::remove_dir_all(dir);
    std::fs::rename(&part, dir).unwrap_or_else(|e| fail(&format!("{}: {e}", dir.display())));
}

fn fail(why: &str) -> ! {
    eprintln!("cronch: {why}");
    exit(1)
}
