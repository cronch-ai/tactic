//! What the `cronch` tactic asks a node, since Lean has no HTTP client.
//!
//! cronch answer <node URL> <goal> <objects dir> <answer dir>
//!
//! Sends the node an unsigned `solve` of `<goal>`, read from `<objects dir>/<goal>`, as the
//! translator wrote it. A node answers an unsigned `solve` from its store only, by identity, and
//! starts no task. If it answers with a construction, the goals that construction cites are
//! solved the same way, and so on, and every object they reach that `<objects dir>` lacks is
//! fetched by its CID. Then `<answer dir>` is written, all at once:
//!
//! - `pairs`: one line `<construction> <goal>` per goal, a cited goal's line before the lines of
//!   the goals that cite it, `<goal>`'s line last (the pairs file of `cronch-compose`);
//! - one file per object fetched, named by its CID.
//!
//! It prints `answered <construction>`, or `unsolved` and writes nothing if the node has no
//! answer for `<goal>` or for a goal its answer cites. Nothing here is trusted: the tactic checks
//! the answer with Lean's kernel before it uses it.
//!
//! cronch bounty <node URL> <goal> <objects dir> <request file> <key file> <unit> <amount> <checker>...
//!
//! Posts a bounty of `<amount>` of `<unit>` for `<goal>` on the node's log (`exchange/v1`): a
//! `solve` signed with the key in `<key file>`, whose offer names the log the node's descriptor
//! lists, the node as holder, and, for the goal's language, the rule that all of `<checker>`s
//! pass. The node answers with the log's entry; `<request file>` is then written:
//! `bounty <log> <entry> <unit> <amount>`, and printed.
//!
//! cronch task <node URL> <goal> <objects dir> <request file> <key file> <unit> <amount> <timeout ms>
//!
//! Starts a private task: a `solve` of `<goal>` signed with the key in `<key file>`, which offers
//! a job (`jobs/v1`), limits it to `<amount>` of `<unit>` (`budget/v1`, the unit required, so a
//! node that doesn't count it refuses rather than runs unlimited) and to `<timeout ms>`
//! (`deadline/v1`). `<request file>` is then written, `task <job id in hex> <unit> <amount> <timeout ms>`,
//! and printed.
//!
//! cronch poll <node URL> <goal> <objects dir> <request file> <key file> <answer dir>
//!
//! Asks the node about the task in `<request file>`. Prints `running`, or `failed <reason>`, or,
//! once the job has a construction, writes `<answer dir>` as `answer` does, with that
//! construction as `<goal>`'s answer, and prints `answered <construction>`.
//!
//! A missing `<key file>` is made: a new key with both of `signed/v1`'s algorithms. Every
//! response to a signed call must be signed by a key the node's descriptor lists.

use cronch_protocol::budget::Budget;
use cronch_protocol::exchange::{self, Offer, Posting, Rule};
use cronch_protocol::http::Descriptor;
use cronch_protocol::jobs::{self, JobCall, JobId, JobResult, Status};
use cronch_protocol::signed::{self, SecretKey};
use cronch_protocol::{accept, Call, Deadline, Envelope, Hash, Object, Outcome, Payload};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::exit;
use std::str::FromStr;

const USAGE: &str = "usage:
  cronch answer <node URL> <goal> <objects dir> <answer dir>
  cronch bounty <node URL> <goal> <objects dir> <request file> <key file> <unit> <amount> <checker>...
  cronch task <node URL> <goal> <objects dir> <request file> <key file> <unit> <amount> <timeout ms>
  cronch poll <node URL> <goal> <objects dir> <request file> <key file> <answer dir>";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args.as_slice() {
        ["--version"] => println!("cronch {}", env!("CARGO_PKG_VERSION")),
        ["answer", node, goal, objects, answer] => {
            let mut asker = Asker::new(node, objects);
            finish(asker.answer(&cid(goal), None), &asker, answer);
        }
        ["bounty", node, goal, objects, request, key, unit, amount, checkers @ ..]
            if !checkers.is_empty() =>
        {
            let asker = Asker::new(node, objects);
            let checkers = checkers.iter().map(|c| cid(c)).collect();
            let line = asker
                .bounty(&cid(goal), &load_key(key), unit, number(amount), checkers)
                .unwrap_or_else(|why| fail(&why));
            record(request, &line);
        }
        ["task", node, goal, objects, request, key, unit, amount, timeout] => {
            let asker = Asker::new(node, objects);
            let line = asker
                .task(
                    &cid(goal),
                    &load_key(key),
                    unit,
                    number(amount),
                    number(timeout),
                )
                .unwrap_or_else(|why| fail(&why));
            record(request, &line);
        }
        ["poll", node, goal, objects, request, key, answer] => {
            let mut asker = Asker::new(node, objects);
            let text = std::fs::read_to_string(request)
                .unwrap_or_else(|e| fail(&format!("{request}: {e}")));
            let id = match text.split_whitespace().collect::<Vec<_>>().as_slice() {
                ["task", id, ..] => id.to_string(),
                _ => fail(&format!("{request} names no task")),
            };
            let id = hex(&id)
                .and_then(JobId::new)
                .unwrap_or_else(|| fail(&format!("{request}: not a job id")));
            match asker
                .poll(&id, &load_key(key))
                .unwrap_or_else(|why| fail(&why))
            {
                Status::Running(None) => println!("running"),
                Status::Failed(f) => println!("failed {}", f.reason.as_str()),
                Status::Running(Some(head)) | Status::Finished(head) => {
                    let construction = match asker.call(Call::Fetch(head)) {
                        Ok(Outcome::Object(o @ Object::Construction(_))) => o,
                        Ok(_) => fail(&format!(
                            "the node doesn't serve the job's construction {head}"
                        )),
                        Err(why) => fail(&why),
                    };
                    finish(asker.answer(&cid(goal), Some(construction)), &asker, answer);
                }
            }
        }
        _ => {
            eprintln!("{USAGE}");
            exit(2);
        }
    }
}

fn finish(answered: Result<bool, String>, asker: &Asker, answer: &str) {
    match answered {
        Ok(true) => {
            write(asker, Path::new(answer));
            println!("answered {}", asker.pairs.last().expect("an answer").0);
        }
        Ok(false) => println!("unsolved"),
        Err(why) => fail(&why),
    }
}

struct Asker {
    node: String,
    /// The objects the tactic's translation wrote.
    local: PathBuf,
    /// The objects fetched from the node, by CID.
    fetched: BTreeMap<Hash, Vec<u8>>,
    /// The goals already answered or being answered.
    answered: BTreeSet<Hash>,
    /// `(construction, goal)`, cited goals first.
    pairs: Vec<(Hash, Hash)>,
}

impl Asker {
    fn new(node: &str, objects: &str) -> Asker {
        Asker {
            node: node.to_string(),
            local: PathBuf::from(objects),
            fetched: BTreeMap::new(),
            answered: BTreeSet::new(),
            pairs: Vec::new(),
        }
    }

    /// Whether `goal` and every goal its answer cites, recursively, have answers. `goal`'s answer
    /// is `given` if there is one, else asked for. A goal that cites itself, directly or not, ends
    /// here too; the kernel then refuses the answer.
    fn answer(&mut self, goal: &Hash, given: Option<Object>) -> Result<bool, String> {
        if !self.answered.insert(*goal) {
            return Ok(true);
        }
        let Object::Goal(g) = self.object(goal)? else {
            return Err(format!("{goal} isn't a goal"));
        };
        let construction = match given {
            Some(c) => c,
            None => match self.call(Call::Solve(g))? {
                Outcome::Object(o @ Object::Construction(_)) => o,
                Outcome::Object(_) => {
                    return Err(format!("the node answered {goal} with no construction"))
                }
                _ => return Ok(false),
            },
        };
        let bytes = construction.encode();
        let c = Hash::of(&bytes);
        self.fetched.insert(c, bytes);
        for link in construction.links() {
            if let Object::Goal(_) = self.object(&link)? {
                if !self.answer(&link, None)? {
                    return Ok(false);
                }
            }
        }
        self.reach(&construction)?;
        self.pairs.push((c, *goal));
        Ok(true)
    }

    /// Posts the bounty and returns the line to record.
    fn bounty(
        &self,
        goal: &Hash,
        key: &SecretKey,
        unit: &str,
        amount: u64,
        checkers: BTreeSet<Hash>,
    ) -> Result<String, String> {
        let g = self.goal(goal)?;
        let node = self.descriptor()?;
        let log = *node
            .logs()
            .iter()
            .next()
            .ok_or(format!("{} hosts no bounty log", self.node))?;
        let rule = Rule::All(checkers);
        let posting = Posting {
            holder: self.did()?,
            log,
            checkers: BTreeMap::from([(g.language, rule)]),
            expiry: None,
        };
        let offer = Offer::bounty(unit, amount, posting).ok_or(format!("{unit} isn't a unit"))?;
        let audience = *node.keys().iter().next().ok_or("the node lists no key")?;
        let request = offer
            .envelope(g, nonce()?, key, Some(audience))
            .ok_or("couldn't sign the offer")?;
        let response = self.send(&request, &node, key)?;
        match exchange::accept_entry(&request, &response) {
            Ok(Some(entry)) => Ok(format!("bounty {log} {} {unit} {amount}", entry.hash())),
            Ok(None) => Err(format!(
                "{} didn't post it: {}",
                self.node,
                outcome_of(&response)
            )),
            Err(d) => Err(format!("{} answered another call ({d:?})", self.node)),
        }
    }

    /// Starts the task and returns the line to record.
    fn task(
        &self,
        goal: &Hash,
        key: &SecretKey,
        unit: &str,
        amount: u64,
        timeout_ms: u64,
    ) -> Result<String, String> {
        let g = self.goal(goal)?;
        let node = self.descriptor()?;
        let mut request = jobs::solve_accepting_job(nonce()?, g);
        Budget::new(BTreeMap::from([(unit.to_string(), amount)]))
            .ok_or(format!("{unit} isn't a unit"))?
            .attach(&mut request, true, &[unit]);
        Deadline::from_millis(timeout_ms)
            .ok_or("a timeout of 0")?
            .attach(&mut request, true);
        let audience = *node.keys().iter().next().ok_or("the node lists no key")?;
        signed::sign(&mut request, key, Some(audience), true).ok_or("couldn't sign the task")?;
        let response = self.send(&request, &node, key)?;
        let outcome = job_outcome(&request, &response, &self.node)?;
        match JobResult::of(outcome) {
            Ok(Some(JobResult::Job(id))) => Ok(format!(
                "task {} {unit} {amount} {timeout_ms}",
                to_hex(id.as_bytes())
            )),
            _ => Err(format!(
                "{} started no job: {}",
                self.node,
                outcome_of(&response)
            )),
        }
    }

    /// The task's status.
    fn poll(&self, id: &JobId, key: &SecretKey) -> Result<Status, String> {
        let node = self.descriptor()?;
        let mut request =
            Envelope::new(nonce()?, Payload::Call(JobCall::Poll(id.clone()).to_call()));
        let audience = *node.keys().iter().next().ok_or("the node lists no key")?;
        signed::sign(&mut request, key, Some(audience), true).ok_or("couldn't sign the poll")?;
        let response = self.send(&request, &node, key)?;
        let outcome = job_outcome(&request, &response, &self.node)?;
        match JobResult::of(outcome) {
            Ok(Some(JobResult::Status(s))) => Ok(s),
            _ => Err(format!(
                "{} gave no status: {}",
                self.node,
                outcome_of(&response)
            )),
        }
    }

    fn goal(&self, goal: &Hash) -> Result<cronch_protocol::Goal, String> {
        let bytes =
            std::fs::read(self.local.join(goal.to_string())).map_err(|e| format!("{goal}: {e}"))?;
        match Object::decode(&bytes).map_err(|e| format!("{goal}: {e:?}"))? {
            Object::Goal(g) if Hash::of(&bytes) == *goal => Ok(g),
            _ => Err(format!("{goal} isn't a goal")),
        }
    }

    /// The node's descriptor, at `/.well-known/cronch` of its URL's origin.
    fn descriptor(&self) -> Result<Descriptor, String> {
        let url = format!("{}/.well-known/cronch", self.origin()?);
        let mut reply = ureq::get(&url).call().map_err(|e| format!("{url}: {e}"))?;
        let body = reply
            .body_mut()
            .read_to_vec()
            .map_err(|e| format!("{url}: {e}"))?;
        Descriptor::decode(&body).map_err(|e| format!("{url}: {e:?}"))
    }

    fn origin(&self) -> Result<&str, String> {
        let rest = self
            .node
            .split_once("://")
            .ok_or(format!("{} isn't a URL", self.node))?
            .1;
        let end = self.node.len() - rest.len() + rest.find('/').unwrap_or(rest.len());
        Ok(&self.node[..end])
    }

    /// The node as a party: `did:web` of its URL's host, a port's `:` encoded as `%3A`.
    fn did(&self) -> Result<String, String> {
        let origin = self.origin()?;
        let host = &origin[origin.find("://").expect("a URL") + 3..];
        Ok(format!("did:web:{}", host.replace(':', "%3A")))
    }

    /// Fetches every object `from` reaches that is neither local nor fetched yet.
    fn reach(&mut self, from: &Object) -> Result<(), String> {
        let mut todo = from.links();
        let mut seen = BTreeSet::new();
        while let Some(h) = todo.pop() {
            if seen.insert(h) {
                todo.extend(self.object(&h)?.links());
            }
        }
        Ok(())
    }

    /// The object `h`: local, fetched already, or fetched now.
    fn object(&mut self, h: &Hash) -> Result<Object, String> {
        let bytes = match std::fs::read(self.local.join(h.to_string())) {
            Ok(b) => b,
            Err(_) => match self.fetched.get(h) {
                Some(b) => b.clone(),
                None => {
                    let Outcome::Object(o) = self.call(Call::Fetch(*h))? else {
                        return Err(format!(
                            "the node doesn't serve {h}, which its answer links"
                        ));
                    };
                    let b = o.encode();
                    self.fetched.insert(*h, b.clone());
                    b
                }
            },
        };
        if Hash::of(&bytes) != *h {
            return Err(format!("the object given for {h} is another object"));
        }
        Object::decode(&bytes).map_err(|e| format!("{h}: {e:?}"))
    }

    /// The node's answer to `call`, sent unsigned.
    fn call(&self, call: Call) -> Result<Outcome, String> {
        let request = Envelope::new(nonce()?, Payload::Call(call));
        let Payload::Response(response) = self.post(&request)?.payload else {
            return Err(format!("{} answered with no response", self.node));
        };
        accept(&request, &response)
            .cloned()
            .map_err(|m| format!("{} answered another call ({m:?})", self.node))
    }

    /// The node's response to the signed `request`, which must be signed by a key `node` lists.
    fn send(
        &self,
        request: &Envelope,
        node: &Descriptor,
        key: &SecretKey,
    ) -> Result<Envelope, String> {
        let response = self.post(request)?;
        match signed::verify(&response, &[signed::public_key(key)]) {
            Ok(Some(k)) if node.keys().contains(&k) => Ok(response),
            _ => Err(format!("{}'s response isn't signed by its key", self.node)),
        }
    }

    fn post(&self, request: &Envelope) -> Result<Envelope, String> {
        let mut reply = ureq::post(&self.node)
            .header("content-type", "application/cbor")
            .send(&request.encode()[..])
            .map_err(|e| format!("{}: {e}", self.node))?;
        let body = reply
            .body_mut()
            .with_config()
            .limit(16 << 20)
            .read_to_vec()
            .map_err(|e| format!("{}: {e}", self.node))?;
        Envelope::decode(&body).map_err(|e| format!("{}: {e:?}", self.node))
    }
}

fn job_outcome<'a>(
    request: &Envelope,
    response: &'a Envelope,
    node: &str,
) -> Result<&'a Outcome, String> {
    let Payload::Response(r) = &response.payload else {
        return Err(format!("{node} answered with no response"));
    };
    jobs::accept(request, r).map_err(|d| format!("{node} answered another call ({d:?})"))
}

/// A response's result, for a message: a failure's reason, or its kind.
fn outcome_of(response: &Envelope) -> String {
    match &response.payload {
        Payload::Response(r) => match &r.result {
            Outcome::Failure(f) => f.reason.as_str().to_string(),
            other => format!("{other:?}").chars().take(200).collect(),
        },
        _ => "no response".into(),
    }
}

/// The key in `path`, made if there is none: a new key with both of `signed/v1`'s algorithms,
/// readable only by its owner.
fn load_key(path: &str) -> SecretKey {
    if let Ok(bytes) = std::fs::read(path) {
        return SecretKey::decode(&bytes).unwrap_or_else(|_| fail(&format!("{path} isn't a key")));
    }
    let (mut ed, mut ml) = ([0u8; 32], [0u8; 32]);
    getrandom::fill(&mut ed)
        .and_then(|_| getrandom::fill(&mut ml))
        .unwrap_or_else(|e| fail(&e.to_string()));
    let key = SecretKey::new(Some(ed), Some(ml)).expect("both algorithms");
    if let Some(dir) = Path::new(path).parent() {
        let _ = std::fs::create_dir_all(dir);
    }
    write_private(Path::new(path), &key.encode());
    eprintln!(
        "cronch: made a new key in {path}: {}",
        signed::public_key(&key)
    );
    key
}

#[cfg(unix)]
fn write_private(path: &Path, bytes: &[u8]) {
    use std::io::Write;
    use std::os::unix::fs::OpenOptionsExt;
    std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)
        .and_then(|mut f| f.write_all(bytes))
        .unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
}

#[cfg(not(unix))]
fn write_private(path: &Path, bytes: &[u8]) {
    std::fs::write(path, bytes).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
}

/// Writes `line` to `path` and prints it.
fn record(path: &str, line: &str) {
    if let Some(dir) = Path::new(path).parent() {
        let _ = std::fs::create_dir_all(dir);
    }
    std::fs::write(path, format!("{line}\n")).unwrap_or_else(|e| fail(&format!("{path}: {e}")));
    println!("{line}");
}

fn nonce() -> Result<Vec<u8>, String> {
    let mut nonce = [0u8; 16];
    getrandom::fill(&mut nonce).map_err(|e| e.to_string())?;
    Ok(nonce.to_vec())
}

fn cid(s: &str) -> Hash {
    Hash::from_str(s).unwrap_or_else(|_| fail(&format!("{s} isn't a CID")))
}

fn number(s: &str) -> u64 {
    s.parse()
        .unwrap_or_else(|_| fail(&format!("{s} isn't a whole number")))
}

fn to_hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn hex(s: &str) -> Option<Vec<u8>> {
    s.len()
        .is_multiple_of(2)
        .then(|| {
            (0..s.len())
                .step_by(2)
                .map(|i| u8::from_str_radix(&s[i..i + 2], 16).ok())
                .collect()
        })
        .flatten()
}

/// Writes the answer into a new directory beside `dir`, then renames it to `dir`, so a build never
/// sees half an answer.
fn write(asker: &Asker, dir: &Path) {
    let part = dir.with_extension("part");
    let _ = std::fs::remove_dir_all(&part);
    std::fs::create_dir_all(&part).unwrap_or_else(|e| fail(&format!("{}: {e}", part.display())));
    let pairs: String = asker
        .pairs
        .iter()
        .map(|(c, g)| format!("{c} {g}\n"))
        .collect();
    let mut files = vec![("pairs".to_string(), pairs.into_bytes())];
    files.extend(
        asker
            .fetched
            .iter()
            .map(|(h, b)| (h.to_string(), b.clone())),
    );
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
