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

use cronch_protocol::{accept, Call, Envelope, Hash, Object, Outcome, Payload, Solve};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::exit;
use std::str::FromStr;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [v] if v == "--version" => println!("cronch {}", env!("CARGO_PKG_VERSION")),
        [cmd, node, goal, objects, answer] if cmd == "answer" => {
            let goal = Hash::from_str(goal).unwrap_or_else(|_| fail(&format!("{goal} isn't a CID")));
            let mut asker = Asker {
                node: node.clone(),
                local: PathBuf::from(objects),
                fetched: BTreeMap::new(),
                answered: BTreeSet::new(),
                pairs: Vec::new(),
            };
            match asker.answer(&goal) {
                Ok(true) => {
                    write(&asker, Path::new(answer));
                    println!("answered {}", asker.pairs.last().expect("an answer").0);
                }
                Ok(false) => println!("unsolved"),
                Err(why) => fail(&why),
            }
        }
        _ => {
            eprintln!("usage: cronch answer <node URL> <goal> <objects dir> <answer dir>");
            exit(2);
        }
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
    /// Whether `goal` and every goal its answer cites, recursively, have answers. A goal that
    /// cites itself, directly or not, ends here too; the kernel then refuses the answer.
    fn answer(&mut self, goal: &Hash) -> Result<bool, String> {
        if !self.answered.insert(*goal) {
            return Ok(true);
        }
        let Object::Goal(g) = self.object(goal)? else {
            return Err(format!("{goal} isn't a goal"));
        };
        let construction = match self.call(Call::Solve(Solve::new(g)))? {
            Outcome::Object(o @ Object::Construction(_)) => o,
            Outcome::Object(_) => return Err(format!("the node answered {goal} with no construction")),
            _ => return Ok(false),
        };
        let bytes = construction.encode();
        let c = Hash::of(&bytes);
        self.fetched.insert(c, bytes);
        for link in construction.links() {
            if let Object::Goal(_) = self.object(&link)? {
                if !self.answer(&link)? {
                    return Ok(false);
                }
            }
        }
        self.reach(&construction)?;
        self.pairs.push((c, *goal));
        Ok(true)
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
                        return Err(format!("the node doesn't serve {h}, which its answer links"));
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
        let mut nonce = [0u8; 16];
        getrandom::fill(&mut nonce).map_err(|e| e.to_string())?;
        let request = Envelope::new(nonce.to_vec(), Payload::Call(call));
        let mut reply = ureq::post(&self.node)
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
        accept(&request, &response)
            .cloned()
            .map_err(|m| format!("{} answered another call ({m:?})", self.node))
    }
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
