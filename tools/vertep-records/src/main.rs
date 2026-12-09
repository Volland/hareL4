//! Run vertep's Rust core on every runnable IRP test document with the datamodel answer tape
//! recorded, and write a corpus for `harel-oracle`: for each start document `k` of test `ID`
//! in datamodel `DM`, `ID-DM-k.scxml` (the document) and `ID-DM-k.jsonl` (one record per root
//! macrostep), plus `index.tsv` (name, vertep's verdict).
//!
//! Usage: `cargo run --release -- OUT_DIR` from `tools/vertep-records`, with vertep checked out
//! beside hareL4.

use std::fmt::Write as _;
use std::path::PathBuf;

use vertep_conformance::{RustCore, Suite};

fn main() {
    let out: PathBuf = std::env::args().nth(1).expect("usage: vertep-records OUT_DIR").into();
    std::fs::create_dir_all(&out).expect("create the output directory");
    let suite = Suite::committed().expect("vertep's committed IRP suite");
    let core = RustCore { record_tape: true, ..RustCore::default() };
    let mut index = String::new();
    for case in suite.cases() {
        for (k, start) in case.starts.iter().enumerate() {
            let name = format!("{}-{}-{}", case.id, case.datamodel.as_str(), k);
            let run = core.run_document(&case.dir, start);
            let mut lines = String::new();
            for r in &run.records {
                lines.push_str(&serde_json::to_string(r).expect("a record as JSON"));
                lines.push('\n');
            }
            std::fs::copy(start, out.join(format!("{name}.scxml"))).expect("copy the document");
            std::fs::write(out.join(format!("{name}.jsonl")), lines).expect("write the records");
            // Paths in vertep's messages are made relative to its checkout (`vertep/crates/...`).
            let verdict = format!("{:?}", run.verdict);
            let verdict = match verdict.find("crates/vertep-conformance/") {
                Some(i) => {
                    let start = verdict[..i].rfind('"').map_or(0, |q| q + 1);
                    format!("{}vertep/{}", &verdict[..start], &verdict[i..])
                }
                None => verdict,
            };
            let _ = writeln!(index, "{name}\t{verdict}");
        }
    }
    std::fs::write(out.join("index.tsv"), index).expect("write the index");
}
