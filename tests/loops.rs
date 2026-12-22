//! How many ordinary loops need no invariant written by hand.

#[path = "support/paste.rs"]
mod paste;

use arcproof::check;
use std::time::Instant;

/// Name, how it went, the invariants, milliseconds for the check without a search and for the whole.
fn measure(all: &str) -> Vec<(String, &'static str, Vec<String>, u128)> {
    let starts: Vec<usize> = all.match_indices("\n// ").map(|m| m.0 + 1).filter(|s| all[*s..].lines().nth(1).is_some_and(|l| l.starts_with("fn "))).collect();
    starts.iter().enumerate().map(|(i, s)| {
        let src = &all[*s..*starts.get(i + 1).unwrap_or(&all.len())];
        let name = src[3..].split([':', '\n']).next().unwrap().to_string();
        let start = Instant::now();
        let first = check(src);
        let time = start.elapsed().as_millis();
        match first {
            Ok(_) => (name, "none needed", Vec::new(), time),
            Err(p) => match paste::paste(src, &p) {
                Some(better) => {
                    if let Err(p) = check(&better) {
                        panic!("{name}: the invariants that were found are not enough: {p:?}\n{better}");
                    }
                    (name, "found", p.iter().flat_map(|p| p.add.iter().map(|a| a.1.clone())).collect(), time)
                }
                None => (name, "by hand", p.iter().map(|p| format!("{} {} {:?} {:?}", p.code, p.text, p.values, p.after)).collect(), time),
            },
        }
    }).collect()
}

fn report(title: &str, all: &str) -> usize {
    let r = measure(all);
    println!("\n{title}");
    for (name, how, lines, time) in &r {
        println!("  {name:18} {how:12} {time:5} ms  {}", lines.join("; "));
    }
    let of = |what| r.iter().filter(|r| r.1 == what).count();
    println!("  {} loops: {} need none, {} found, {} by hand", r.len(), of("none needed"), of("found"), of("by hand"));
    of("by hand")
}

/// The search may get better, but not worse. The rest is proven too, once a person has written the invariants.
#[test]
fn ordinary_loops() {
    assert!(report("first set", include_str!("loops/first.arcp")) <= 2);
    assert!(report("second set", include_str!("loops/second.arcp")) <= 5);
    let hand = measure(include_str!("loops/by_hand.arcp"));
    assert!(hand.len() == 7 && hand.iter().all(|r| r.1 == "none needed"), "{hand:?}");
}
