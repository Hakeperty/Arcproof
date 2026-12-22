//! Puts the lines that an error offers into the source, as a user would. Only for tests.

use arcproof::ast::Problem;

pub fn paste(src: &str, problems: &[Problem]) -> Option<String> {
    let mut lines: Vec<String> = src.lines().map(String::from).collect();
    let mut add: Vec<_> = problems.iter().flat_map(|p| &p.add).collect();
    if add.is_empty() {
        return None;
    }
    // From the back, so that the places in front stay right. Lines for one place keep their order.
    add.sort_by_key(|a| a.0);
    for (at, text) in add.into_iter().rev() {
        let line = &mut lines[at.0 as usize - 1];
        let byte = line.char_indices().nth(at.1 as usize - 1).unwrap().0;
        line.insert_str(byte, &format!("{text} "));
    }
    Some(lines.join("\n"))
}
