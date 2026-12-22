// 1900 as a leap year.
pub fn days(year: i32) -> i32 { if year % 4 == 0 { 366 } else { 365 } }
