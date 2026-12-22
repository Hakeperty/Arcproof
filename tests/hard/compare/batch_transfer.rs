// 2 receivers times 2^63 is 0 in 64 bits, so the check for enough balance passes.
pub fn pay(balance: u64, receivers: u64, amount: u64) -> u64 {
    let total = receivers * amount;
    if total > balance { return balance; }
    balance - total
}
