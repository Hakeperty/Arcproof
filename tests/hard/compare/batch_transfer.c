// 2 receivers times 2^63 is 0 in 64 bits, so the check for enough balance passes.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
uint64_t pay(uint64_t balance, uint64_t receivers, uint64_t amount) {
    uint64_t total = receivers * amount;
    if (total > balance) return balance;
    return balance - total;
}
