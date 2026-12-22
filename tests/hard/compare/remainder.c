// thinking that only the quotient can go wrong.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
int64_t rest(int64_t a, int64_t b) {
    if (b == 0) abort();
    return a % b;
}
