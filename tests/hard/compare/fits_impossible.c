// a contract that is "proven" because it is empty. Another proof language accepted this without a word.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
uint32_t answer(uint32_t x) {
    if (!(100 <= x)) abort();
    if (!(x < 100)) abort();
    return 0;
}
