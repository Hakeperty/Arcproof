// dividing before multiplying, which makes seven percent of 99 cents nothing at all.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
int64_t seven(int64_t cents) { return cents / 100 * 7; }
