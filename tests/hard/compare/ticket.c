// a credit of 180 and a bet of 200, in a type without negative numbers.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
uint32_t owed(uint32_t credit, uint32_t bet, uint32_t win) { return credit - bet + win; }
