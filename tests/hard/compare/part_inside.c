// adding the two first.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
bool inside(uint32_t start, uint32_t length, uint32_t size) { return start + length <= size; }
