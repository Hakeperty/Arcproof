// adding one, which does not fit after 255.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
uint8_t must_check(uint8_t flag) { flag++; return flag; }
