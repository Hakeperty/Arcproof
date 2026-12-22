// a character before '0', such as a space.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
uint8_t digit(uint8_t code) {
    int v = code - '0';
    return v > 9 ? 10 : (uint8_t)v;
}
