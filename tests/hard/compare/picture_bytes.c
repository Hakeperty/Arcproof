// a limit that is one step too generous. 32768 times 32768 times 4 is exactly 2^32.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
uint32_t bytes(uint32_t width, uint32_t height) {
    if (width > 32768 || height > 32768) return 0;
    return width * height * 4;
}
