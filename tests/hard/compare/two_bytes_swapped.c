// taking them in the wrong order. Everything fits, so only the contract can notice.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
uint16_t joined(uint8_t high, uint8_t low) { return (uint16_t)(low * 256 + high); }
