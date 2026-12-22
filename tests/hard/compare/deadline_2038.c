// a deadline after 19 January 2038.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
int32_t deadline(int32_t now, int32_t wait) { return now + wait; }
