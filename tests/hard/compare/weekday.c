// days before 1970.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
int64_t weekday(int64_t days) { return (days + 4) % 7; }
