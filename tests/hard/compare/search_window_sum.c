// low + high no longer fits when both are large.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
int middle(int low, int high) { return (low + high) / 2; }
