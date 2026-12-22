// -1 passes the check and becomes 4294967295.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
uint32_t to_copy(int wanted, int room) {
    if (wanted > room) return room;
    return wanted;
}
