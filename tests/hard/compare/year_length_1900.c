// 1900 as a leap year.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
int days(int year) { return year % 4 == 0 ? 366 : 365; }
