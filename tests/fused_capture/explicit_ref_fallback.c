#include <stdint.h>

int main(void) {
  intptr_t slots[2] = {0, 0};
  int local = 7;
  intptr_t *p = slots;
  *(p + 1) = (intptr_t)&local;
  return 0;
}
