#include <stdio.h>
static unsigned int first(const int *p) {
  return *((const unsigned int *)p);
}
int main(void) {
  int a[2]; a[0] = 123; a[1] = 0;
  printf("%u\n", first(a));
  return 0;
}
