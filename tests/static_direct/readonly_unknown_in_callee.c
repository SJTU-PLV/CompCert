#include <stdio.h>
#include <string.h>
static int inspect(const int *p) {
  return memcmp(p, p, sizeof(int));
}
int main(void) {
  int a[2]; a[0] = 1; a[1] = 2;
  printf("%d\n", inspect(a) + a[1]);
  return 0;
}
