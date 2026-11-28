#include <stdio.h>
static int first(const int *p) { return p[0]; }
int main(void) {
  int a[2]; int *alias;
  a[0] = 11; a[1] = 12; alias = a;
  printf("%d\n", first(alias) + a[1]);
  return 0;
}
