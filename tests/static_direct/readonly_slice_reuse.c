#include <stdio.h>
static int first(const int *p) { return p[0]; }
int main(void) {
  int a[2]; int x;
  a[0] = 7; a[1] = 9;
  x = first(a) + first(a);
  a[1] = a[1] + 1;
  printf("%d %d\n", x, a[1]);
  return 0;
}
