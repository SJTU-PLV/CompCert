#include <stdio.h>
struct holder { int *p; };
int main(void) {
  int a[2];
  struct holder h;
  a[0] = 9; a[1] = 10;
  h.p = a;
  printf("%d\n", h.p[0] + a[1]);
  return 0;
}
