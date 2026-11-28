#include <stdio.h>
static int touch(int *p) { p[0] += 2; return p[0]; }
static int run(int (*fp)(int *)) {
  int a[2];
  int *p;
  a[0] = 1; a[1] = 2;
  p = a;
  return fp(p) + a[1];
}
int main(void) {
  printf("%d\n", run(touch));
  return 0;
}
