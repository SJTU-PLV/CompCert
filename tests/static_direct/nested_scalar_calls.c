#include <stdio.h>
static int inc(int x) { return x + 1; }
static int twice(int x) { return x * 2; }
int main(void) {
  int a[3];
  a[0] = 2; a[1] = 3; a[2] = 4;
  printf("%d\n", twice(inc(a[0])) + inc(a[1]) + a[2]);
  return 0;
}
