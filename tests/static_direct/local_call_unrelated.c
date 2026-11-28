#include <stdio.h>
static int square(int x) { return x * x; }
int main(void) {
  int a[2];
  a[0] = 7; a[1] = 8;
  printf("%d\n", a[0] + square(3) + a[1]);
  return 0;
}
