#include <stdio.h>
static int inc(int x) { return x + 1; }
int main(void) {
  int a[3];
  a[0] = 10; a[1] = 20; a[2] = 30;
  printf("%d\n", inc(a[1]) + a[2]);
  return 0;
}
