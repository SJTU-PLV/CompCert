#include <stdio.h>
static int sum2(int *p) { return p[0] + p[1]; }
int main(void) {
  int a[2];
  a[0] = 7; a[1] = 9;
  printf("%d\n", sum2(a));
  return 0;
}
