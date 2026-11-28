#include <stdio.h>
static int sum(const int *p, int n) {
  if (n == 0) return 0;
  return p[0] + sum(p + 1, n - 1);
}
int main(void) {
  int a[3]; a[0] = 1; a[1] = 2; a[2] = 3;
  printf("%d\n", sum(a, 3));
  return 0;
}
