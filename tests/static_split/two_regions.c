#include <stdio.h>
int main(void) {
  int a[10] = {0};
  int *p = a;
  int *q = a + 5;
  p[0] = 1;
  q[0] = 2;
  printf("%d %d\n", a[0], a[5]);
  return 0;
}
