#include <stdio.h>
int main(void) {
  int a[3];
  int *p;
  a[0] = 10; a[1] = 20; a[2] = 30;
  p = a + 1;
  p[0] = p[1];
  printf("%d\n", a[0] + a[1] + a[2]);
  return 0;
}
