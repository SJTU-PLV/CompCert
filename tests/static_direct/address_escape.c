#include <stdio.h>
int main(void) {
  int a[3];
  int *p;
  a[0] = 2; a[1] = 3; a[2] = 5;
  p = a;
  printf("%d\n", p[1]);
  return 0;
}
