#include <stdio.h>
static int sum(const int *p) {
  return p[0] + p[1] + p[2];
}
int main(void) {
  int a[3];
  a[0] = 4; a[1] = 5; a[2] = 6;
  printf("%d\n", sum(a));
  return 0;
}
