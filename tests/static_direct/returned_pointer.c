#include <stdio.h>
static int *second(int *p) { return p + 1; }
int main(void) {
  int a[2];
  int *p;
  a[0] = 4; a[1] = 13;
  p = second(a);
  printf("%d\n", *p);
  return 0;
}
