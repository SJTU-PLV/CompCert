#include <stdio.h>
static void replace(int *p) { p[0] = 21; }
int main(void) {
  int a[2];
  a[0] = 1; a[1] = 2;
  replace(a);
  printf("%d\n", a[0] + a[1]);
  return 0;
}
