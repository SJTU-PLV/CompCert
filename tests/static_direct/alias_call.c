#include <stdio.h>
static void touch(int *p) { p[1] = 12; }
int main(void) {
  int a[2];
  int *alias;
  a[0] = 5; a[1] = 6;
  alias = a;
  touch(alias);
  printf("%d\n", a[0] + a[1]);
  return 0;
}
