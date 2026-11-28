#include <stdio.h>
#include <string.h>
int main(void) {
  int a[2];
  a[0] = 7; a[1] = 8;
  memset(a, 0, sizeof(a));
  printf("%d\n", a[0] + a[1]);
  return 0;
}
