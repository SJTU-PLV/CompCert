#include <stdio.h>
int main(void) {
  int a[2];
  int b[3];
  a[0] = 4; a[1] = 5;
  b[0] = 6; b[1] = 7; b[2] = 8;
  printf("%d\n", a[0] + a[1] + b[0] + b[1] + b[2]);
  return 0;
}
