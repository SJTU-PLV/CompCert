#include <stdio.h>
int main(void) {
  double a[3];
  a[0] = 1.25;
  a[1] = 2.5;
  a[2] = a[0] + a[1];
  printf("%.2f\n", a[2]);
  return 0;
}
