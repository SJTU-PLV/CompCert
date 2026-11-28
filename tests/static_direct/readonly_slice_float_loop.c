#include <stdio.h>
static double sum4(const double *p) {
  double s = 0.0;
  int i;
  for (i = 0; i < 4; ++i) s += p[i];
  return s;
}
int main(void) {
  double a[4];
  a[0] = 1.0; a[1] = 2.0; a[2] = 3.0; a[3] = 4.0;
  printf("%.1f\n", sum4(a));
  return 0;
}
