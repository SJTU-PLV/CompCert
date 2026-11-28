#include <stdio.h>
static int dot2(const int *a, const int *b) {
  return *a + *b;
}
int main(void) {
  int a[2]; int b[2];
  a[0] = 2; a[1] = 3; b[0] = 4; b[1] = 5;
  printf("%d\n", dot2(a, b) + a[1] + b[1]);
  return 0;
}
