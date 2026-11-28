#include <stdio.h>
static int read5(const int *a) {
  const int *p = a + 2;
  const int *q = p + 3;
  return *q;
}
int main(void) { int a[6] = { 1, 2, 3, 4, 5, 19 }; printf("%d\n", read5(a)); return 0; }
