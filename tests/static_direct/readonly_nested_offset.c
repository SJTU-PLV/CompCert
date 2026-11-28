#include <stdio.h>
static int read5(const int *a) { return *((a + 2) + 3); }
int main(void) {
  int a[6] = { 1, 2, 3, 4, 5, 13 };
  printf("%d\n", read5(a));
  return 0;
}
