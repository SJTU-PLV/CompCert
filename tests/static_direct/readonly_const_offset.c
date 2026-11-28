#include <stdio.h>
static int read2(const int *a) { return *(a + 2); }
int main(void) {
  int a[4] = { 3, 5, 7, 11 };
  printf("%d\n", read2(a));
  return 0;
}
