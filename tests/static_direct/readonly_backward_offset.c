#include <stdio.h>
static int read2(const int *a) { return *((a + 5) - 3); }
int main(void) {
  int a[6] = { 2, 3, 17, 7, 11, 13 };
  printf("%d\n", read2(a));
  return 0;
}
