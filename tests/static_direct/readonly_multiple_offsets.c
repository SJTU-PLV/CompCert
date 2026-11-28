#include <stdio.h>
static int total(const int *a) {
  return *(a + 1) + *((a + 2) + 2) + *(a + 5);
}
int main(void) {
  int a[6] = { 1, 2, 3, 4, 5, 6 };
  printf("%d\n", total(a));
  return 0;
}
