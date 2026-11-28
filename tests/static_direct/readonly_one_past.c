#include <stdio.h>
static int formed(const int *a) {
  const int *end = a + 3;
  return end == a + 3;
}
int main(void) { int a[3] = { 1, 2, 3 }; printf("%d\n", formed(a)); return 0; }
