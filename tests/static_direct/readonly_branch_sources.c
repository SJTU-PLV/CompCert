#include <stdio.h>
static int choose(const int *a, const int *b, int flag) {
  const int *p;
  if (flag) p = a; else p = b;
  return *p;
}
int main(void) {
  int a[1] = { 7 }, b[1] = { 8 };
  printf("%d\n", choose(a, b, 1));
  return 0;
}
