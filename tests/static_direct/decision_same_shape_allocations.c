#include <stdio.h>
static int second(const int *p) { return *(p + 1); }
int main(void) {
  int a[2] = {1,3}; int b[2] = {5,7};
  printf("%d\n", second(a) + second(b)); return 0;
}
