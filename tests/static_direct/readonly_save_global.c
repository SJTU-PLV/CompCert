#include <stdio.h>
static const int *saved;
static int save_and_read(const int *p) { saved = p; return p[0]; }
int main(void) {
  int a[2]; a[0] = 14; a[1] = 15;
  printf("%d\n", save_and_read(a) + saved[1]);
  return 0;
}
