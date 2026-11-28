#include <stdio.h>
static int sparse(const int *p) { return p[2] + p[5]; }
int main(void) {
  int a[6] = {0,0,7,0,0,11}; printf("%d\n", sparse(a)); return 0;
}
