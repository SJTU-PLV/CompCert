#include <stdio.h>
static int read5(const int *p) { return p[4]; }
int main(int argc, char **argv) {
  int good[5] = {1,2,3,4,5}; int short_a[4] = {0}; (void)argv;
  if (argc < 0) printf("%d", read5(short_a));
  printf("%d\n", read5(good)); return 0;
}
