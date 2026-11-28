#include <stdio.h>
static int global_data[2] = { 8, 9 };
static int first(const int *p) { return p[0]; }
int main(void) {
  int local[2]; local[0] = 3; local[1] = 4;
  printf("%d\n", first(local) + first(global_data));
  return 0;
}
