#include <stdio.h>
int main(void) {
  int a[2];
  a[0] = 1234; a[1] = 0;
  printf("%u\n", *((unsigned int *)a));
  return 0;
}
