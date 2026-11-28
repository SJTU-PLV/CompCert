#include <stdio.h>
typedef unsigned long long u64;
int main(void) {
  u64 a[5];
  int i;
  for (i = 0; i < 5; ++i) a[i] = (u64)(i + 1) * 11ULL;
  printf("%llu %llu\n", a[0], a[4]);
  return 0;
}
