#include <stdio.h>
static int huge(const int *p) { return *(p + 18446744073709551615ULL); }
int main(int argc, char **argv) {
  int a[1] = {0}; (void)argv;
  if (argc < 0) printf("%d", huge(a));
  printf("fallback\n"); return 0;
}
