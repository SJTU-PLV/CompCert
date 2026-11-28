#include <stdio.h>
static int huge(const int *p) { return *((p + 9223372036854775807LL) + 1); }
int main(int argc, char **argv) {
  int a[1] = {0}; (void)argv;
  if (argc < 0) printf("%d", huge(a));
  printf("fallback\n"); return 0;
}
