#include <stdint.h>
#include <stdio.h>
static int read_bad(const int *a) {
  uintptr_t raw = (uintptr_t)a;
  const int *p = (const int *)raw;
  return *p;
}
int main(void) { int a[1] = { 9 }; printf("%d\n", read_bad(a)); return 0; }
