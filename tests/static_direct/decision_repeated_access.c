#include <stdio.h>
static int twice(const int *p) { return p[1] + p[1]; }
int main(void) { int a[2] = {2,9}; printf("%d\n", twice(a)); return 0; }
