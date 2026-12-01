#include <stdio.h>
static int counter;
static int next_value(void) { counter++; return 40 + counter; }
int main(void) { int a[2] = {0, 0}; int *p = a; *(p + 1) = next_value(); printf("%d %d\n", a[1], counter); return 0; }
