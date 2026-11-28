#include <stdio.h>
static int first(const int *p) { return p[0]; }
static int left(void) { int a[1] = {7}; return first(a); }
static int right(void) { int a[1] = {11}; return first(a); }
int main(void) { printf("%d\n", left() + right()); return 0; }
