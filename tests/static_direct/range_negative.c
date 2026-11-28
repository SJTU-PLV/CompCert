#include <stdio.h>
static int previous(const int *p) { return *(p - 1); }
int main(void) { int a[2] = {7,9}; printf("%d\n", previous(a+1)); return 0; }
