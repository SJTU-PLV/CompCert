#include <stdio.h>
int main(void) { int a[2] = {3, 4}; int *p = a; printf("%d\n", *(p + 0)); return 0; }
