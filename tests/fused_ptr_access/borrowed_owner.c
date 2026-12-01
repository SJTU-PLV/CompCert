#include <stdio.h>
int main(void) { int a[3] = {5, 6, 7}; int *p = a; *(p + 1) = 12; printf("%d\n", *(p + 1)); return 0; }
