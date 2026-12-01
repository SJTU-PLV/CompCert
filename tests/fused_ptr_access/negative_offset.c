#include <stdio.h>
int main(void) { int a[4] = {1, 2, 3, 4}; int *p = a + 2; *(p - 1) = 8; printf("%d\n", *(p - 1)); return 0; }
