#include <stdio.h>
int main(void) { int a[4] = {1, 2, 3, 4}; int *p = a; *(p + 2) = 9; printf("%d\n", *(p + 2)); return 0; }
