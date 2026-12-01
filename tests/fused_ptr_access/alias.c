#include <stdio.h>
int main(void) { int a[3] = {1, 2, 3}; int *p = a; int *q = p; *(p + 1) = 20; printf("%d\n", *(q + 1)); return 0; }
