#include <stdio.h>
int main(void) { int a[3] = {1, 2, 3}; int *p = a; *(p + 1) = *(p + 1) + 5; printf("%d %d\n", *(p + 1), *(p + 1)); return 0; }
