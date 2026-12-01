#include <stdio.h>
int main(void) { int a[8] = {0,1,2,3,4,5,6,7}; int *p = a + 2; int *q = p + 3; printf("%d\n", *(q + 1)); return 0; }
