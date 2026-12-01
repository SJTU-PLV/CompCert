#include <stdio.h>
int main(void) { int a[2] = {1, 2}; int *p = a + 2; int same = p == a + 2; printf("%d\n", same); return 0; }
