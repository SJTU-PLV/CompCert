#include <stdio.h>
static int *saved;
int main(void) { int a[3] = {1, 2, 3}; int *p = a; saved = p + 1; printf("%d\n", *saved); return 0; }
