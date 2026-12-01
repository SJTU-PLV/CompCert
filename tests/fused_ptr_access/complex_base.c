#include <stdio.h>
static int a[3] = {4, 5, 6};
static int *getp(void) { return a; }
int main(void) { printf("%d\n", *(getp() + 1)); return 0; }
