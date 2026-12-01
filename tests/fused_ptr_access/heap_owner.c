#include <stdio.h>
#include <stdlib.h>
int main(void) { int *p = malloc(3 * sizeof(int)); *(p + 1) = 17; printf("%d\n", *(p + 1)); free(p); return 0; }
