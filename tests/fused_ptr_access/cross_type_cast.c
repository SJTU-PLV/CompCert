#include <stdio.h>
#include <stdlib.h>
int main(void) { unsigned int *a = malloc(2 * sizeof(unsigned int)); a[0] = 0x01020304U; a[1] = 0; unsigned char *p = (unsigned char *)a; printf("%u\n", (unsigned)*(p + 1)); free(a); return 0; }
