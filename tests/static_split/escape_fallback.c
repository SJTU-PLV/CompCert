#include <stdio.h>
static int *saved; int main(void) { int a[4]={0}; saved=a; saved[0]=3; printf("%d\n",a[0]); return 0; }
