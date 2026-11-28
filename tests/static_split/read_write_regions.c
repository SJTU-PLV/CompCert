#include <stdio.h>
int main(void) { int a[6]={0}; int *p=a,*q=a+3; p[0]=4;q[0]=p[0]+5; printf("%d\n",q[0]); return 0; }
