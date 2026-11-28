#include <stdio.h>
int main(void) { int a[8]={0}; int *p=a,*q=a+4; p[5]=1;q[0]=2; printf("%d\n",a[4]+a[5]); return 0; }
