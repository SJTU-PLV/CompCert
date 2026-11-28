#include <stdio.h>
int main(void) { int a[8]={0}; int *p=a,*q=a+4; p[0]=1;q[0]=2;p[1]=3;q[1]=4; printf("%d\n",a[0]+a[4]+a[1]+a[5]); return 0; }
