#include <stdio.h>
int main(void) { int a[4]={0}; int *p=a,*q=a+4; p[3]=7; printf("%d\n",a[3]+(q==a+4)); return 0; }
