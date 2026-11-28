#include <stdio.h>
int main(void) { int a[4]={0}; int *p=a,*q=a; q[0]=7; printf("%d\n",a[0]); return 0; }
