#include <stdio.h>
int main(void){int a[6]={0};int *p=a,*q=a+3,*r=a+1;p[0]=1;q[0]=2;r[0]=3;printf("%d\n",a[0]+a[1]+a[3]);return 0;}
