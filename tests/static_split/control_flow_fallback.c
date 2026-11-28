#include <stdio.h>
int main(int argc,char **argv){int a[6]={0};int *p=a;int *q;(void)argv;if(argc>1)q=a+3;else q=a+2;p[0]=1;q[0]=2;printf("%d\n",a[0]+a[2]+a[3]);return 0;}
