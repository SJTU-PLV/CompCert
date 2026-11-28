#include <stdio.h>
static int left(void){int a[4]={0};int *p=a,*q=a+2;p[0]=1;q[0]=2;return a[0]+a[2];}
static int right(void){int a[4]={0};int *p=a,*q=a+2;p[0]=3;q[0]=4;return a[0]+a[2];}
int main(void){printf("%d\n",left()+right());return 0;}
