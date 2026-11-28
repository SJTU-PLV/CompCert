#include <stdio.h>
static void write_one(int *p){p[0]=1;} int main(void){int a[4]={0};int *q=a+2;write_one(q);printf("%d\n",a[2]);return 0;}
