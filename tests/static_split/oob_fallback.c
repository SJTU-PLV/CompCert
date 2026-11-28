#include <stdio.h>
int main(int argc,char **argv) { int a[8]={0}; int *q=a+4; (void)argv; if(argc<0)q[4]=1; printf("fallback\n"); return 0; }
