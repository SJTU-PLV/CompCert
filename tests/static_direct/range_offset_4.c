#include <stdio.h>
static int sum16(const int *p) {
  int s = 0;
  s+=p[0]; s+=p[1]; s+=p[2]; s+=p[3]; s+=p[4]; s+=p[5]; s+=p[6]; s+=p[7];
  s+=p[8]; s+=p[9]; s+=p[10]; s+=p[11]; s+=p[12]; s+=p[13]; s+=p[14]; s+=p[15];
  return s;
}
int main(void) {
  int a[20] = {0}; int i; for (i=4;i<20;i++) a[i]=1;
  printf("%d\n", sum16(a + 4)); return 0;
}
