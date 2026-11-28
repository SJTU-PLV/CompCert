#include <stdio.h>
struct pair { int x; int y; };
int main(void) {
  struct pair a[2];
  a[0].x = 1; a[0].y = 2;
  a[1].x = 3; a[1].y = 4;
  printf("%d\n", a[0].x + a[1].y);
  return 0;
}
