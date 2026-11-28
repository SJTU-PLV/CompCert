#include <stdio.h>
struct point { int x; int y; };
int main(void) {
  struct point p = { 1, 2 };
  struct point *q = &p;
  q->x = q->x + 4;
  printf("%d %d\n", q->x, q->y);
  return 0;
}
