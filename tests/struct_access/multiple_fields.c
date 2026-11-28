#include <stdio.h>
struct point { int x; int y; double z; };
int main(void) {
  struct point p = { 1, 2, 3.0 };
  struct point *q = &p;
  q->x = q->x + 10;
  q->y = q->x + q->y;
  q->z = q->z * 2.0;
  printf("%d %d %.1f\n", p.x, p.y, p.z);
  return 0;
}
