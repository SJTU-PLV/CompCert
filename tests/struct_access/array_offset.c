#include <stdio.h>
struct cell { int x; int y; };
int main(void) {
  struct cell values[3] = { {1, 2}, {3, 4}, {5, 6} };
  struct cell *p = &values[1];
  p->x = p->y + values[0].x;
  printf("%d %d %d\n", values[0].x, values[1].x, values[2].x);
  return 0;
}
