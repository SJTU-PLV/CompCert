#include <stdio.h>
struct cell { int x; int y; };
static int observe(struct cell *p) { return p->x + p->y; }
int main(void) {
  struct cell c = { 2, 3 };
  struct cell *p = &c;
  p->x = 10;
  int middle = observe(p);
  p->y = middle + 1;
  printf("%d %d %d\n", c.x, c.y, middle);
  return 0;
}
