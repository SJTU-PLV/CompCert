#include <stdio.h>
struct cell { int x; int y; };
int main(void) {
  struct cell c = { 1, 2 };
  struct cell *pointers[1] = { &c };
  pointers[0]->x = pointers[0]->y + 4;
  printf("%d %d\n", c.x, c.y);
  return 0;
}
