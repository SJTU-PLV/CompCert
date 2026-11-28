#include <stdio.h>
#include <stdlib.h>
struct cell { int x; double y; };
int main(void) {
  struct cell *p = malloc(sizeof(struct cell));
  if (p == 0) return 2;
  p->x = 7;
  p->y = p->x + 0.5;
  printf("%d %.1f\n", p->x, p->y);
  free(p);
  return 0;
}
