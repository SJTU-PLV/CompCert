#include <stdio.h>
struct cell { int value; int other; };
int main(void) {
  struct cell c = { 8, 9 };
  struct cell *p = &c, *q = p;
  p->value = q->value + 1;
  q->other = p->value + q->other;
  printf("%d %d\n", c.value, c.other);
  return 0;
}
