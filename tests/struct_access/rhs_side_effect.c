#include <stdio.h>
struct cell { int value; int untouched; };
static int counter;
static int next_value(struct cell *p) {
  counter++;
  return p->value + counter;
}
int main(void) {
  struct cell c = { 5, 99 };
  struct cell *p = &c;
  p->value = next_value(p);
  printf("%d %d %d\n", c.value, c.untouched, counter);
  return 0;
}
