#include <stdio.h>
struct link { int value; int *next; };
int main(void) {
  int x = 12;
  struct link node = { 1, 0 };
  struct link *p = &node;
  p->next = &x;
  p->value = *p->next + 2;
  printf("%d %d\n", p->value, *p->next);
  return 0;
}
