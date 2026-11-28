#include <stdio.h>
struct inner { int x; int y; };
struct outer { struct inner value; int tag; };
int main(void) {
  struct outer object = { { 2, 3 }, 9 };
  struct outer *p = &object;
  p->value.x = p->value.y + 5;
  printf("%d %d %d\n", p->value.x, p->value.y, p->tag);
  return 0;
}
