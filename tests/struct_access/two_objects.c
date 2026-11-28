#include <stdio.h>
struct pair { int value; int tag; };
int main(void) {
  struct pair a = { 3, 1 }, b = { 7, 2 };
  struct pair *pa = &a, *pb = &b;
  pa->value = pb->value + 4;
  pb->value = pa->value + 5;
  printf("%d %d %d %d\n", a.value, a.tag, b.value, b.tag);
  return 0;
}
