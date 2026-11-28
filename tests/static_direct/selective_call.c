#include <stdio.h>
static void touch(int *p) { p[0] += 1; }
int main(void) {
  int related[2];
  int independent[2];
  related[0] = 3; related[1] = 4;
  independent[0] = 5; independent[1] = 6;
  touch(related);
  printf("%d %d\n", related[0], independent[0] + independent[1]);
  return 0;
}
