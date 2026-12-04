#include <stdio.h>

static int calls;

static int make_value(int x) {
  calls++;
  return x + calls;
}

int main(void) {
  int values[2] = {0, 0};
  int *p = values;
  *(p + 1) = make_value(40);
  printf("%d %d\n", values[1], calls);
  return 0;
}
