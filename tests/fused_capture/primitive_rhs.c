#include <stdio.h>

int main(void) {
  int values[5] = {0, 0, 0, 0, 0};
  int *p = values;
  int x = 6;
  *(p + 0) = 3;
  *(p + 1) = x;
  *(p + 2) = x + 2;
  *(p + 3) = (int)(unsigned int)(x - 1);
  *(p + 4) = x + x;
  printf("%d\n", values[0] + values[1] + values[2] + values[3] + values[4]);
  return 0;
}
