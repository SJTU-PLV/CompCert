#include <stdio.h>

static int values[3] = { 2, 4, 6 };

int main(void)
{
  values[1] += values[0];
  printf("%d\n", values[1]);
  return 0;
}
