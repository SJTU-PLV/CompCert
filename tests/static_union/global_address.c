#include <stdio.h>

static int value = 8;

int main(void)
{
  int *pointer = &value;
  *pointer = 11;
  printf("%d\n", value);
  return 0;
}
