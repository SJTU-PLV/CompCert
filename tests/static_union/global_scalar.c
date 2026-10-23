#include <stdio.h>

static int counter = 3;

int main(void)
{
  counter += 4;
  printf("%d\n", counter);
  return 0;
}
