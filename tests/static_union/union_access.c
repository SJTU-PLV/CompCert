#include <stdio.h>

union bytes {
  unsigned int word;
  unsigned char byte[4];
};

int main(void)
{
  union bytes value;
  value.word = 0x01020304U;
  printf("%u %u\n", value.word, (unsigned int)value.byte[0]);
  return 0;
}
