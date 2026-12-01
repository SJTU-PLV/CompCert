#include <stdio.h>
struct pair { int x; int y; };
int main(void) { struct pair a[2] = {{1,2},{3,4}}; struct pair *p = a; *(p + 1) = a[0]; printf("%d %d\n", a[1].x, a[1].y); return 0; }
