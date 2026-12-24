/* The one member of the archive libtoy.a of the toy whole program (README.md says how it is built and why).  shared
   is a local function, and a.c and b.c each have a local function of that name too.  c_entry, which _start calls, is
   aligned to 16 bytes, so the map gives its input section the Align 16, and it reaches every other function of the
   program: shared here, dup of a.c, and b_entry and through it the local dup and shared of b.c. */
int dup(int x);
int b_entry(int x);

static __attribute__((noinline)) int shared(int x)
{
    return x * 7 + 11;
}

__attribute__((aligned(16))) int c_entry(int x)
{
    return shared(x) + dup(x) + b_entry(x);
}
