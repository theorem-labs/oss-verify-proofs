/* A plain object of the toy whole program (README.md says how it is built and why).  shared is a local function,
   and b.c and c.c each have a local function of that name too; dup is a global function, and b.c has a local
   function of that name.  noinline keeps each a function of its own, and _start reaches both through c_entry. */
static __attribute__((noinline)) int shared(int x)
{
    return x * 3 + 1;
}

__attribute__((noinline)) int dup(int x)
{
    return shared(x) + 2;
}
