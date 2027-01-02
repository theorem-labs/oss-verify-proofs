/* A plain object of the toy whole program (README.md says how it is built and why).  shared and dup are local
   functions, and a.c has a function of each name (a local shared, a global dup), c.c a local shared.  noinline keeps
   each a function of its own; b_entry is the global function through which c_entry reaches them. */
static __attribute__((noinline)) int shared(int x)
{
    return x * 5 + 7;
}

static __attribute__((noinline)) int dup(int x)
{
    return shared(x) ^ 9;
}

__attribute__((noinline)) int b_entry(int x)
{
    return dup(x) - 1;
}
