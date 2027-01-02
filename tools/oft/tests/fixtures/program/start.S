/* The entry of the toy whole program (README.md says how it is built and why), with no C library: _start has a
   function type and no size, as musl's has, and is the first byte of its input section, start.o:(.text).  It calls
   c_entry with argc and exits with the Linux exit system call (93 on riscv64), with c_entry's result as the status. */
	.text
	.globl _start
	.type _start, @function
_start:
	ld a0, 0(sp)
	call c_entry
	li a7, 93
	ecall
