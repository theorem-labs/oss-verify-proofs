(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
Open Scope Z_scope.

 
Definition DEFL_STACK_SA : Z := 45056.
 
Definition DEFLRESET_STACK_SA : Z := 40960.
 
Definition DEFLINIT2_STACK_SA : Z := 40960.
 
Definition TMALLOC_STACK_SA : Z := 40960.
 
Definition FREE_STACK_SA : Z := 40960.
 
Definition TSWRITE_STACK_SA : Z := 36864.
 
Definition GZERROR_STACK_SA : Z := 32768.
 
Definition MEMSET_STACK_SA : Z := 40960.
 
Definition MEMCPY_STACK_SA : Z := 40960.


Definition STRERR_STACK_SA : Z := 36864.
 
Definition ERRNO_STACK_SA : Z := 4096.
 
Definition GZVACATE_STACK_SA : Z := 40960.
 
Definition AMEMMOVE_STACK_SA : Z := 40960.
 
Definition ICVSN_STACK_SA : Z := 36864.
 
Definition DEFLEND_STACK_SA : Z := 40960.
 
Definition TSCLOSE_STACK_SA : Z := 8192.
