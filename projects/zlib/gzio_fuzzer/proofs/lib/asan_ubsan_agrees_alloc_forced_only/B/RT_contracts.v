(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface RT_state RT_rep RT_malcore_stmt RT_refillstmt RT_malcore_m RT_malloc
  RT_freelift RT_iclifts RT_setshadow RT_artfacts RT_stackmalloc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem rta_contracts : refill_stmt -> core_stmt_sec -> free_contract RTA -> rt_contracts RTA.
Proof.
  intros HR HC HF.
  constructor;
    first [ exact (rta_malloc (core_prim HR) HC) | exact HF | exact rta_free_null
          | exact rta_memcpy | exact rta_asan_memcpy | exact rta_memset | exact rta_asan_memset
          | exact rta_memchr | exact rta_strlen | exact rta_strnlen
          | exact rta_stack_malloc_0 | exact rta_stack_malloc_1 | exact rta_stack_malloc_2
          | exact rta_set_shadow | exact rta_art_facts ].
Qed.
