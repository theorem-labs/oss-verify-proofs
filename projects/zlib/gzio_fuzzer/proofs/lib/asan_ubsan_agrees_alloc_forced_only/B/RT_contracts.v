(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface RT_state RT_rep RT_malcore_stmt RT_refillstmt RT_malcore_m RT_malloc
  RT_freelift RT_iclifts RT_setshadow RT_artfacts RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_contracts () := KReplay.lz_vm "##>PC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B=RT_refillstmt;!s1%_stmt!t6q?RT_malcore!t+$=!s0+_sec!t:q8RT_iface=free_contrac!uGr6!vW$p3RTAK!u4y<rt!u2+s01!u5q9!wV%loc:rta!s1&!t1q<!xa-m9!s,$prim!t3q;RT_freelift=rta!s3$_null!t6q:RT_iclifts!vO%emcpy!t2|?rta_!s[$!t7~!uC/set!uC~!uC-!t7~!w`,hr!t2~ta_strlen!t2|;!t2&n!t3t>RT_stack!~O%B!t7%ack!~`&_0!t>~!t>72!t>~!t>71!#5:tsetshadow>!t<$et_!s5%!#5?tartfacts=!|_$rt_!s4$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem rta_contracts : refill_stmt -> core_stmt_sec -> free_contract RTA -> rt_contracts RTA.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_contracts ()) [] "##$rp%1p'2g0000g001Xg003Dg004iS10O1g006BQ10g007hg009Kf2O1f1O2f0g00;0g00<Xg00><g00?eg00AIg00C2g00DVg00F:g00G_g00IOg00K?g00Log00NYO@i202HFpB0120i212HC!s2$1i222HR!s2$2o").
Qed.
