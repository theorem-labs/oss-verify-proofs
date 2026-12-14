(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_state RT_rep RT_malcore_stmt RT_refillstmt RT_malcore_m RT_malloc
  RT_freelift RT_iclifts RT_setshadow RT_artfacts RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_contracts () := KReplay.lz_vm "##<8C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B=RT_refillstmt;!s1%_stmt!t+g?RT_malcore!sz$=!s0+_sec!t0g8RT_iface=free_contrac!u3h6!v9$p3RTAK!txo<rt!tv+s01!tyg9!w-%loc:rta!s1&!t#g<!x/-m9!s,$prim!t%g;RT_freelift=rta!s3$_null!t+g:RT_iclifts!v1%emcpy!t$r?rta_!sQ$!t,x!u/'set!u/~!t,v!w8+hr!t$wstrlen!t$r;!t$&n!t%j>RT_stack!}C%B!t,%ack!}T&_0!t4~!t4,2!t4~!t4,1!#3rjsetshadow>!t2$et_!s5%!#3wjartfacts=!{g$rt_!s4$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem rta_contracts : refill_stmt -> core_stmt_sec -> free_contract RTA -> rt_contracts RTA.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_contracts ()) [] "##$rp%1p'2g0000g001Ng0030g004KS10O1g005ZQ10g0076g008Of2O1f1O2f0g009jg00;Hg00<bg00>Ag00?[g00A:g00BTg00Cng00EIg00Fog00HUg00J;g00K[O@i202HFpB0120i212HC!s2$1i222HR!s2$2o").
Qed.
