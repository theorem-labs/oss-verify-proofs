(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_contracts.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 4 of its 9 lines of code are new or changed and 24 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import RT_iface RT_state RT_rep RT_malcore_stmt RT_refillstmt RT_malcore_m RT_malloc
  RT_freelift RT_iclifts RT_setshadow RT_artfacts RT_stackmalloc RT_calloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_contracts () := "C5ARocqVerifyHarness?AgentSubmission1A8RT_iface=free_contractC5ARocqVerifyHarness?AgentSubmission1A<RT_malcore_m9core_primC5ARocqVerifyHarness?AgentSubmission1A9RT_malloc:rta_mallocC5ARocqVerifyHarness?AgentSubmission1A9RT_calloc:rta_callocK5ARocqVerifyHarness?AgentSubmission1A8RT_iface<rt_contracts01C5ARocqVerifyHarness?AgentSubmission1A6RT_rep3RTAC5ARocqVerifyHarness?AgentSubmission1A;RT_freelift=rta_free_nullC5ARocqVerifyHarness?AgentSubmission1A:RT_iclifts:rta_memcpyC5ARocqVerifyHarness?AgentSubmission1A:RT_iclifts?rta_asan_memcpyC5ARocqVerifyHarness?AgentSubmission1A:RT_iclifts:rta_memsetC5ARocqVerifyHarness?AgentSubmission1A:RT_iclifts?rta_asan_memsetC5ARocqVerifyHarness?AgentSubmission1A:RT_iclifts:rta_memchrC5ARocqVerifyHarness?AgentSubmission1A:RT_iclifts:rta_strlenC5ARocqVerifyHarness?AgentSubmission1A:RT_iclifts;rta_strnlenC5ARocqVerifyHarness?AgentSubmission1A>RT_stackmallocBrta_stack_malloc_0C5ARocqVerifyHarness?AgentSubmission1A>RT_stackmallocBrta_stack_malloc_2C5ARocqVerifyHarness?AgentSubmission1A>RT_stackmallocBrta_stack_malloc_1C5ARocqVerifyHarness?AgentSubmission1A<RT_setshadow>rta_set_shadowC5ARocqVerifyHarness?AgentSubmission1A;RT_artfacts=rta_art_factsC5ARocqVerifyHarness?AgentSubmission1A=RT_refillstmt;refill_stmtC5ARocqVerifyHarness?AgentSubmission1A?RT_malcore_stmt=core_stmt_sec".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem rta_contracts : refill_stmt -> core_stmt_sec -> free_contract RTA -> rt_contracts RTA.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_contracts ()) [] "h02CSh12FRh22RFp;1p;2p;Ag0000j15Tg000mj14Tg001jj20Tg002ej11Tg003`lA2Tg004^R0f2R1f1R2g005Of0R3g006Og007Kg008Lg009Hg00:Ig00;Eg00<Ag00=>g00>Fg00?Ng00@Vg00AXMA2p=3g00BXg00CX%50%41/02%11733W1W0W2o"). Qed.
