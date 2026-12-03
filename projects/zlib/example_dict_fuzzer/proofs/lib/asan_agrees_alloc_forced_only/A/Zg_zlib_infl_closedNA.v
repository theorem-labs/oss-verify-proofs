(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface InflateState InflateArms Inflate InflateFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface Zlib_iface ZA_kit Z_zriA Z_infl_ifaceA Zg_infl_defsA Zg_infl_ifaceA Zg_adler32_ifaceA Zg_adler32A
  Zg_infl_armsA Zg_infl_arms_haveA Zg_updwA3 Zg_zlib_infl_closedA Zg_zlib_ifaceNA Zg_inflate_topNA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_irep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_zlib_infl_closedNA () := "C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_ifaceArc_stack_malloc_0C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1ADZg_zlib_infl_closedA?arms_okG_closedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A@Zg_inflate_topNA?inflate_proofGNC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A;Zg_adler32A:adler32_gA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithRT.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.
Let AF : art_facts RT := rc_facts RT RC.
Let UPDW : updatewindow_cpsG RT := updatewindow_proofG RT AF (rc_malloc RT RC) (rc_asan_memcpy RT RC).

Theorem inflate_closedGN : forall R : zrepsA, Zlib_iface.zr_iA R = Z_zriA.zr_iA -> inflate_cpsGN RT R.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_zlib_infl_closedNA ()) ["WithRT"] "p;2p;6g0000j22Tg001[j21Tg003Pj60Tp,2RTR0p,2AFp,2RCR1,20p,4UPDWg005A1101E0o"). Qed.
End WithRT.
