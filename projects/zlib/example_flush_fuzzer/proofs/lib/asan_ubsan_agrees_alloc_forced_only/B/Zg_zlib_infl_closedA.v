(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)

From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Adler Require Combined.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface InflateState InflateArms Inflate InflateFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface Zlib_iface ZA_kit Z_zriA Z_infl_ifaceA Z_itabA Z_iimgA
  Z_infl_defsA Zg_infl_defsA Zg_infl_t_kitA Zg_infl_ifaceA Zg_adler32_ifaceA Zg_inffastA Zg_infl_a_storedA Zg_infl_armsA Zg_infl_arms_haveA Zg_inflate_topA Zg_updwA3 Zg_infl_arms_codeA Zg_infl_a_copyA Zg_infl_a_codelensA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithRT.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.

Let AF : art_facts RT := rc_facts RT RC.

Let INFFAST : inflate_fast_specA RT := inflate_fast_proofA RT AF.

Let ADLER32 : adler32_specA := Combined.adler32_gA.

Let CPCORE : copy_coreG RT 0 := copy_coreG_ok RT AF (rc_asan_memcpy RT RC) 0.

Let UPDW : updatewindow_cpsG RT := updatewindow_proofG RT AF (rc_malloc RT RC) (rc_asan_memcpy RT RC).

Let ITAB : inflate_table_cpsA RT := inflate_table_proofA RT AF (rc_stack_malloc_2 RT RC) (rc_asan_memset RT RC).

Let CLCORE : codelens_coreG RT 0 := codelensG_core RT AF 0 ltac:(lia) ITAB (lenG__coreC RT AF INFFAST).

Lemma arms_okG_closed : arms_okG RT 0.
Proof.
  exact (arms_okG_0 RT AF ITAB ADLER32 CLCORE CPCORE
           (aG_LEN__ok RT AF INFFAST 0) (aG_LEN_ok RT AF INFFAST 0) (aG_LENEXT_ok RT AF 0)
           (aG_DIST_ok RT AF 0) (aG_DISTEXT_ok RT AF 0) (aG_MATCH_ok RT AF 0)).
Qed.

Theorem inflate_closedG : forall R : zrepsA, Zlib_iface.zr_iA R = Z_zriA.zr_iA -> inflate_cpsG RT R.
Proof. exact (inflate_proofG RT AF (rc_stack_malloc_0 RT RC) UPDW ADLER32 arms_okG_closed). Qed.
End WithRT.
