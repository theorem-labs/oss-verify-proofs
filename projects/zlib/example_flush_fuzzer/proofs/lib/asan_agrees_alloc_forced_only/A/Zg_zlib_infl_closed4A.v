(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Adler Require Asan.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface Zlib_iface ZA_kit Z_zriA Z_infl_ifaceA Z_itabA
  Zg_infl_defsA Zg_infl_t_kitA Zg_infl_ifaceA Zg_adler32_ifaceA Zg_infl_a_storedA Zg_infl_armsA Zg_infl_arms_have4A
  Zg_infl_arms_codeA Zg_infl_a_codelensA Zg_infl_a_copyA Z_iimgA Zg_inffastA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_infl_a_lenA504 Zg_infl_a_lenfastA504 Zg_infl_a_distA504 Zg_infl_a_matchA504.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface InflateFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithRT4.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.

Let AF : art_facts RT := rc_facts RT RC.

Let INFFAST : inflate_fast_specA RT := inflate_fast_proofA RT AF.

Let CPCORE4 : copy_coreG RT 4 := copy_coreG_ok RT AF (rc_asan_memcpy RT RC) 4.

Let ITAB : inflate_table_cpsA RT := inflate_table_proofA RT AF (rc_stack_malloc_2 RT RC) (rc_asan_memset RT RC).
Let INFFAST504 := inflate_fast_proofA504 RT AF.
Let CLCORE4 : codelens_coreG RT 4 :=
  codelensG_core RT AF 4 ltac:(lia) ITAB (lenG__core504 RT AF (distG_core504 RT AF (matchG_core504 RT AF)) (lenfastG504 RT AF INFFAST504)).

Lemma arms_okG_closed4 : arms_okG RT 4.
Proof.
  exact (arms_okG_4 RT AF ITAB Asan.adler32_gA CLCORE4 CPCORE4
           (aG_LEN__ok RT AF INFFAST 4) (aG_LEN_ok RT AF INFFAST 4) (aG_LENEXT_ok RT AF 4)
           (aG_DIST_ok RT AF 4) (aG_DISTEXT_ok RT AF 4) (aG_MATCH_ok RT AF 4)).
Qed.
End WithRT4.
