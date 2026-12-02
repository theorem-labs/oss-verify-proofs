(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_infl_defs Zg_infl_defs.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit Zlib_iface Zh_kit ZA_ienv Z_iimgA Z_infl_ifaceA Z_infl_defsA Z_infl_c_kitA Z_infl_t_kitA
  Zg_infl_defsA Zg_infl_t_kitA Zg_adler32_ifaceA Zg_infl_armsA
  Zg_infl_a_termA Zg_infl_a_typeA Zg_infl_a_type2A Zg_infl_a_litA Zg_infl_a_dictA Zg_infl_a_dictidA Zg_infl_a_head1A Zg_infl_a_headA
  Zg_infl_a_checkA Zg_infl_a_lengthA Zg_infl_a_storedA Zg_infl_a_tableA Zg_infl_a_lenlens1A Zg_infl_a_lenlensA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section HAVE4.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Hypothesis ITAB : inflate_table_cpsA RT.
Hypothesis ADLER32 : adler32_specA.

Hypothesis CLCORE : codelens_coreG RT 4.
Hypothesis CPCORE : copy_coreG RT 4.
Hypothesis A_LEN_ : arm_cpsg RT 4 LEN_ PC_LEN_ (arm_LEN_ ivar_ref) 0.
Hypothesis A_LEN : arm_cpsg RT 4 LEN PC_LEN (arm_LEN ivar_ref) 0.
Hypothesis A_LENEXT : arm_cpsg RT 4 LENEXT PC_LENEXT (arm_LENEXT ivar_ref) 0.
Hypothesis A_DIST : arm_cpsg RT 4 DIST PC_DIST (arm_DIST ivar_ref) 0.
Hypothesis A_DISTEXT : arm_cpsg RT 4 DISTEXT PC_DISTEXT (arm_DISTEXT ivar_ref) 0.
Hypothesis A_MATCH : arm_cpsg RT 4 MATCH PC_MATCH (arm_MATCH ivar_ref) 0.

Let LLCORE : lenlens_coreG RT 4 := lenlensA_core RT AF 4 CLCORE ITAB.

Lemma aG_CODELENS_ok4 : arm_cpsg RT 4 CODELENS PC_CODELENS (arm_CODELENS ivar_ref 4) 2.
Proof.
  intros X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HM CR.
  destruct (ILOOPh_of_ILOOP RT X w Σ _ _ _ _ _ _ ms HL) as (q & HK & _ & _ & _ & _ & _ & HH).
  exact (CLCORE X w Σ PMc q ms FDO MST EF HK (CLE_of_hhome _ _ _ HH) XO HS HW HT HP HM CR).
Qed.

Lemma arms_okG_4 : arms_okG RT 4.
Proof.
  constructor.
  - exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_HEAD_okG RT AF 4)).
  - exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_DICTID_okG RT AF 4 ltac:(lia))).
  - exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_DICT_okG RT AF 4 ltac:(lia))).
  - exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_TYPE_okG RT AF 4 ltac:(lia))).
  - exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_TYPEDO_okG RT AF 4 ltac:(lia))).
  - exact (arm_STORED_okG RT AF 4 CPCORE ltac:(lia)).
  - exact (arm_COPY__okG RT AF 4 CPCORE).
  - exact (arm_COPY_okG RT 4 CPCORE).
  - exact (arm_TABLE_okG RT AF 4 LLCORE).
  - exact (arm_LENLENS_okG RT AF 4 CLCORE ITAB).
  - exact aG_CODELENS_ok4.
  - exact A_LEN_.
  - exact A_LEN.
  - exact A_LENEXT.
  - exact A_DIST.
  - exact A_DISTEXT.
  - exact A_MATCH.
  - exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_LIT_okG RT AF 4)).
  - exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_CHECK_okG RT AF ADLER32 4)).
  - exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_LENGTH_okG RT AF 4)).
  - first [ exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_DONE_okG RT AF 4)) | exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_DONE_okG RT 4)) ].
  - first [ exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_BAD_okG RT AF 4)) | exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_BAD_okG RT 4)) ].
  - first [ exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_MEM_okG RT AF 4)) | exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_MEM_okG RT 4)) ].
Qed.
End HAVE4.
