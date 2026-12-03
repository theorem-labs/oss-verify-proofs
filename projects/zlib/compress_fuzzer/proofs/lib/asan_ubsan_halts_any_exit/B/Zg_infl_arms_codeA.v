(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (STACK_SPAN as the guaranteed stack span and the string-end bounds below USTACK_TOP). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_defs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 30 of its 39 lines of code are new or changed and 270 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs RT_iface D_defs D_kit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZA_ikit ZA_env ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA
  Zg_infl_defsA Zg_infl_t_kitA Zg_infl_ifaceA
  Zg_infl_a_matchA Zg_infl_a_match2A Zg_infl_a_distextA Zg_infl_a_dist1A Zg_infl_a_distA Zg_infl_a_lenextA Zg_infl_a_len1A Zg_infl_a_lenA Zg_infl_a_lenfastA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CODE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis INFFAST : inflate_fast_specA RT.

Definition matchG_coreC : match_coreG RT := matchG_core RT AF.
Definition distG_coreC : dist_coreG RT := distG_core RT AF matchG_coreC.
Definition lenfastGC : len_fastG RT := lenfastG RT AF INFFAST.
Definition lenG_coreC : len_coreG RT := lenG_core RT AF distG_coreC lenfastGC.
Definition lenG__coreC : len__coreG RT := lenG__core RT AF distG_coreC lenfastGC.

Lemma aG_MATCH_ok : forall flush, arm_cpsg RT flush MATCH PC_MATCH (arm_MATCH ivar_ref) 0.
Proof. intros flush. exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_MATCH_okG RT AF flush)). Qed.
Lemma aG_DISTEXT_ok : forall flush, arm_cpsg RT flush DISTEXT PC_DISTEXT (arm_DISTEXT ivar_ref) 0.
Proof. intros flush. exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_DISTEXT_okG RT AF matchG_coreC flush)). Qed.
Lemma aG_DIST_ok : forall flush, arm_cpsg RT flush DIST PC_DIST (arm_DIST ivar_ref) 0.
Proof. intros flush. exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_DIST_okG RT AF matchG_coreC flush)). Qed.
Lemma aG_LENEXT_ok : forall flush, arm_cpsg RT flush LENEXT PC_LENEXT (arm_LENEXT ivar_ref) 0.
Proof. intros flush. exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_LENEXT_okG RT AF distG_coreC flush)). Qed.
Lemma aG_LEN_ok : forall flush, arm_cpsg RT flush LEN PC_LEN (arm_LEN ivar_ref) 0.
Proof. intros flush. exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_LEN_okG RT AF distG_coreC lenfastGC flush)). Qed.
Lemma aG_LEN__ok : forall flush, arm_cpsg RT flush LEN_ PC_LEN_ (arm_LEN_ ivar_ref) 0.
Proof. intros flush. exact (arm_cpsg_of_stmtg RT AF _ _ _ _ (arm_LEN__okG RT AF distG_coreC lenfastGC flush)). Qed.
End CODE.
