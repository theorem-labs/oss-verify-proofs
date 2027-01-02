(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                              md5                                  *)
(* For each allocator (W5BC/ZAllocator.v). *)
(* [N4a]                     c14
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_arms_codeA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (5) *)
(* w5b-carry P4 (          ):
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_arms_codeA.v from
  cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_arms_codeA.v, source md5
  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_matchA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.BI.Zg_infl_a_match2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_distextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_dist1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_distA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_lenextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_len1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_lenA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_lenfastA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CODE.
Context {ALLOC : allocator}.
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
