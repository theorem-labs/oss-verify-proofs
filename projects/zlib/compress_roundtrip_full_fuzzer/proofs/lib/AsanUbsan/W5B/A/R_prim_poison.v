(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/R_prim_poison.v, from W5A md5                                  *)
(* w5a-carry (            ): A/R_prim_poison.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Walk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_setshadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_poison.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation mem := (word -> option byte).

Definition PCP : mem -> Prop := ps_cells.

Lemma PCP_framed : PC_framed PCP.
Proof. unfold PC_framed, PCP. intros m m' W PS MU WM HD. exact (ps_cells_framed m m' W PS MU WM HD). Qed.

Lemma PCP_stmt : poison_stmt PCP.
Proof.
  unfold poison_stmt. intros until shj. intros Ha Hn Hn0 HH Hend SH PS ST HLOH HLO HSP MI.
  assert (HA : ps_args_ok a n) by (unfold ps_args_ok, kHighMemEnd; split; [split; [exact Ha| split; [exact Hn| exact Hn0]]| right; lia]).
  pose proof (ps_shad_range a n HA) as (SR1 & SR2 & SR3 & SR4).
  eapply evt_mono; [eapply (poison_small_spec ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc m a n 250 lo shj); try eassumption; lia |].
  intros ms' PO. unfold poison_small_post in PO. destruct_exs PO. destruct PO as (E & MU & WM & MI' & RW & ST').
  subst ms'. unfold poison_post.
  do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact RW|]. split; [exact ST'|].
  apply (PCP_framed m _ _ PS MU WM). unfold kHighShadowEnd in *. destruct ST as [HL0 _].
  cbn [disjoint_from]. unfold img_hull_lo, img_hull_hi. lia.
Qed.
