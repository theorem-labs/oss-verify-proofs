(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtCfE2HomeBX —                    (                           s1: the B dischargers of ICK / ICKF).  NEW.
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
    The caller-frame fact HCF that RtM2IcWJKB / RtM2IcFJKB ask (GzCallCfB.cf_e2 at the jal's return address
           ), at B's AX env.  The B twin of RtCfE2HomeAX: RtCfHomeAX.cf_home_envAX carried to RtEnvBX / RtShomeB (a
    home lies in the held fake frame; envAX puts that whole frame below lo, and lo <= sp, so fp_stop holds by its first
    disjunct), then GzCallCfB.cf_e2_of_fp_stop (B's SITE_TRACES trace [       ;        ], ras = []). *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtEnvB0 AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtShomeB AsanUbsan.ZL2W.GzCallCfB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.R_unwind_chain.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section CfE2HomeB.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable rts : Type.
Variable ART : rts -> mem -> Prop.
Variable rt_live : rts -> list (Z * Z).
Variable rt_frames : rts -> list (Z * nat).
Variable rt_sp0 : rts -> Z.
Variable rt_ceil : rts -> Z.
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.

Local Notation envX := (envAX (St := St) addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation shomeX := (RtShomeB.shome (ffrAX (St := St)) (ffheldAX (St := St) rts ART rt_frames rt_flag5)).

(** a frame pointer into the held fake frame stops ASan's unwinder at any call made below lo (RtCfHomeAX's, at B) *)
Lemma cf_home_envBX : forall (c : rcX) (s : St) (m : mem) (O : list (ptr * Z)) (sp tp s0 : word) (lo n : Z),
  envX c s m O sp tp lo -> shomeX c s m (bv_unsigned s0) n -> 0 <= n ->
  AsanUbsan.W5B.A.R_unwind_chain.fp_stop (bv_unsigned sp) (bv_unsigned s0).
Proof.
  intros c s m O sp tp s0 lo n
    (Σ & _ & _ & _ & LOSP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FFL & _)
    (FF & (EFF & _) & _ & H1 & H2) N.
  subst FF. left. unfold rta_ff_size in *. lia.
Qed.

(** HCF of RtM2IcWJKB / RtM2IcFJKB, word for word *)
Lemma cf_e2_home_BX : forall (c : rcX) (s : St) (m : mem) (O : list (ptr * Z)) (ra sp tp s0 : word) (lo n : Z),
  envX c s m O sp tp lo -> shomeX c s m (bv_unsigned s0) n -> 0 <= n ->
  bv_unsigned ra = 0x8796c ->
  GzCallCfB.cf_e2 ra sp s0 m.
Proof.
  intros c s m O ra sp tp s0 lo n E H N ER.
  exact (GzCallCfB.cf_e2_of_fp_stop ra sp s0 m ER (cf_home_envBX c s m O sp tp s0 lo n E H N)).
Qed.
End CfE2HomeB.
