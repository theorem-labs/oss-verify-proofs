(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtCfE2HomeAX — rider R1 in       's cf_e2 form (g-residue,           ;               gzcall-cf-r2).  NEW.
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
    The instance law the inflate K call needs once rta_inflate_specJK cites call_contractJ2c .. cf_e2: at AX, the
    env, a home at s0 (the run state's, inside the held fake frame) and the jal's return address         give
    GzCallCfA.cf_e2.  cf_e2 IS RtCfHomeAX.cf_inflate_rt_AX's conclusion (same body), so this closes by conversion. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtEnvA0 AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtShome AsanOnly.ZL2W.GzCallCfA
  AsanOnly.ZL2W.RtCfHomeAX.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section CfE2Home.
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

Lemma cf_e2_home_AX : forall (c : rcX) (s : St) (m : mem) (O : list (ptr * Z)) (ra sp tp s0 : word) (lo n : Z),
  envAX (St := St) addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB c s m O sp tp lo ->
  RtShome.shome (ffrAX (St := St)) (ffheldAX (St := St) rts ART rt_frames rt_flag5) c s m (bv_unsigned s0) n -> 0 <= n ->
  bv_unsigned ra = 0x8794c ->
  GzCallCfA.cf_e2 ra sp s0 m.
Proof.
  intros c s m O ra sp tp s0 lo n E H N ER.
  exact (RtCfHomeAX.cf_inflate_rt_AX addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB
           c s m O ra sp tp s0 lo n E H N ER).
Qed.
End CfE2Home.
