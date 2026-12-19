(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.plain_halts_any_exit Require Import RunCtx.
From LinuxProcessSemantics.LinuxProcessSem Require State Run.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_checksum_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.plain_halts_any_exit Require Import PropExec CatExec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require Import CatSim.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.plain_halts_any_exit Require Import SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem U0FuzzBase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.plain_halts_any_exit Require Import LiaFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Existing Instance fx0.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation W8 v := (word_to_le_bytes 8 v).

Definition m13 (m : word -> option byte) (usp : Z) (regs : bvmap 5 word) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes m
    (Z_to_bv 64 (usp - 8)) (W8 (getr regs 1)))
    (Z_to_bv 64 (usp - 16)) (W8 (getr regs 8)))
    (Z_to_bv 64 (usp - 24)) (W8 (getr regs 9)))
    (Z_to_bv 64 (usp - 32)) (W8 (getr regs 18)))
    (Z_to_bv 64 (usp - 40)) (W8 (getr regs 19)))
    (Z_to_bv 64 (usp - 48)) (W8 (getr regs 20)))
    (Z_to_bv 64 (usp - 56)) (W8 (getr regs 21)))
    (Z_to_bv 64 (usp - 64)) (W8 (getr regs 22)))
    (Z_to_bv 64 (usp - 72)) (W8 (getr regs 23)))
    (Z_to_bv 64 (usp - 80)) (W8 (getr regs 24)))
    (Z_to_bv 64 (usp - 88)) (W8 (getr regs 25)))
    (Z_to_bv 64 (usp - 96)) (W8 (getr regs 26)))
    (Z_to_bv 64 (usp - 104)) (W8 (getr regs 27)).

Lemma ustk8 {RCa1 : RunCtx}  : forall (m m' : word -> option byte) (usp z : Z),
  store_ok (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments USEGS rc_inp rc_sp rc_mb) m (Z_to_bv 64 (usp - 112)) 112 = true -> 112 <= usp < two64 -> mem_grows m m' ->
  usp - 112 <= z -> z + 8 <= usp -> store_ok (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments USEGS rc_inp rc_sp rc_mb) m' (Z_to_bv 64 z) 8 = true.
Proof.
  intros m m' usp z Hstk Husp Hg Hlo Hhi.
  eapply store_ok_mono; [exact Hg|].
  eapply (store_ok_sub (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments USEGS rc_inp rc_sp rc_mb) m (Z_to_bv 64 (usp - 112)) _ 112 8);
    [u_norm; lia | exact Hstk | u_norm; lia
    | u_norm; change (Z.of_nat 8) with 8%Z; change (Z.of_nat 112%nat) with 112%Z; lia].
Qed.

Ltac grows := repeat (first [ apply mem_grows_refl | eapply mem_grows_trans; [| apply wbytes_grows] ]).

Lemma m13_grows : forall m usp regs, mem_grows m (m13 m usp regs).
Proof. intros. unfold m13. grows. Qed.

Ltac fm1 := eapply frame_mod_trans_same;
    [| eapply frame_mod_weaken; [| apply frame_mod_wbytes; rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia];
       intros a [Ha _]; split; [|exact I]; rewrite lenW8; change (Z.of_nat 8) with 8%Z;
       intros Hin; apply Ha; unfold in_rng in *; revert Hin; u_norm; lia ].

Lemma m13_frame : forall m usp regs, 112 <= usp < two64 ->
  frame_mod m (m13 m usp regs) [(Z_to_bv 64 (usp - 112), 112%Z)].
Proof.
  intros m usp regs Husp. unfold m13. repeat fm1. apply frame_mod_refl.
Qed.

Lemma m13s_frame : forall m usp regs (v : word), 112 <= usp < two64 ->
  frame_mod m (wbytes (m13 m usp regs) (Z_to_bv 64 (usp - 112)) (W8 v)) [(Z_to_bv 64 (usp - 112), 112%Z)].
Proof.
  intros m usp regs v Husp. unfold m13. repeat fm1. apply frame_mod_refl.
Qed.

Lemma frame_ro {RCa1 : RunCtx}  : forall m usp, 112 <= usp < two64 ->
  store_ok (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments USEGS rc_inp rc_sp rc_mb) m (Z_to_bv 64 (usp - 112)) 112 = true -> img_ok m -> RO_HI <= usp - 112 \/ usp <= RO_LO.
Proof.
  intros m usp Husp Hstk Hi.
  pose proof (store_ok_off_ro m (usp - 112) 112%nat Hstk ltac:(lia) ltac:(change (Z.of_nat 112%nat) with 112%Z; lia)
                ltac:(change (Z.of_nat 112%nat) with 112%Z; lia) Hi) as Hro.
  change (Z.of_nat 112%nat) with 112%Z in Hro. lia.
Qed.

Lemma m13_img {RCa1 : RunCtx}  : forall m usp regs, 112 <= usp < two64 ->
  store_ok (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments USEGS rc_inp rc_sp rc_mb) m (Z_to_bv 64 (usp - 112)) 112 = true -> img_ok m -> img_ok (m13 m usp regs).
Proof.
  intros m usp regs Husp Hstk Hi.
  pose proof (frame_ro m usp Husp Hstk Hi) as Hro. unfold RO_LO, RO_HI in Hro.
  unfold m13.
  repeat (apply img_ok_wbytes; [ | rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; unfold RO_LO, RO_HI; lia
                                 | rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia ]).
  exact Hi.
Qed.
