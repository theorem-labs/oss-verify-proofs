(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate A_j2pRep2 to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/ARepInit_kit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainExport. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ARep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pStk. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pShd. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pKb. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pFldC.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

 
Definition jX : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.aconc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.mkAConc (fun _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.mkXClass [] []) [].

 
Lemma rw_zeros_sub : forall segs (m : mem) A n k len, rw_cells segs m A [CB (Z.to_nat n) (zeros n)] ->
  0 <= k -> 0 <= len -> k + len <= n -> rw_cells segs m (A + k) [CB (Z.to_nat len) (zeros len)].
Proof.
  intros segs m A n k len [[_ B] W] H1 H2 H3.
  cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. cbn [cells_size csize] in W. rewrite Nat.add_0_r in W.
  destruct B as (B0 & B1 & B2). destruct W as (W0 & W1 & W2). unfold zeros in *. rewrite repeat_length in B1, B2.
  split; [split|].
  - cbn. split; [rewrite repeat_length; reflexivity | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. rewrite repeat_length. split; [lia|].
    intros i Hi. rewrite ?repeat_length in Hi. rewrite nth_error_repeat by lia.
    specialize (B2 (Z.to_nat k + i)%nat ltac:(lia)). rewrite nth_error_repeat in B2 by lia.
    replace (A + Z.of_nat (Z.to_nat k + i)) with (A + k + Z.of_nat i) in B2 by lia. exact B2.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|]. intros i Hi.
    specialize (W2 (k + i) ltac:(lia)). replace (A + (k + i)) with (A + k + i) in W2 by lia. exact W2.
Qed.

Lemma u32s_zero : forall n, u32s (repeat (Z_to_bv 64 0) n) = repeat (Z_to_bv 8 0) (4 * n).
Proof.
  induction n as [|n IH]; [reflexivity|]. cbn [repeat u32s]. rewrite IH.
  replace (4 * S n)%nat with (S (S (S (S (4 * n)))))%nat by lia. reflexivity.
Qed.
Lemma u64s_zero : forall n, u64s (repeat (Z_to_bv 64 0) n) = repeat (Z_to_bv 8 0) (8 * n).
Proof.
  induction n as [|n IH]; [reflexivity|]. cbn [repeat u64s]. rewrite IH.
  replace (8 * S n)%nat with (S (S (S (S (S (S (S (S (8 * n)))))))))%nat by lia. reflexivity.
Qed.

Lemma zeros_u32arr : forall segs (m : mem) A n, rw_cells segs m A [CB (Z.to_nat (4 * Z.of_nat n)) (zeros (4 * Z.of_nat n))] ->
  u32arr segs m A (repeat (Z_to_bv 64 0) n).
Proof.
  intros segs m A n [[_ B] W]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  cbn [cells_size csize] in W. rewrite Nat.add_0_r in W.
  assert (E : u32s (repeat (Z_to_bv 64 0) n) = zeros (4 * Z.of_nat n)).
  { unfold zeros. rewrite u32s_zero. f_equal. lia. }
  split; [rewrite E; exact B|]. rewrite repeat_length. replace (4 * Z.of_nat n) with (Z.of_nat (Z.to_nat (4 * Z.of_nat n))) by lia.
  exact W.
Qed.

Lemma zeros_u64arr : forall segs (m : mem) A n, rw_cells segs m A [CB (Z.to_nat (8 * Z.of_nat n)) (zeros (8 * Z.of_nat n))] ->
  u64arr segs m A (repeat (Z_to_bv 64 0) n).
Proof.
  intros segs m A n [[_ B] W]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  cbn [cells_size csize] in W. rewrite Nat.add_0_r in W.
  assert (E : u64s (repeat (Z_to_bv 64 0) n) = zeros (8 * Z.of_nat n)).
  { unfold zeros. rewrite u64s_zero. f_equal. lia. }
  split; [rewrite E; exact B|]. rewrite repeat_length. replace (8 * Z.of_nat n) with (Z.of_nat (Z.to_nat (8 * Z.of_nat n))) by lia.
  exact W.
Qed.

Section JR2.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Variable U : list (list Z).
  Let usp := bv_unsigned (en_sp en).
  Let L := jL usp V U.

   
  Lemma j_v344 : 0 <= 16 * V 6%nat + -4096 * V 344%nat + 3935 <= 4095 /\ 0 <= V 344%nat <= 1.
  Proof.
    pose proof (pfact_find V _ (PVar 344 0 1) (j_pfc en inp w V m mo J) ltac:(vm_compute; reflexivity)) as P1.
    pose proof (pfact_find V _ (PRange (ZAdd (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit (-4096)) (ZV 344))) (ZLit 3935))
                                  0 4095) (j_pfc en inp w V m mo J) ltac:(vm_compute; reflexivity)) as P2.
    cbn [pfact_ok zv] in P1, P2. unfold two64 in P2.
    pose proof (j_V6 _ _ _ _ _ _ J) as E6. pose proof (j_V _ _ _ _ _ _ J 6%nat) as B6.
    assert (B6' : 16 * V 6%nat <= 4095) by (rewrite E6; Z.div_mod_to_equations; lia).
    clear - P1 P2 B6 B6'. change (2 ^ 64) with 18446744073709551616 in *. Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma j_top :OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L = 32768 * V 0%nat + 4096 * V 10%nat + 4096 * V 344%nat.
  Proof.
    pose proof (j_usp en inp w V m mo J) as (R & M16). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KEND in R.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top, L. rewrite jL_sp0 by exact M16.
    pose proof (pfact_find V _ (PVar 344 0 1) (j_pfc en inp w V m mo J) ltac:(vm_compute; reflexivity)) as P1.
    pose proof (pfact_find V _ (PRange (ZAdd (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit (-4096)) (ZV 344))) (ZLit 3935))
                                  0 4095) (j_pfc en inp w V m mo J) ltac:(vm_compute; reflexivity)) as P2.
    cbn [pfact_ok zv] in P1, P2. unfold two64 in P2.
    pose proof (j_Vsp _ _ _ _ _ _ J) as SP. pose proof (j_V6 _ _ _ _ _ _ J) as E6.
    pose proof (j_V _ _ _ _ _ _ J 6%nat) as B6.
    assert (B6' : 16 * V 6%nat <= 4095) by (rewrite E6; Z.div_mod_to_equations; lia).
    fold usp in SP, E6. unfold page_round_up_Z, page_size.
    assert (Q : 0 <= 16 * V 6%nat + -4096 * V 344%nat + 3935 < 2 ^ 64).
    { clear - P1 P2 B6 B6'. change (2 ^ 64) with 18446744073709551616 in *. Z.div_mod_to_equations. lia. }
    rewrite Z.mod_small in P2 by exact Q.
    rewrite <- SP. clear - P1 P2 B6 B6'.
    Z.div_mod_to_equations. nia.
  Qed.

  Lemma j_bot : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_bot L = 32768 * V 0%nat + 4096 * V 10%nat + 4096 * V 344%nat - 8388608.
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_bot. rewrite j_top. lia. Qed.
End JR2.
