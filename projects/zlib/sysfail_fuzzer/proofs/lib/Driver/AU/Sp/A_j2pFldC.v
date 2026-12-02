(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate A_j2pFldC to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AS/PrimaryShadow0.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainExport. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require MainEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Step Frame Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require SAUSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require SAUSpInv. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RDriver_ifaceSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SysfailMainStmtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pStk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

 
Definition pfact_eqb (f g : pfact) : bool :=
  match f, g with
  | PVar n lo hi, PVar n' lo' hi' => Nat.eqb n n' && Z.eqb lo lo' && Z.eqb hi hi'
  | PRange e lo hi, PRange e' lo' hi' => zexp_eqb e e' && Z.eqb lo lo' && Z.eqb hi hi'
  | PDisj a n b k, PDisj a' n' b' k' => zexp_eqb a a' && Z.eqb n n' && zexp_eqb b b' && Z.eqb k k'
  | PDisjS a n b k, PDisjS a' n' b' k' => zexp_eqb a a' && zexp_eqb n n' && zexp_eqb b b' && zexp_eqb k k'
  | _, _ => false
  end.

Lemma pfact_eqb_eq : forall f g, pfact_eqb f g = true -> f = g.
Proof.
  intros f g H. destruct f, g; cbn in H; try discriminate;
    repeat match goal with K : (_ && _) = true |- _ => apply andb_prop in K as [? K] end;
    repeat match goal with
           | K : zexp_eqb _ _ = true |- _ => apply zexp_eqb_eq in K
           | K : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in K
           | K : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in K end; subst; reflexivity.
Qed.

Lemma pfact_find : forall V (l : list pfact) f, Forall (pfact_ok V) l -> existsb (pfact_eqb f) l = true -> pfact_ok V f.
Proof.
  intros V l f HF HE. apply existsb_exists in HE as (g & Hin & Hg). apply pfact_eqb_eq in Hg. subst g.
  exact (proj1 (Forall_forall _ _) HF f Hin).
Qed.

Section FldC.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Variable U : list (list Z).

  Let usp := bv_unsigned (en_sp en).
  

  Definition j_lo : Z := usp - MainEntry.A_STKW.

  Lemma j_pfc : Forall (pfact_ok V) asan_pure_facts.
  Proof. pose proof (j_pf _ _ _ _ _ _ J) as H. apply Forall_app in H. exact (proj1 H). Qed.

  Lemma j_amp_stk : stk psegsAUS m j_lo (usp - 48).
  Proof. unfold j_lo, usp. apply (j_stk_main en inp w V m mo J). unfold MainEntry.A_STKW, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.STKW. lia. Qed.

  Lemma j_amp_lo : ATOP + 4096 <= j_lo /\ j_lo <= usp - 48 - SysfailMainStmtAU.MN_STACK_A.
  Proof.
    unfold j_lo, SysfailMainStmtAU.MN_STACK_A, SysfailMainStmtAU.A_MN_FRAME, RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU, SAUSpInv.TR_STACK_SAU, SAUSpFrame.SAU_TR_FRAME,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ARM_STACK_A, MainEntry.A_STKW, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.STKW.
    rewrite HAT. unfold usp. lia.
  Qed.

  Lemma j_amp_sp0 : usp - 48 - SysfailMainStmtAU.A_MN_FRAME + 128 = ABase.al_sp0 (jL usp V U).
  Proof.
    rewrite jL_sp0 by exact (proj2 (j_usp en inp w V m mo J)). unfold SysfailMainStmtAU.A_MN_FRAME. lia.
  Qed.

  Lemma j_amp_usp : usp mod 16 = 0 /\ HIGHMEM_LO <= j_lo.
  Proof.
    pose proof (j_usp en inp w V m mo J) as (R & M). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in R. split; [exact M|].
    unfold j_lo, HIGHMEM_LO, MainEntry.A_STKW, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.STKW. unfold usp in *. lia.
  Qed.

   
  Lemma j_amp_shz : stk_shz0 psegsAUS m (usp - 48) SysfailMainStmtAU.MN_STACK_A.
  Proof.
    pose proof (j_usp en inp w V m mo J) as (R & M). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in R. pose proof (j_Vsp _ _ _ _ _ _ J) as SP.
    pose proof (j_V6 _ _ _ _ _ _ J) as E6. pose proof (Z.mod_pos_bound (bv_unsigned (en_sp en)) 4096 ltac:(lia)).
    unfold stk_shz0. apply (j_shz0 en inp w V m mo J);
      unfold SysfailMainStmtAU.MN_STACK_A, SysfailMainStmtAU.A_MN_FRAME, RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU, SAUSpInv.TR_STACK_SAU, SAUSpFrame.SAU_TR_FRAME,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ARM_STACK_A; unfold usp in *;
      [ |lia|lia].
    assert (16 * V 6%nat <= 4095) by (rewrite E6; Z.div_mod_to_equations; lia). lia.
  Qed.

  Lemma j_amp_shw : stk_shw psegsAUS m (usp - 48) SysfailMainStmtAU.MN_STACK_A.
  Proof.
    pose proof (j_usp en inp w V m mo J) as (R & M). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR in R. pose proof (j_Vsp _ _ _ _ _ _ J) as SP.
    pose proof (j_V6 _ _ _ _ _ _ J) as E6. pose proof (Z.mod_pos_bound (bv_unsigned (en_sp en)) 4096 ltac:(lia)).
    unfold stk_shw. apply (j_shw en inp w V m mo J);
      unfold SysfailMainStmtAU.MN_STACK_A, SysfailMainStmtAU.A_MN_FRAME, RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU, SAUSpInv.TR_STACK_SAU, SAUSpFrame.SAU_TR_FRAME,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ARM_STACK_A; unfold usp in *;
      [ |lia|lia].
    assert (16 * V 6%nat <= 4095) by (rewrite E6; Z.div_mod_to_equations; lia). lia.
  Qed.

  Lemma j_amp_argc : (length (in_argv inp) < 2 ^ 31)%nat.
  Proof.
    pose proof (pfact_find V _ (PVar 1 1 1024) j_pfc ltac:(vm_compute; reflexivity)) as H. cbn [pfact_ok] in H.
    rewrite (j_V1 _ _ _ _ _ _ J) in H.
    assert (Z.of_nat (length (in_argv inp)) < 2 ^ 31) by lia. lia.
  Qed.
End FldC.
