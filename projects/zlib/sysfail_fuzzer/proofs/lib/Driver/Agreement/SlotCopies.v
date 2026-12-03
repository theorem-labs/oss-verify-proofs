(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA MokCapsSA MokCapsKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require Import SlotBudget.
Local Open Scope Z_scope.
#[local] Abbreviation ds := (dstate aptr DslZlibS.zt DslZlibS.zobj).
Section Slots.
  Context {rc : runConstT}.
  Variables (nm : nat) (resv : list (Z*Z)) (B6 L6 B8 NL0 NA0 N0 Y0 ks : Z) (h : Z -> Z).
  Variable own : list (aptr * Z) -> PStateA -> Model -> Prop.
  Variable req : list (aptr * Z) -> Z -> Prop.
  #[local] Abbreviation logok := (MokCapsSA.LOGOK req).
  Hypothesis replay : MokLogicSA.REPLAY_RULE nm resv B6 L6 B8 NL0 NA0 N0 Y0 ks h own logok.
  Hypothesis mem : MokLogicSA.AMALLOC_RULE nm resv B6 L6 B8 NL0 NA0 N0 Y0 ks h own req.
  #[local] Abbreviation DB := (MokPrimSA.DB nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own).
  Lemma keep ceiling kind p X kb c j F : ceiling < 2^31 -> 0 <= c -> 15 <= j <= 64 ->
    MokPrimSA.flaws req logok X F -> kind <> 0 ->
    MokLogicSA.dspecT nm (DB X kb (c+16) (fun d => F d /\ remaining ceiling j d))
      (ZArmsD.keepD (amallocD resv) afreeD kind p)
      (fun _ => DB X kb c (fun d => F d /\ remaining ceiling (j-15) d)).
  Proof.
    intros Max C J Laws Kind. apply MokPrimSA.dspecT_pt. intro d0.
    eapply MokLogicSA.dspecT_conseq with (P:=fun d s mo R A n0 =>
      remaining ceiling j d0 /\ DB X kb (c+16) (fun d => F d /\ MokPrimSA.WTA (spent j d0) (origin j d0) d) d s mo R A n0).
    - apply MokPrimSA.dspecT_pure_pre. intro R0.
      eapply MokLogicSA.dspecT_conseq.
      + eapply MokPrimSA.keep_DB with (kb:=kb) (k:=spent j d0) (d00:=origin j d0) (F:=F);
        first [exact replay|exact C|exact Laws|exact Kind|exact mem|
               change (spent j d0 + 15 <= 64); unfold spent; pose proof (Z.le_min_r (d_alloc_n d0) (64-j)); lia].
      + intros d s mo R A n B. eapply MokPrimSA.DB_weak; [|exact B]. change (c+15+1<=c+16); lia.
      + intros i d s mo R A n0 (D & [F0 W] & B).
        exact (conj D (conj (conj F0 (finish _ _ _ _ R0 W)) B)).
    - intros d s mo R A n0 (-> & D & [F0 R0] & B). split; [exact R0|].
      exact (conj D (conj (conj F0 (start ceiling j d0 Max ltac:(lia) R0)) B)).
    - intros; assumption.
  Qed.

End Slots.
