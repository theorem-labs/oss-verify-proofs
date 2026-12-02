(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD DslMonad DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD GzEaOpsD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA GzEaWrapD EaKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA ZSerDI ZSerS.
Local Open Scope Z_scope.

Definition table (valid : gzst -> Prop) (hs : list (handle zobj)) := forall i g,
  h_p (nthN i hs h_empty) = Some (ZO_gz g) -> valid g.

Lemma put valid hs i e : table valid hs ->
  (forall g, h_p e = Some (ZO_gz g) -> valid g) -> table valid (set_nthN i hs e).
Proof.
  intros original entry j g payload.
  destruct (BudKeepD.nthN_set_nthN_cases hs i j e h_empty) as [same|old]; rewrite same in payload || rewrite old in payload; eauto.
Qed.

Lemma forget_fd_table valid hs fd : table valid hs -> table valid (forget_fd fd hs).
Proof.
  intros original i g payload. unfold forget_fd in payload.
  destruct (GzEaWrapD.forget_first_nth K_FD (same_fd fd) hs i) as [old|empty];
    [rewrite old in payload; exact (original i g payload)|rewrite empty in payload; discriminate].
Qed.

Section Slots.
  Context {rc : runConstT} (resv : list (Z * Z)) (sc : Z).
  Local Notation dm := (amallocD resv).
  Local Notation KILLP := (z_killS (zkillD_def (St:=PStateA) dm afreeD) (zkillD_inf dm afreeD) (zkillD_gz dm afreeD)).
  Local Notation KHT := GzEaOpsD.KH.
  Local Notation step := (ZArmsModelSA.ZSTEPSA resv sc).
  Local Notation target := (DslZlibDSA.zlib_targetSA resv step (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS).
  Definition arm k := if N.eqb k 27 then dtD_step target 27%N else step k.

Lemma KHT_of_KH0 : forall (Hh : list (handle zobj) -> Prop) {A} (m : MD PStateA aptr zt zobj A), BudKeepD.KH m -> KHT Hh m.
Proof.
  intros Hh A m H. apply dT_at. intros d0 H0.
  eapply dT_conseq; [exact (H (d_h d0))| intros d ->; reflexivity|].
  intros a d E. rewrite E. exact H0.
Qed.

Section KillSites.
  Variable Hh : list (handle zobj) -> Prop.
  Variable G : GzStateS.gzst -> Prop.
  Hypothesis Hh_set : forall h i e, Hh h -> (forall g, h_p e = Some (ZO_gz g) -> G g) -> Hh (set_nthN i h e).

  Lemma KHg_hclear : forall slot, KHT Hh (dsl_hclear (St:=PStateA) KILLP slot).
  Proof using Hh_set.
    intros slot. unfold dsl_hclear, DslPrimD.ret, DslPrimD.modify.
    apply KH_bind; [apply KH_of_KHS, KHS_handle_at| intros e].
    apply KH_if; [apply KH_ret|].
    apply KH_bind; [| intros _; apply KHT_of_KH0, BudKeepD.KH_kill].
    apply KH_modify. intros d H. destruct d. cbn. apply Hh_set; [exact H|]. intros g Hg. discriminate Hg.
  Qed.

  Lemma KHg_hput : forall (L : dsl_limits) kind p n, (forall g, p = Some (ZO_gz g) -> G g) ->
    KHT Hh (dsl_hput (St:=PStateA) L KILLP kind p n).
  Proof using Hh_set.
    intros L kind p n Hp. unfold dsl_hput, DslPrimD.ret, DslPrimD.modify.
    apply KH_bind; [apply KH_of_KHS, KHS_choice| intros slot].
    apply KH_bind; [apply KHg_hclear| intros _].
    apply KH_bind; [| intros _; apply KH_ret].
    apply KH_modify. intros d H. destruct d. cbn. apply Hh_set; [exact H|]. cbn. exact Hp.
  Qed.

  Lemma KHg_hdrop : forall (L : dsl_limits) kind, KHT Hh (dsl_hdrop (St:=PStateA) L KILLP kind).
  Proof using Hh_set.
    intros L kind. unfold dsl_hdrop, DslPrimD.ret.
    apply KH_bind; [apply KH_of_KHS, KHS_choice| intros start].
    apply KH_bind; [apply dT_get; intros d0 H0; exact H0| intros d].
    destruct (hscan _ _ _ _ _ _); [| apply KH_ret].
    apply KH_bind; [apply KHg_hclear| intros _]. apply KH_ret.
  Qed.
End KillSites.

  Lemma low valid k : (k<=34)%N -> KHT (table valid) (arm k).
  Proof.
    set (slots := table valid). intros K. assert (Hn : (N.to_nat k <= 34)%nat) by lia.
    rewrite <- (N2Nat.id k). generalize dependent (N.to_nat k). clear k K. intros n Hn.
    pose proof (put valid) as set_slot.
    assert (HS : forall h i e, slots h -> (forall g, h_p e <> Some (ZO_gz g)) -> slots (set_nthN i h e)).
    { intros h i e H E. apply set_slot; [exact H|intros g payload; exfalso; exact (E g payload)]. }
    pose proof (KHg_hclear slots valid set_slot) as HC.
    pose proof (KHg_hput slots valid set_slot) as HP.
    pose proof (KHg_hdrop slots valid set_slot) as HD.
    pose proof (forget_fd_table valid) as forget.
    destruct n as [|n]; [exact (KH_op0 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op1 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op2 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op3 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op4 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op5 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op6 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op7 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op8 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op9 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op10 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op11 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op12 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op13 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op14 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op15 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op16 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op17 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op18 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op19 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op20 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op21 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op22 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op23 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op24 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op25 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op26 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [change (KHT slots (@op_mutateS PStateA aptr dm psa_so set_so_psa (zkillD_def dm afreeD) (zkillD_inf dm afreeD) (zkillD_gz dm afreeD))); unfold op_mutateS; kh_tac|].
    destruct n as [|n]; [exact (KH_op28 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op29 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op30 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op31 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op32 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op33 dm afreeD psa_so set_so_psa slots valid HS HC HP HD)|].
    destruct n as [|n]; [exact (KH_op34 dm afreeD psa_so set_so_psa slots valid HS forget HC HP HD)|].
    lia.
  Qed.
End Slots.
