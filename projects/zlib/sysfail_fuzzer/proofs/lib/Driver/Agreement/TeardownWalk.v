(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD DslRunD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA MokCapsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require TeardownState.
Import ListNotations.
Local Open Scope Z_scope.

Section Walk.
  Context {rc : runConstT}.
  Variable NMAX : nat.
  Variable RESV : list (Z * Z).
  Variables B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z.
  Variable H : Z -> Z.
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  #[local] Abbreviation DS := (dstate aptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation MD := (DslMonad.MD PStateA aptr DslZlibS.zt DslZlibS.zobj).
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  Variable LOGOK : list (aptr * Z) -> DS -> list ZHooksD.zev -> Prop.
  #[local] Abbreviation dspec := (MokLogicSA.dspecT NMAX).
  #[local] Abbreviation DB := (MokPrimSA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Abbreviation VMP := (MokPrimSA.VMP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Abbreviation KILL := (MokPrimSA.KILLD_SA RESV).
  Hypothesis replay : MokLogicSA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis frames : forall Xdrv, MokPrimSA.flaws REQOK LOGOK Xdrv (MokCapsSA.CAPS Xdrv).
  Variable Xdrv : list (aptr * Z).

  Definition budget {X} (cost : Z) (F G : DS -> Prop) (m : MD X) : Prop :=
    forall kb c t, 0 <= c -> t + cost < 2^31 ->
      dspec (DB Xdrv kb (c + cost) (fun d => F d /\ 0 <= d_alloc_n d <= t)) m
        (fun _ => DB Xdrv kb c (fun d => G d /\ 0 <= d_alloc_n d <= t + cost)).

  Lemma bind_budget {X Y} n k F G J (a : MD X) (b : X -> MD Y) :
    0 <= k -> budget n F G a -> (forall x, budget k G J (b x)) ->
    budget (n+k) F J (bindD a b).
  Proof.
    intros Hk A B kb c t Hc Ht.
    eapply MokLogicSA.dspecT_bind.
    - replace (c + (n+k)) with (c+k+n) by lia. apply A; lia.
    - intros x. replace (t+(n+k)) with ((t+n)+k) by lia. apply B; lia.
  Qed.

  Lemma private_budget {X} (F : DS -> Prop) (m : MD X) c :
    MokPrimSA.vstable F -> VMP m -> 0 <= c -> budget c F F m.
  Proof.
    intros SF VM Hc kb rem t Hr Ht.
    eapply MokLogicSA.dspecT_conseq with (P := DB Xdrv kb rem (fun d => F d /\ 0 <= d_alloc_n d <= t)).
    - apply VM. intros d d' [HF HN] E. split; [exact (SF d d' HF E)|].
      destruct E as (_ & _ & _ & _ & -> & _). exact HN.
    - intros d s mo R A k (HD & HF & Hb). split; [exact HD|split; [exact HF|lia]].
    - intros x d s mo R A k (HD & (HF & HN) & Hb). split; [exact HD|split; [split; [exact HF|lia]|exact Hb]].
  Qed.

  Lemma clear_one i (F G : DS -> Prop) :
    MokPrimSA.flaws REQOK LOGOK Xdrv F ->
    (forall d, F d -> h_kind (nthN i (d_h d) h_empty) = 0 -> G d) ->
    budget 64 F G (dsl_hclear KILL i).
  Proof.
    intros FL NEXT kb c t Hc Ht. apply MokPrimSA.dspecT_pt. intros d0.
    destruct (Z_le_dec 0 (d_alloc_n d0)), (Z_le_dec (d_alloc_n d0) t);
      try (apply MokPrimSA.dspecT_false; intros d s mo R A k [-> (_ & (_ & Hn) & _)]; lia).
    eapply MokLogicSA.dspecT_conseq.
    - eapply MokPrimSA.hclear_DB with (Xdrv := Xdrv) (kb := kb) (c := c) (k := 0) (d0 := d0) (d00 := d0) (F := F);
        first [exact replay|exact FL|exact Hc|apply Z.leb_le; reflexivity].
    - intros d s mo R A k [-> (HD & (HF & Hn) & Hb)].
      split; [reflexivity|]. split; [exact HD|]. split; [split; [exact HF|apply MokPrimSA.WTA_start; unfold MokPrimSA.HR; lia]|].
      destruct (h_kind (nthN i (d_h d0) h_empty) =? 0); unfold ArmSpecSA.GZCLOSE_TICKS_S; lia.
    - intros x d s mo R A k (HD & ((HF & (HN & _)) & HC) & Hb).
      split; [exact HD|]. split; [split; [apply NEXT; assumption|unfold ArmSpecSA.GZCLOSE_TICKS_S in HN; lia]|exact Hb].
  Qed.
  Lemma sub_budget {X} cost (F F' G' G : DS -> Prop) (m : MD X) :
    (forall d, F d -> F' d) -> (forall d, G' d -> G d) ->
    budget cost F' G' m -> budget cost F G m.
  Proof.
    intros HF HG B kb c t Hc Ht. eapply MokLogicSA.dspecT_conseq; [exact (B kb c t Hc Ht)| |].
    - intros d s mo R A k (HD & (Hf & Hn) & Hb). split; [exact HD|split; [split; [apply HF; exact Hf|exact Hn]|exact Hb]].
    - intros x d s mo R A k (HD & (Hg & Hn) & Hb). split; [exact HD|split; [split; [apply HG; exact Hg|exact Hn]|exact Hb]].
  Qed.

  Lemma scan {X} (f : N -> MD X) (F : N -> DS -> Prop) :
    (forall i, MokPrimSA.vstable (F i)) ->
    (forall i, budget 64 (F i) (F (N.succ i)) (f i)) ->
    forall n i acc, budget (64 * Z.of_nat n) (F i) (F (i + N.of_nat n)%N)
      (mrep_aux n i f acc).
  Proof.
    intros SF B n. induction n as [|n IH]; intros i acc; cbn [mrep_aux].
    - replace (i + N.of_nat 0)%N with i by lia. apply private_budget;
        [apply SF|apply MokPrimSA.VMP_ret'|lia].
    - replace (i + N.of_nat (S n))%N with (N.succ i + N.of_nat n)%N by lia.
      replace (64 * Z.of_nat (S n)) with (64 + 64 * Z.of_nat n) by lia.
      eapply bind_budget; [lia|apply B|intros; apply IH].
  Qed.

  Variable target : DslTargetD PStateA aptr DslZlibS.zt DslZlibS.zobj.
  Hypothesis limits : dtD_limits target = DslZlib.Lz.
  Hypothesis kills : dtD_kill target = KILL.
  #[local] Abbreviation caps := (MokCapsSA.CAPS Xdrv).

  Local Lemma stable_caps : MokPrimSA.vstable caps.
  Proof. exact (MokPrimSA.fl_vm _ _ _ _ (frames Xdrv)). Qed.

  Local Lemma kind_pass k : budget 1024 caps caps (clear_kindD target k).
  Proof.
    unfold clear_kindD, mrep. rewrite limits, kills.
    change 1024 with (64 * Z.of_nat 16 + 0).
    eapply bind_budget; [lia| |].
    - apply (scan _ (fun _ => caps)); [intros; exact stable_caps|].
      intros i. change 64 with (0+64). eapply bind_budget; [lia| |].
      + apply private_budget; [exact stable_caps| |lia].
        unfold handle_at. apply MokPrimSA.VMP_pure. intros d. repeat split; reflexivity.
      + intros e. destruct (h_kind e =? k).
        * apply clear_one; [apply frames|intros; assumption].
        * apply private_budget; [exact stable_caps|apply MokPrimSA.VMP_ret'|lia].
    - intros _. apply private_budget; [exact stable_caps|apply MokPrimSA.VMP_ret'|lia].
  Qed.

  Local Lemma kind_passes n : budget (1024 * Z.of_nat n) caps caps (clear_kinds_descD target n).
  Proof.
    induction n as [|n IH]; cbn [clear_kinds_descD].
    - apply private_budget; [exact stable_caps|apply MokPrimSA.VMP_ret'|lia].
    - replace (1024 * Z.of_nat (S n)) with (1024 + 1024 * Z.of_nat n) by lia.
      eapply bind_budget; [lia|apply kind_pass|intros; exact IH].
  Qed.

  Theorem teardown : budget 66560 caps (fun d => caps d /\ d_blocks d = []) (teardownD target).
  Proof.
    unfold teardownD, mrep. rewrite limits, kills.
    change 66560 with (1024 * Z.of_nat 64 + (64 * Z.of_nat 16 + 0)).
    eapply bind_budget; [lia|apply kind_passes|intros _].
    eapply bind_budget with (G := fun d => caps d /\ d_blocks d = []); [lia| |].
    - eapply sub_budget with (F' := TeardownState.slots_ok Xdrv 0) (G' := TeardownState.slots_ok Xdrv 16).
      + intros d HC. split; [exact HC|intros j Hj; lia].
      + intros d [HC HG]. split; [exact HC|exact (TeardownState.GC_blocks Xdrv d HC HG)].
      + apply (scan _ (TeardownState.slots_ok Xdrv)).
        * intros i. apply (TeardownState.FC_vm REQOK LOGOK frames).
        * intros i. apply clear_one; [apply (TeardownState.flaws_FC REQOK LOGOK frames)|].
          intros d [HC HG] Hk. split; [exact HC|exact (TeardownState.GC_succ Xdrv i d HC HG Hk)].
    - intros _. apply private_budget.
      + intros d d' [HC HB] E. split; [exact (stable_caps d d' HC E)|]. destruct E as (_ & _ & -> & _). exact HB.
      + apply MokPrimSA.VMP_ret'.
      + lia.
  Qed.
End Walk.
