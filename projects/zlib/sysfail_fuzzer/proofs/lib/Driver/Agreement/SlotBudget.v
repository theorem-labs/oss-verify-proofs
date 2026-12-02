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
Local Open Scope Z_scope.
  #[local] Abbreviation ds := (dstate aptr DslZlibS.zt DslZlibS.zobj).
  Definition remaining ceiling j (d : ds) := 0 <= d_alloc_n d /\ d_alloc_n d + j <= ceiling.
  Definition spent j (d : ds) := Z.min (d_alloc_n d) (64-j).
  Definition origin j (d : ds) := sd_alloc_n d (d_alloc_n d - spent j d).

  Lemma start ceiling j d : ceiling < 2^31 -> 0 <= j <= 64 -> remaining ceiling j d ->
    MokPrimSA.WTA (spent j d) (origin j d) d.
  Proof.
    intros C J [L H]. unfold origin, spent, MokPrimSA.WTA, MokPrimSA.HR. cbn [d_alloc_n sd_alloc_n].
    destruct (Z.min_spec (d_alloc_n d) (64-j)) as [[_ E]|[_ E]]; rewrite E; lia.
  Qed.
  Lemma finish ceiling j d d' : remaining ceiling j d ->
    MokPrimSA.WTA (spent j d+15) (origin j d) d' -> remaining ceiling (j-15) d'.
  Proof.
    intros [N B] (W & [L H] & _). unfold remaining, origin in *. cbn [d_alloc_n sd_alloc_n] in W,L. lia.
  Qed.

Section Slots.
  Context {rc : runConstT}.
  Variables (nm : nat) (resv : list (Z*Z)) (B6 L6 B8 NL0 NA0 N0 Y0 ks : Z) (h : Z -> Z).
  Variable own : list (aptr * Z) -> PStateA -> Model -> Prop.
  Variable req : list (aptr * Z) -> Z -> Prop.
  #[local] Abbreviation logok := (MokCapsSA.LOGOK req).
  Hypothesis replay : MokLogicSA.REPLAY_RULE nm resv B6 L6 B8 NL0 NA0 N0 Y0 ks h own logok.
  #[local] Abbreviation DB := (MokPrimSA.DB nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own).
  Lemma install ceiling kind p n X kb c j F (G : N -> ds -> Prop) : ceiling < 2^31 -> 0 <= c -> 15 <= j <= 64 ->
    MokPrimSA.flaws req logok X F ->
    (forall d i, F d -> h_kind (nthN i (d_h d) h_empty) = 0 -> (i < 16)%N ->
      G i (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := p; h_n := n |}))) ->
    MokLogicSA.dspecT nm (DB X kb (c+15) (fun d => F d /\ remaining ceiling j d))
      (dsl_hput DslZlib.Lz (MokPrimSA.KILLD_SA resv) kind p n)
      (fun i => DB X kb c (fun d => G i d /\ remaining ceiling (j-15) d)).
  Proof.
    intros Max C J Laws Put. apply MokPrimSA.dspecT_pt. intro d0.
    eapply MokLogicSA.dspecT_conseq with (P:=fun d s mo R A n0 =>
      remaining ceiling j d0 /\ DB X kb (c+15) (fun d => F d /\ MokPrimSA.WTA (spent j d0) (origin j d0) d) d s mo R A n0).
    - apply MokPrimSA.dspecT_pure_pre. intro R0.
      eapply MokLogicSA.dspecT_conseq.
      + eapply MokPrimSA.hput_lib_DB with (kb:=kb) (k:=spent j d0) (d00:=origin j d0) (F:=F) (G:=G);
        first [exact replay|exact C|exact Laws|exact Put|
               change (spent j d0 + 15 <= 64); unfold spent; pose proof (Z.le_min_r (d_alloc_n d0) (64-j)); lia].
      + intros; assumption.
      + intros i d s mo R A n0 (D & [G0 W] & B).
        exact (conj D (conj (conj G0 (finish _ _ _ _ R0 W)) B)).
    - intros d s mo R A n0 (-> & D & [F0 R0] & B). split; [exact R0|].
      exact (conj D (conj (conj F0 (start ceiling j d0 Max ltac:(lia) R0)) B)).
    - intros; assumption.
  Qed.

  Lemma arena_with_count X F (G : Z -> Prop) : MokPrimSA.alaws req X F ->
    MokPrimSA.alaws req X (fun d => F d /\ G (d_alloc_n d)).
  Proof.
    intros L. constructor.
    - apply MokPrimSA.vstable_and; [exact (MokPrimSA.al_vm _ _ _ L)|].
      intros d d' H (_ & _ & _ & _ & N & _). now rewrite N.
    - intros n p d X' [F0 H] A B C.
      destruct (MokPrimSA.al_arena _ _ _ L n p d X' F0 A B C) as [R S]. exact (conj R (conj S H)).
  Qed.
End Slots.
