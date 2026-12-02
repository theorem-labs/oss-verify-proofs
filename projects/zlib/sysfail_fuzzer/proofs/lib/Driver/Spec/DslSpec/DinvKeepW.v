(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation KILLP := (@z_killS PState bptr zkillD_defP zkillD_infP zkillD_gzP).

 
Definition W (k : Z) (d0 d : DS) : Prop := MJ k d0 d /\ arm_room d0 /\ 0 <= k.

Lemma W_start : forall (d0 : DS), dinv d0 -> OKG d0 -> arm_room d0 -> W 0 d0 d0.
Proof. intros d0 D O R. split; [exact (MJ_refl d0 D O)| split; [exact R| lia]]. Qed.

Lemma W_mono : forall k k' (d0 d : DS), W k d0 d -> k <= k' -> W k' d0 d.
Proof. intros k k' d0 d (M & R & Hk) Hk'. split; [eapply MJ_mono; eauto| split; [exact R| lia]]. Qed.

 
Lemma stepW : forall {A B} (m : MDP A) (g : A -> MDP B) j k (d0 d1 : DS) (V : A -> Prop) (Q : B -> DS -> Prop),
  W k d0 d1 -> 0 <= j -> JAt j m V ->
  (forall a d2, V a -> W (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q (M1 & R & Hk) Hj Hm Hg.
  eapply (stepJ m g j k d0 d1 V Q M1 Hk Hj Hm). intros a d2 Va M2. apply Hg; [exact Va|]. split; [exact M2| split; [exact R| lia]].
Qed.

 
Lemma stepW_at : forall {A B} (m : MDP A) (g : A -> MDP B) j k (d0 d1 : DS) (V : A -> Prop) (Q : B -> DS -> Prop),
  W k d0 d1 -> 0 <= j -> dT (fun d => d = d1) m (fun a d => V a /\ MJ j d1 d) ->
  (forall a d2, V a -> W (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q (M1 & R & Hk) Hj Hm Hg.
  eapply (stepJ_at m g j k d0 d1 V Q M1 Hk Hj Hm). intros a d2 Va M2. apply Hg; [exact Va|]. split; [exact M2| split; [exact R| lia]].
Qed.

 
Lemma noteW : forall {B} line (g : unit -> MDP B) k (d0 d1 : DS) (Q : B -> DS -> Prop),
  W k d0 d1 -> k + 1 <= ARM_TICKS_MAX ->
  (forall d2, W (k + 1) d0 d2 -> dT (fun d => d = d2) (g tt) Q) ->
  dT (fun d => d = d1) (bindD (dsl_note ps_so set_so_ps Lz line) g) Q.
Proof.
  intros B line g k d0 d1 Q W1 Hk Hg. pose proof W1 as ((D1 & O1 & F1) & (_ & _ & Hob) & Hk0).
  eapply (stepW_at _ g 1 k d0 d1 (fun _ => True) Q W1 ltac:(lia)).
  - eapply dT_conseq; [apply note_J; [exact D1| exact O1|]| intros d E; exact E| intros a d M; split; [exact I| exact M]].
    destruct F1. unfold ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX in *. lia.
  - intros [] d2 _ W2. exact (Hg d2 W2).
Qed.

 
Lemma zliftW : forall {A B} n req garb (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) k (d0 d1 : DS) (Q : B -> DS -> Prop),
  W k d0 d1 -> 0 <= n -> k + n <= ARM_TICKS_MAX -> logD n req garb m ->
  (forall a d2, W (k + n) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD (ZHooksD.zliftD (T:=zt) (H:=zobj) raw_malloc raw_free req garb m) g) Q.
Proof.
  intros A B n req garb m g k d0 d1 Q W1 Hn Hk LOG Hg. pose proof W1 as ((D1 & O1 & F1) & (_ & Han & _) & Hk0).
  eapply (stepW_at _ g n k d0 d1 (fun _ => True) Q W1 Hn).
  - eapply dT_conseq; [apply zliftD_J; [exact Hn| exact LOG| exact D1| exact O1|]| intros d E; exact E| intros a d M; split; [exact I| exact M]].
    destruct F1. unfold ARM_TICKS_MAX in *. lia.
  - intros a d2 _ W2. exact (Hg a d2 W2).
Qed.

Lemma zliftZCW : forall {A B} n req garb (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) k (d0 d1 : DS) (Q : B -> DS -> Prop),
  W k d0 d1 -> 0 <= n -> k + n <= ARM_TICKS_MAX -> logD n req garb m ->
  (forall a d2, W (k + n) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD (@ZHooksS.zliftZC PState bptr raw_malloc raw_free A req garb m) g) Q.
Proof.
  intros A B n req garb m g k d0 d1 Q W1 Hn Hk LOG Hg. pose proof W1 as ((D1 & O1 & F1) & (_ & Han & _) & Hk0).
  eapply (stepW_at _ g n k d0 d1 (fun _ => True) Q W1 Hn).
  - eapply dT_conseq; [apply zliftZC_J; [exact Hn| exact LOG| exact D1| exact O1|]| intros d E; exact E| intros a d M; split; [exact I| exact M]].
    destruct F1. unfold ARM_TICKS_MAX in *. lia.
  - intros a d2 _ W2. exact (Hg a d2 W2).
Qed.

 
Lemma hputW : forall {B} kind p n (g : N -> MDP B) k (d0 d1 : DS) (Q : B -> DS -> Prop),
  KGZ_J -> W k d0 d1 -> k + GZCLOSE_TICKS_S <= ARM_TICKS_MAX ->
  1 <= kind <= 64 -> 0 <= n < 2^64 -> hbytes_ok {| h_kind := kind; h_p := p; h_n := n |} ->
  (forall g', p = Some (ZO_gz g') -> GzCloseRunS.gzclose_ok g') ->
  (forall slot d2, W (k + GZCLOSE_TICKS_S) d0 d2 -> dT (fun d => d = d2) (g slot) Q) ->
  dT (fun d => d = d1) (bindD (dsl_hput (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz KILLP kind p n) g) Q.
Proof.
  intros B kind p n g k d0 d1 Q KG W1 Hk Hkind Hn Hb Hg Hc. pose proof W1 as ((D1 & O1 & F1) & (_ & Han & _) & Hk0).
  eapply (stepW_at _ g GZCLOSE_TICKS_S k d0 d1 (fun _ => True) Q W1 ltac:(unfold GZCLOSE_TICKS_S; lia)).
  - eapply dT_conseq; [apply hput_J; [exact KG| exact D1| exact O1| | exact Hkind| exact Hn| exact Hb| exact Hg]
                      | intros d E; exact E| intros a d M; split; [exact I| exact M]].
    destruct F1. unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX in *. lia.
  - intros a d2 _ W2. exact (Hc a d2 W2).
Qed.

 
Lemma retW : forall {A} (a : A) k (d0 d1 : DS), W k d0 d1 -> dT (fun d => d = d1) (retD a : MDP A) (fun _ d => dinv d).
Proof. intros A a k d0 d1 ((D & _ & _) & _). apply dT_ret. intros d ->. exact D. Qed.
