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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv ModelInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
 
 
Definition MJ (k : Z) (d0 d : DS) : Prop := dinv d /\ OKG d /\ mf k d0 d.

Lemma OKG_eqh : forall (d d' : DS), OKG d -> d_h d' = d_h d -> OKG d'.
Proof. intros d d' H E i g Hp. rewrite E in Hp. exact (H i g Hp). Qed.

Lemma dinv_pc : forall (d : DS), dinv d -> d_pc d <= d_fe d.
Proof. intros d Hd. destruct (vw_cur _ (di_wf _ Hd)) as (_ & C & _). exact C. Qed.

Lemma MJ_refl : forall (d : DS), dinv d -> OKG d -> MJ 0 d d.
Proof. intros d D O. split; [exact D| split; [exact O| apply mf_refl; [lia| exact (dinv_pc d D)]]]. Qed.

Lemma MJ_trans : forall k1 k2 (d0 d1 d2 : DS), MJ k1 d0 d1 -> MJ k2 d1 d2 -> 0 <= k1 -> 0 <= k2 -> MJ (k1 + k2) d0 d2.
Proof. intros k1 k2 d0 d1 d2 (_ & _ & F1) (D2 & O2 & F2) H1 H2. split; [exact D2| split; [exact O2| eapply mf_trans; eauto]]. Qed.

Lemma MJ_mono : forall k k' (d0 d : DS), MJ k d0 d -> k <= k' -> MJ k' d0 d.
Proof. intros k k' d0 d (D & O & F) Hk. split; [exact D| split; [exact O| eapply mf_mono; eauto]]. Qed.

 
Lemma dT_prop : forall {A} (Pr : Prop) (P : DS -> Prop) (m : MDP A) (Q : A -> DS -> Prop),
  (Pr -> dT P m Q) -> dT (fun d => Pr /\ P d) m Q.
Proof. intros A Pr P m Q H d s [HPr HP]. exact (H HPr d s HP). Qed.

 
Lemma dT_get_bind : forall {B} (g : DS -> MDP B) (d0 : DS) (Q : B -> DS -> Prop),
  dT (fun d => d = d0) (g d0) Q -> dT (fun d => d = d0) (bindD getD g) Q.
Proof.
  intros B g d0 Q H. eapply dT_bind with (R := fun a d => a = d0 /\ d = d0); [apply dT_get; intros d ->; split; reflexivity|].
  intros a. apply dT_prop. intros ->. exact H.
Qed.
Lemma dT_modify_bind : forall {B} (f : DS -> DS) (g : unit -> MDP B) (d0 : DS) (Q : B -> DS -> Prop),
  dT (fun d => d = f d0) (g tt) Q -> dT (fun d => d = d0) (bindD (modifyD f) g) Q.
Proof.
  intros B f g d0 Q H. eapply dT_bind with (R := fun _ d => d = f d0); [apply dT_modify; intros d ->; reflexivity|].
  intros []. exact H.
Qed.

 
Definition JAt {A} (j : Z) (m : MDP A) (V : A -> Prop) : Prop :=
  forall (d0 : DS), dinv d0 -> OKG d0 -> dT (fun d => d = d0) m (fun a d => V a /\ MJ j d0 d).

 
Lemma stepJ : forall {A B} (m : MDP A) (g : A -> MDP B) j k (d0 d1 : DS) (V : A -> Prop) (Q : B -> DS -> Prop),
  MJ k d0 d1 -> 0 <= k -> 0 <= j -> JAt j m V ->
  (forall a d2, V a -> MJ (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q M1 Hk Hj Hm Hg. pose proof M1 as (D1 & O1 & F1).
  eapply dT_bind; [exact (Hm d1 D1 O1)|]. intros a. apply dT_at. intros d [Va M2].
  exact (Hg a d Va (MJ_trans k j d0 d1 d M1 M2 Hk Hj)).
Qed.

 
Lemma stepJ_at : forall {A B} (m : MDP A) (g : A -> MDP B) j k (d0 d1 : DS) (V : A -> Prop) (Q : B -> DS -> Prop),
  MJ k d0 d1 -> 0 <= k -> 0 <= j -> dT (fun d => d = d1) m (fun a d => V a /\ MJ j d1 d) ->
  (forall a d2, V a -> MJ (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q M1 Hk Hj Hm Hg.
  eapply dT_bind; [exact Hm|]. intros a. apply dT_at. intros d [Va M2].
  exact (Hg a d Va (MJ_trans k j d0 d1 d M1 M2 Hk Hj)).
Qed.

Lemma JAt_conseq : forall {A} j j' (m : MDP A) (V V' : A -> Prop), JAt j m V -> j <= j' -> (forall a, V a -> V' a) -> JAt j' m V'.
Proof.
  intros A j j' m V V' H Hj HV d0 D0 O0. eapply dT_conseq; [exact (H d0 D0 O0)| intros d Hd; exact Hd|].
  intros a d [Va M]. split; [exact (HV a Va)| eapply MJ_mono; eauto].
Qed.

Lemma JAt_bind : forall {A B} (m : MDP A) (g : A -> MDP B) j1 j2 (V : A -> Prop) (W : B -> Prop),
  0 <= j1 -> 0 <= j2 -> JAt j1 m V -> (forall a, V a -> JAt j2 (g a) W) -> JAt (j1 + j2) (bindD m g) W.
Proof.
  intros A B m g j1 j2 V W H1 H2 Hm Hg d0 D0 O0. eapply dT_bind; [exact (Hm d0 D0 O0)|].
  intros a. apply dT_at. intros d [Va M1]. pose proof M1 as (D1 & O1 & F1).
  eapply dT_conseq; [exact (Hg a Va d D1 O1)| intros x Hx; exact Hx|].
  intros b d' [Wb M2]. split; [exact Wb| exact (MJ_trans j1 j2 d0 d d' M1 M2 H1 H2)].
Qed.

Lemma JAt_bind0 : forall {A B} (m : MDP A) (g : A -> MDP B) (V : A -> Prop) (W : B -> Prop),
  JAt 0 m V -> (forall a, V a -> JAt 0 (g a) W) -> JAt 0 (bindD m g) W.
Proof. intros A B m g V W Hm Hg. exact (JAt_bind m g 0 0 V W ltac:(lia) ltac:(lia) Hm Hg). Qed.

Lemma JAt_ret : forall {A} (a : A) (V : A -> Prop), V a -> JAt 0 (retD a) V.
Proof. intros A a V Va d0 D0 O0. apply dT_ret. intros d ->. split; [exact Va| exact (MJ_refl d0 D0 O0)]. Qed.

 
 
 
Lemma u8_J : JAt 0 (@dsl_u8 PState bptr zt zobj) (fun b => 0 <= b < 256).
Proof.
  intros d0 Hd Ho. unfold dsl_u8. apply dT_pure. intros d ->. cbv beta. pose proof (di_wf _ Hd) as W. pose proof (dinv_pc d0 Hd) as Hpc.
  destruct (Z.leb_spec (d_fe d0) (d_pc d0)) as [Hge|Hlt]; cbn [fst snd].
  - split; [lia| exact (MJ_refl d0 Hd Ho)].
  - split; [apply znth_range; exact (vw_prog _ W)|]. split; [| split; [eapply OKG_eqh; [exact Ho| destruct d0; reflexivity]|]].
    + destruct Hd as [W' L A H00 HBY HID]. destruct W'; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    + constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma u16_J : JAt 0 (@dsl_u16 PState bptr zt zobj) (fun _ => True).
Proof.
  unfold dsl_u16, DslPrimD.ret. eapply JAt_bind0; [exact u8_J|]. intros a _.
  eapply JAt_bind0; [exact u8_J|]. intros b _. apply JAt_ret. exact I.
Qed.

Lemma u32_J : JAt 0 (@dsl_u32 PState bptr zt zobj) (fun _ => True).
Proof.
  unfold dsl_u32, DslPrimD.ret. eapply JAt_bind0; [exact u16_J|]. intros a _.
  eapply JAt_bind0; [exact u16_J|]. intros b _. apply JAt_ret. exact I.
Qed.

Lemma choice_J : forall n, JAt 0 (@dsl_choice PState bptr zt zobj n) (fun c => n <> 0%N -> (c < n)%N).
Proof.
  intros n. unfold dsl_choice, DslPrimD.ret. eapply JAt_bind0; [exact u8_J|]. intros b _. apply JAt_ret.
  intros Hn. destruct (N.eqb_spec n 0) as [->|Hne]; [congruence|]. apply N.mod_upper_bound. exact Hne.
Qed.

Lemma flag_J : JAt 0 (@dsl_flag PState bptr zt zobj) (fun _ => True).
Proof.
  intros d0 Hd Ho. unfold dsl_flag, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind.
  eapply dT_bind with (R := fun _ d => MJ 0 d0 d /\ 1 <= d_nbits d <= 8).
  - destruct (Z.eqb_spec (d_nbits d0) 0) as [E0|NE].
    + eapply dT_bind with (R := fun b d => 0 <= b < 256 /\ MJ 0 d0 d); [exact (u8_J d0 Hd Ho)|].
      intros b. apply dT_modify. intros d2 [Hb (D2 & O2 & F2)].
      split; [| cbn; lia]. split; [| split; [eapply OKG_eqh; [exact O2| destruct d2; reflexivity]|]].
      * destruct D2 as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      * destruct d2; destruct F2; constructor; cbn in *; assumption.
    + apply dT_ret. intros d ->. pose proof (vw_nbits _ (di_wf _ Hd)). split; [exact (MJ_refl d0 Hd Ho)| lia].
  - intros []. apply dT_pure. intros d [(D1 & O1 & F1) Hnb]. cbn [fst snd]. split; [exact I|].
    pose proof (di_wf _ D1) as W1. pose proof (vw_bits _ W1) as HB.
    assert (HS : 0 <= Z.shiftr (d_bits d) 1 < 256) by (rewrite Z.shiftr_div_pow2 by lia; change (2^1) with 2; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
    split; [| split; [eapply OKG_eqh; [exact O1| destruct d; reflexivity]|]].
    + destruct D1 as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    + destruct d; destruct F1; constructor; cbn in *; assumption.
Qed.

Lemma bounded_J : forall cap, JAt 0 (@dsl_bounded PState bptr zt zobj Lz cap) (fun n => (n <= cap)%N).
Proof.
  intros cap. unfold dsl_bounded, DslPrimD.ret. eapply JAt_bind0; [exact u16_J|]. intros a _. apply JAt_ret. cbv beta zeta.
  match goal with |- (Z.to_N a mod (?c + 1) <= cap)%N => pose proof (N.mod_upper_bound (Z.to_N a) (c + 1) ltac:(lia)); destruct (N.ltb_spec (DSL_BUF_MAX Lz) cap); lia end.
Qed.

Lemma take_J : forall cap, JAt 0 (@dsl_take PState bptr zt zobj Lz cap)
  (fun bs => Forall (fun b => 0 <= b < 256) bs /\ (length bs <= N.to_nat cap)%nat).
Proof.
  intros cap d0 Hd Ho. unfold dsl_take.
  eapply dT_bind; [exact (bounded_J cap d0 Hd Ho)|]. intros want.
  apply dT_pure. intros d1 [Hw (D1 & O1 & F1)]. cbv beta zeta.
  pose proof (di_wf _ D1) as W1. destruct (vw_cur _ W1) as (C1 & C2 & C3).
  set (w := if d_fe d1 - d_pc d1 <? Z.of_N want then d_fe d1 - d_pc d1 else Z.of_N want).
  set (w' := if w <? 0 then 0 else w).
  assert (Hw' : 0 <= w' <= d_fe d1 - d_pc d1 /\ w' <= Z.of_N want) by (subst w' w; destruct (Z.ltb_spec (d_fe d1 - d_pc d1) (Z.of_N want)); [destruct (Z.ltb_spec (d_fe d1 - d_pc d1) 0)| destruct (Z.ltb_spec (Z.of_N want) 0)]; lia).
  clearbody w'. cbn [fst snd]. split.
  - split; [unfold zslice; apply bytes_ok_firstn, bytes_ok_skipn; exact (vw_prog _ W1)|]. unfold zslice. rewrite length_firstn. lia.
  - split; [| split; [eapply OKG_eqh; [exact O1| destruct d1; reflexivity]|]].
    + destruct D1 as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    + replace 0 with (0 + 0) by lia. eapply mf_trans; [exact F1| | lia| lia]. destruct d1; constructor; cbn in *; auto; try lia; exists []; reflexivity.
Qed.

 
 
 
Lemma fill_J : forall n, JAt 0 (@dsl_fill PState bptr zt zobj n)
  (fun bs => Forall (fun b => 0 <= b < 256) bs /\ length bs = N.to_nat n).
Proof.
  intros n d0 Hd Ho. unfold dsl_fill. apply dT_pure. intros d ->. cbv beta.
  pose proof (fill_bytes_rng (N.to_nat n) (d_rng d0) [] (vw_rng _ (di_wf _ Hd))) as HR.
  pose proof (fill_bytes_ok (N.to_nat n) (d_rng d0) (@nil DslBytes.byte) (Forall_nil _)) as HB.
  pose proof (fill_bytes_len (N.to_nat n) (d_rng d0) (@nil DslBytes.byte)) as HBL.
  pose proof (dinv_pc d0 Hd) as Hpc.
  destruct (fill_bytes (N.to_nat n) (d_rng d0) []) as [bs x]. cbn [fst snd length] in *.
  split; [split; [exact HB| rewrite Nat.add_0_r in HBL; exact HBL]|].
  split; [| split; [eapply OKG_eqh; [exact Ho| destruct d0; reflexivity]| destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity]].
  destruct Hd as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
Qed.

Lemma tget_J : forall (d0 : DS), dinv d0 -> OKG d0 ->
  dT (fun d => d = d0) (@tget PState bptr zt zobj) (fun t d => t = d_t d0 /\ MJ 0 d0 d).
Proof. intros d0 Hd Ho. unfold tget. apply dT_pure. intros d ->. cbn [fst snd]. split; [reflexivity| exact (MJ_refl d0 Hd Ho)]. Qed.

Lemma tput_J : forall t, JAt 0 (@tput PState bptr zt zobj t) (fun _ => True).
Proof.
  intros t d0 Hd Ho. unfold tput, DslPrimD.modify. apply dT_modify. intros d ->. split; [exact I|].
  pose proof (dinv_pc d0 Hd) as Hpc.
  split; [| split; [eapply OKG_eqh; [exact Ho| destruct d0; reflexivity]| destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity]].
  destruct Hd as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
Qed.

Lemma handle_at_J : forall (d0 : DS) slot, dinv d0 -> OKG d0 ->
  dT (fun d => d = d0) (@handle_at PState bptr zt zobj slot) (fun e d => e = nthN slot (d_h d0) h_empty /\ MJ 0 d0 d).
Proof. intros d0 slot Hd Ho. unfold handle_at. apply dT_pure. intros d ->. cbn [fst snd]. split; [reflexivity| exact (MJ_refl d0 Hd Ho)]. Qed.

Lemma hget_J : forall kind, JAt 0 (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz kind)
  (fun g => forall slot e, g = Some (slot, e) -> 0 <= h_n e < 2^64 /\ forall o, h_p e = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)).
Proof.
  intros kind d0 Hd Ho. unfold dsl_hget.
  eapply dT_bind; [exact (choice_J _ d0 Hd Ho)|]. intros start.
  apply dT_pure. intros d1 [_ M1]. pose proof M1 as (D1 & O1 & F1). cbv beta.
  assert (HE : forall slot, 0 <= h_n (nthN slot (d_h d1) h_empty) < 2^64
                            /\ forall o, h_p (nthN slot (d_h d1) h_empty) = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)).
  { intros slot. rewrite nthN_nth. destruct (nth_in_or_default (N.to_nat slot) (d_h d1) h_empty) as [Hin| ->]; [| cbn; split; [lia| intros o E; discriminate E]].
    split; [exact (proj2 (proj1 (Forall_forall _ _) (vw_h _ (di_wf _ D1)) _ Hin))|].
    intros o E. pose proof (proj1 (Forall_forall _ _) (di_bytes _ D1) _ Hin) as HB. unfold hbytes_ok in HB. rewrite E in HB.
    destruct o as [bs|bs|z ds|z st|g|fd]; cbn; [apply HB; left; reflexivity| apply HB; right; reflexivity| constructor| constructor| constructor| constructor]. }
  destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start kind (d_h d1)) as [slot|]; cbn [fst snd].
  - split; [| exact M1]. intros slot' e E. inversion E; subst. apply HE.
  - split; [| exact M1]. intros slot' e E. discriminate.
Qed.

 
 
 
Lemma note_upd_J : forall line (d0 : DS), dinv d0 -> OKG d0 -> d_out_bytes d0 + 239 < 2^63 ->
  MJ 1 d0 (vnote_upd Lz true line d0).
Proof.
  intros line d0 Hd Ho Hob. pose proof (zlength_note_clip Lz line) as Hn. pose proof Lz_line_239 as H239.
  assert (Hn0 : 0 <= zlength (note_clip Lz line)) by (unfold zlength; lia).
  pose proof (fnv_fold_range (note_clip Lz line) (d_digest d0) (vw_digest _ (di_wf _ Hd))) as HF.
  pose proof (dinv_pc d0 Hd) as Hpc.
  split; [| split].
  - unfold vnote_upd. destruct Hd as [W L A H00 HBY HID]. destruct W.
    destruct (d_terse d0); [| destruct (Z.ltb_spec (Z.of_N (DSL_OUT_MAX Lz)) (d_out_written d0 + zlength (note_clip Lz line)))].
    all: (constructor; [constructor| | | | |]); cbn in *; try assumption; try lia. all: cbv [DSL_OUT_MAX Lz] in *; lia.
  - eapply OKG_eqh; [exact Ho|]. unfold vnote_upd. destruct (d_terse d0); [| destruct (_ <? _)]; destruct d0; reflexivity.
  - unfold vnote_upd. destruct d0; cbn -[note_clip Z.ltb Z.add Z.of_N fnv_fold] in *.
    destruct d_terse; [| destruct (Z.ltb_spec (Z.of_N 262144) (d_out_written + zlength (note_clip Lz line)))];
      constructor; cbn -[note_clip Z.add Z.of_N fnv_fold]; try reflexivity; try lia; try (exists []; reflexivity). eexists [_]; reflexivity.
Qed.

Lemma note_J : forall line (d0 : DS), dinv d0 -> OKG d0 -> d_out_bytes d0 + 239 < 2^63 ->
  dT (fun d => d = d0) (dsl_note ps_so set_so_ps Lz line) (fun _ d => MJ 1 d0 d).
Proof.
  intros line d0 Hd Ho Hob. pose proof (note_upd_J line d0 Hd Ho Hob) as M. unfold vnote_upd in M. cbv zeta in M.
  unfold dsl_note, dsl_vnote_v, emitD, DslPrimD.ret, DslPrimD.modify. cbv zeta.
  apply dT_get_bind. apply dT_modify_bind.
  destruct (d_terse d0) eqn:Et.
  - apply dT_ret. intros d ->. exact M.
  - destruct (Z.of_N (DSL_OUT_MAX Lz) <? d_out_written d0 + zlength (note_clip Lz line)) eqn:Ec.
    + apply dT_ret. intros d ->. exact M.
    + apply dT_modify_bind. apply dT_liftP. intros [] d ->. exact M.
Qed.

Lemma report_J : forall what rc p (d0 : DS), dinv d0 -> OKG d0 -> d_out_bytes d0 + 239 < 2^63 ->
  dT (fun d => d = d0) (dsl_report ps_so set_so_ps Lz what rc p) (fun _ d => MJ 1 d0 d).
Proof. intros what rc p d0 Hd Ho Hob. unfold dsl_report. exact (note_J _ d0 Hd Ho Hob). Qed.

 
 
 
Lemma zalloc_J : forall n, JAt 0 (dsl_zalloc (T:=zt) (H:=zobj) raw_malloc Lz n) (fun _ => True).
Proof.
  intros n d0 Hd Ho. unfold dsl_zalloc, DslPrimD.ret, DslPrimD.modify. cbv zeta. apply dT_get_bind.
  destruct (DSL_BUF_MAX Lz <? n)%N eqn:E1; [apply dT_ret; intros d ->; split; [exact I| exact (MJ_refl d0 Hd Ho)]|].
  destruct (DSL_LIVE_MAX Lz <? Z.to_N (d_live d0) + (DSL_ARENA_HDR Lz + n))%N eqn:E2;
    [apply dT_ret; intros d ->; split; [exact I| exact (MJ_refl d0 Hd Ho)]|].
  eapply dT_bind with (R := fun _ d => d = d0); [apply dT_liftP; intros a d ->; reflexivity|].
  intros [p|]; [| apply dT_unr]. apply dT_modify_bind. apply dT_ret. intros d ->. split; [exact I|].
  assert (Hok : zalloc_ok Lz n d0 = true) by (unfold zalloc_ok; rewrite E1, E2; reflexivity).
  pose proof (dinv_zalloc_push d0 n p Hd Hok) as Hd'. pose proof (dinv_pc d0 Hd) as Hpc. unfold zalloc_push in Hd'.
  split; [exact Hd'| split; [eapply OKG_eqh; [exact Ho| destruct d0; reflexivity]|]].
  destruct d0; constructor; cbn in *; try reflexivity; try lia; [exists []; reflexivity| eexists [_]; reflexivity].
Qed.

Lemma dup_J : forall p extra, JAt 0 (dsl_dup (T:=zt) (H:=zobj) raw_malloc Lz p extra)
  (fun q => forall bs, q = Some bs -> bs = map byte_of p ++ repeatN extra 0).
Proof.
  intros p extra. unfold dsl_dup, DslPrimD.ret. cbv zeta.
  destruct (_ || _ || _)%bool; [apply JAt_ret; intros bs E; discriminate E|].
  eapply JAt_bind0; [exact (zalloc_J _)|]. intros ok _. apply JAt_ret. intros bs E. destruct ok; [injection E as <-; reflexivity| discriminate E].
Qed.

Lemma cstr_J : forall cap, JAt 0 (dsl_cstr (T:=zt) (H:=zobj) raw_malloc Lz cap) (fun _ => True).
Proof.
  intros cap. unfold dsl_cstr. eapply JAt_bind0; [exact (take_J cap)|]. intros p _.
  eapply JAt_conseq; [exact (dup_J p 1)| lia| intros; exact I].
Qed.

Lemma buf_J : forall cap, JAt 0 (dsl_buf (T:=zt) (H:=zobj) raw_malloc Lz cap) (fun _ => True).
Proof.
  intros cap. unfold dsl_buf, DslPrimD.ret. eapply JAt_bind0; [exact (bounded_J cap)|]. intros n _.
  eapply JAt_bind0; [exact (zalloc_J _)|]. intros ok _. destruct ok; [| apply JAt_ret; exact I].
  eapply JAt_bind0; [exact (fill_J n)|]. intros bs _. apply JAt_ret. exact I.
Qed.

 
 
 
Section Replay.
  Variable dmalloc : Z -> Monad.M PState (option bptr).
  Variable dfree : bptr -> Monad.M PState unit.

   
  Lemma replay_J : forall (l : list zev) (d0 : DS),
    dT (fun d => d = d0) (replayD (T:=zt) (H:=zobj) dmalloc dfree l)
       (fun _ d => exists ps, length ps = nZA l /\ d = sd_blocks d0 (rapply l ps (d_blocks d0))).
  Proof.
    induction l as [|[b req|t|b] l IH]; intros d0; cbn [replayD nZA]; unfold DslPrimD.ret, DslPrimD.modify.
    - apply dT_ret. intros d ->. exists []. split; [reflexivity| destruct d0; reflexivity].
    - eapply dT_bind with (R := fun _ d => d = d0); [apply dT_liftP; intros a d ->; reflexivity|].
      intros [p|]; [| apply dT_unr]. apply dT_modify_bind.
      eapply dT_conseq; [apply IH| intros d E; exact E|]. intros [] d (ps & Hl & ->). exists (p :: ps).
      split; [cbn; rewrite Hl; reflexivity|]. cbn [rapply]. destruct d0; reflexivity.
    - eapply dT_conseq; [apply IH| intros d E; exact E|]. intros [] d (ps & Hl & ->). exists ps. split; [exact Hl|]. cbn [rapply]. reflexivity.
    - apply dT_get_bind. cbn [rapply]. destruct (blk_lookup b (d_blocks d0)) as [[p q]|] eqn:E.
      + eapply dT_bind with (R := fun _ d => d = d0); [apply dT_liftP; intros a d ->; reflexivity|].
        intros []. apply dT_modify_bind.
        eapply dT_conseq; [apply IH| intros d E'; exact E'|]. intros [] d (ps & Hl & ->). exists ps. split; [exact Hl|]. destruct d0; reflexivity.
      + eapply dT_conseq; [apply IH| intros d E'; exact E'|]. intros [] d (ps & Hl & ->). exists ps. split; [exact Hl|]. reflexivity.
  Qed.
End Replay.

 
Fixpoint za_list (l : list zev) : list N :=
  match l with [] => [] | ZA b _ :: l' => b :: za_list l' | _ :: l' => za_list l' end.

 
Definition logIdsOK (t0 t1 : Z) (l : list zev) : Prop :=
  Forall (fun b => t0 <= Z.of_N b < t1) (za_list l) /\ List.NoDup (za_list l).

Lemma blk_remove_sub : forall b (bs : list (N * (bptr * Z))) x, In x (blk_remove b bs) -> In x bs.
Proof. intros b bs. induction bs as [|[b' pq] bs IH]; cbn; [tauto|]. destruct (b' =? b)%N; cbn; [tauto|]. intros x [E|H]; [left; exact E| right; exact (IH x H)]. Qed.

Lemma blk_remove_nodup : forall b (bs : list (N * (bptr * Z))), List.NoDup (map fst bs) -> List.NoDup (map fst (blk_remove b bs)).
Proof.
  intros b bs. induction bs as [|[b' pq] bs IH]; cbn; [tauto|]. intros ND. inversion ND as [|? ? Hn ND']; subst.
  destruct (b' =? b)%N; [exact ND'|]. cbn. constructor; [| exact (IH ND')].
  intros Hin. apply Hn. apply in_map_iff in Hin as (x & Ex & Hx). apply in_map_iff. exists x. split; [exact Ex| exact (blk_remove_sub b bs x Hx)].
Qed.

 
Lemma rapply_ids : forall (l : list zev) ps (bs : list (N * (bptr * Z))) t1,
  Forall (fun x => Z.of_N (fst x) < t1) bs -> List.NoDup (map fst bs) ->
  Forall (fun b => Z.of_N b < t1) (za_list l) -> List.NoDup (za_list l) ->
  (forall b, In b (za_list l) -> ~ In b (map fst bs)) ->
  Forall (fun x => Z.of_N (fst x) < t1) (rapply l ps bs) /\ List.NoDup (map fst (rapply l ps bs)).
Proof.
  induction l as [|[b req|t|b] l IH]; intros ps bs t1 F ND FZ NZ Dj; cbn [rapply za_list] in *.
  - split; assumption.
  - destruct ps as [|p ps]; [split; assumption|]. inversion FZ as [|? ? Hb FZ']; subst. inversion NZ as [|? ? Hn NZ']; subst.
    apply IH; [constructor; [exact Hb| exact F]| cbn; constructor; [apply Dj; left; reflexivity| exact ND]| exact FZ'| exact NZ'|].
    intros b' Hb' [E|Hin]; [cbn in E; subst b'; exact (Hn Hb')| exact (Dj b' (or_intror Hb') Hin)].
  - apply IH; assumption.
  - destruct (blk_lookup b bs); [| apply IH; assumption]. apply IH; [| apply blk_remove_nodup; exact ND| exact FZ| exact NZ|].
    + apply Forall_forall. intros x Hx. exact (proj1 (Forall_forall _ _) F x (blk_remove_sub b bs x Hx)).
    + intros b' Hb' Hin. apply (Dj b' Hb'). apply in_map_iff in Hin as (x & Ex & Hx). apply in_map_iff. exists x. split; [exact Ex| exact (blk_remove_sub b bs x Hx)].
Qed.

 
Lemma dinv_zapply_ids : forall (d0 : DS) (l : list zev) ps t1, dinv d0 ->
  logIdsOK (d_alloc_n d0) t1 l -> d_alloc_n d0 <= t1 < 2^31 ->
  dinv (sd_alloc_n (sd_blocks d0 (rapply l ps (d_blocks d0))) t1).
Proof.
  intros d0 l ps t1 Hd [FZ NZ] Ht. pose proof (di_ids _ Hd) as [Fi NDi].
  assert (R : Forall (fun x => Z.of_N (fst x) < t1) (rapply l ps (d_blocks d0)) /\ List.NoDup (map fst (rapply l ps (d_blocks d0)))).
  { apply rapply_ids; [| exact NDi| | exact NZ|].
    - eapply Forall_impl; [| exact Fi]. cbn. intros x Hx. lia.
    - eapply Forall_impl; [| exact FZ]. cbn. intros b Hb. lia.
    - intros b Hb Hin. apply in_map_iff in Hin as (x & Ex & Hx). subst b.
      pose proof (proj1 (Forall_forall _ _) Fi x Hx) as H1. pose proof (proj1 (Forall_forall _ _) FZ _ Hb) as H2. cbv beta in H1, H2. lia. }
  destruct R as [R1 R2].
  destruct Hd as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
  split; assumption.
Qed.

 
Lemma dinv_lift : forall (d0 : DS) (L : list zev) ps t1, dinv d0 -> d_alloc_n d0 <= t1 < 2^31 -> length ps = nZA (rev L) ->
  (logIdsOK (d_alloc_n d0) t1 (rev L) \/ balanced L) ->
  dinv (sd_alloc_n (sd_blocks d0 (rapply (rev L) ps (d_blocks d0))) t1).
Proof.
  intros d0 L ps t1 Hd Ht Hl [Hids|HB]; [apply dinv_zapply_ids; assumption|].
  rewrite (HB ps (d_blocks d0)) by (rewrite Hl, nZA_rev; apply Nat.le_refl).
  pose proof (di_ids _ Hd) as HID'.
  destruct Hd as [W L' A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
  eapply ids_ok_mono; [exact HID'| lia].
Qed.



Definition logD (n : Z) {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) : Prop :=
  forall t sc cf a g', 0 <= t -> t + n < 2^31 -> m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g') ->
    t <= zg_tick g' <= t + n /\ (logIdsOK t (zg_tick g') (rev (zg_log g')) \/ balanced (zg_log g')).

Lemma zliftD_J : forall {A} n req garb (m : zhooks zghost -> SM zghost A) (d0 : DS), 0 <= n -> logD n req garb m ->
  dinv d0 -> OKG d0 -> d_alloc_n d0 + n < 2^31 ->
  dT (fun d => d = d0) (ZHooksD.zliftD (T:=zt) (H:=zobj) raw_malloc raw_free req garb m) (fun _ d => MJ n d0 d).
Proof.
  intros A n req garb m d0 Hn LOG Hd Ho Hroom. unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind.
  pose proof (vw_alloc_n _ (di_wf _ Hd)) as Ha. pose proof (dinv_pc d0 Hd) as Hpc.
  destruct (m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])) as [[a g]|bs k|code|k] eqn:Em; try apply dT_unr.
  destruct (LOG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) a g ltac:(lia) Hroom Em) as [Ht Hids].
  eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & Hl & ->). apply dT_modify_bind. apply dT_ret. intros d ->.
  split; [apply dinv_lift; [exact Hd| lia| exact Hl| exact Hids]|].
  split; [eapply OKG_eqh; [exact Ho| destruct d0; reflexivity]|].
  destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma zliftZC_J : forall {A} n req garb (m : zhooks zghost -> SM zghost A) (d0 : DS), 0 <= n -> logD n req garb m ->
  dinv d0 -> OKG d0 -> d_alloc_n d0 + n < 2^31 ->
  dT (fun d => d = d0) (@ZHooksS.zliftZC PState bptr raw_malloc raw_free A req garb m) (fun _ d => MJ n d0 d).
Proof.
  intros A n req garb m d0 Hn LOG Hd Ho Hroom. unfold ZHooksS.zliftZC, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind.
  pose proof (vw_alloc_n _ (di_wf _ Hd)) as Ha. pose proof (dinv_pc d0 Hd) as Hpc.
  destruct (m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])) as [[a g]|bs k|code|k] eqn:Em; try apply dT_unr.
  destruct (LOG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) a g ltac:(lia) Hroom Em) as [Ht Hids].
  eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & Hl & ->). apply dT_modify_bind.
  assert (M : forall t, MJ n d0 (sd_t (sd_alloc_n (sd_blocks d0 (rapply (rev (zg_log g)) ps (d_blocks d0))) (zg_tick g)) t)).
  { intros t. pose proof (dinv_lift d0 (zg_log g) ps (zg_tick g) Hd ltac:(lia) Hl Hids) as D'.
    split; [destruct D' as [W L A' H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn in *; assumption|].
    split; [eapply OKG_eqh; [exact Ho| destruct d0; reflexivity]|].
    destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. }
  destruct (ZHooksS.has_deny (zg_log g)).
  - apply dT_modify_bind. apply dT_ret. intros d ->. exact (M _).
  - eapply dT_bind with (R := fun _ d => d = sd_alloc_n (sd_blocks d0 (rapply (rev (zg_log g)) ps (d_blocks d0))) (zg_tick g));
      [apply dT_ret; intros d E; exact E|].
    intros []. apply dT_ret. intros d ->. pose proof (M (d_t d0)) as M'. destruct d0; exact M'.
Qed.

 
 
 
#[local] Abbreviation KILLP := (@z_killS PState bptr zkillD_defP zkillD_infP zkillD_gzP).

 
Lemma kill_def_J : forall z ds (d0 : DS), dinv d0 -> OKG d0 -> dT (fun d => d = d0) (zkillD_defP z ds) (fun _ d => MJ 0 d0 d).
Proof.
  intros z ds d0 Hd Ho. unfold zkillD_defP, zkillD_def, DslPrimD.ret.
  eapply dT_bind with (R := fun _ d => MJ 0 d0 d); [| intros a; apply dT_ret; intros d M; exact M].
  unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind.
  destruct (ZKillFacts.deflateEnd_run z ds d0) as [r Er]. cbv beta in Er |- *. rewrite Er. cbn [zg_log zg_tick].
  eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & _ & ->). apply dT_modify_bind. apply dT_ret. intros d ->.
  pose proof (dinv_pc d0 Hd) as Hpc.
  split; [apply (ZKillFacts.dinv_zapply _ ps d0); [apply ZKillFacts.frees_onlyZ_rev; rewrite app_nil_r; apply ZKillFacts.frees_only_Z, ZKillFacts.dend_log_frees| exact Hd]|].
  split; [eapply OKG_eqh; [exact Ho| destruct d0; reflexivity]|].
  destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma kill_inf_J : forall z st (d0 : DS), dinv d0 -> OKG d0 -> dT (fun d => d = d0) (zkillD_infP z st) (fun _ d => MJ 0 d0 d).
Proof.
  intros z st d0 Hd Ho. unfold zkillD_infP, zkillD_inf, DslPrimD.ret.
  eapply dT_bind with (R := fun _ d => MJ 0 d0 d); [| intros a; apply dT_ret; intros d M; exact M].
  unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind.
  destruct (ZKillFacts.inflateEnd_run z st d0) as [r Er]. cbv beta in Er |- *. rewrite Er. cbn [zg_log zg_tick].
  eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & _ & ->). apply dT_modify_bind. apply dT_ret. intros d ->.
  pose proof (dinv_pc d0 Hd) as Hpc.
  split; [apply (ZKillFacts.dinv_zapply _ ps d0); [apply ZKillFacts.frees_onlyZ_rev; rewrite app_nil_r; apply ZKillFacts.frees_only_Z, ZKillFacts.iend_log_frees| exact Hd]|].
  split; [eapply OKG_eqh; [exact Ho| destruct d0; reflexivity]|].
  destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.



Definition KGZ_J : Prop :=
  forall (d1 : DS) g, dinv d1 -> OKG d1 -> GzCloseRunS.gzclose_ok g -> d_alloc_n d1 + GZCLOSE_TICKS_S < 2^31 ->
    dT (fun d => d = d1) (zkillD_gzP g) (fun _ d => MJ GZCLOSE_TICKS_S d1 d).

Lemma kill_J : forall kind p n (d1 : DS), KGZ_J -> dinv d1 -> OKG d1 -> d_alloc_n d1 + GZCLOSE_TICKS_S < 2^31 ->
  (forall g, p = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g) ->
  dT (fun d => d = d1) (KILLP kind p n) (fun _ d => MJ GZCLOSE_TICKS_S d1 d).
Proof.
  intros kind p n d1 KG Hd Ho Hr Hg. unfold z_killS, DslPrimD.ret.
  assert (G0 : 0 <= GZCLOSE_TICKS_S) by (unfold GZCLOSE_TICKS_S; lia).
  destruct p as [[bs|bs|z ds|z st|g|fd]|];
    try (apply dT_ret; intros d ->; exact (MJ_mono 0 _ d1 d1 (MJ_refl d1 Hd Ho) G0)).
  - eapply dT_conseq; [exact (kill_def_J z ds d1 Hd Ho)| intros d E; exact E|]. intros a d M. exact (MJ_mono 0 _ d1 d M G0).
  - eapply dT_conseq; [exact (kill_inf_J z st d1 Hd Ho)| intros d E; exact E|]. intros a d M. exact (MJ_mono 0 _ d1 d M G0).
  - exact (KG d1 g Hd Ho (Hg g eq_refl) Hr).
Qed.

 
 
 
Lemma OKG_set : forall (d : DS) i e, OKG d -> (forall g, h_p e = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g) ->
  OKG (sd_h d (set_nthN i (d_h d) e)).
Proof.
  intros d i e H He j g Hj. destruct d. cbn in Hj |- *.
  destruct (nthN_set_nthN_cases d_h i j e h_empty) as [E|E]; rewrite E in Hj; [exact (He g Hj)| exact (H j g Hj)].
Qed.

Lemma mf_set_h : forall (d0 d : DS) k hs, mf k d0 d -> 0 <= k -> mf k d0 (sd_h d hs).
Proof. intros d0 d k hs F Hk. destruct d; destruct F; constructor; cbn in *; assumption. Qed.

Lemma hclear_J : forall slot (d0 : DS), KGZ_J -> dinv d0 -> OKG d0 -> d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 ->
  dT (fun d => d = d0) (dsl_hclear (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) KILLP slot) (fun _ d => MJ GZCLOSE_TICKS_S d0 d).
Proof.
  intros slot d0 KG Hd Ho Hr. unfold dsl_hclear, handle_at, DslPrimD.ret, DslPrimD.modify.
  assert (G0 : 0 <= GZCLOSE_TICKS_S) by (unfold GZCLOSE_TICKS_S; lia).
  eapply dT_bind with (R := fun e d => e = nthN slot (d_h d0) h_empty /\ d = d0); [apply dT_pure; intros d ->; split; reflexivity|].
  intros e. apply dT_prop. intros ->.
  destruct (h_kind (nthN slot (d_h d0) h_empty) =? 0).
  - apply dT_ret. intros d ->. exact (MJ_mono 0 _ d0 d0 (MJ_refl d0 Hd Ho) G0).
  - apply dT_modify_bind.
    set (d1 := sd_h d0 (set_nthN slot (d_h d0) h_empty)).
    assert (D1 : dinv d1) by exact (dinv_clear_slot d0 slot Hd).
    assert (O1 : OKG d1) by (apply OKG_set; [exact Ho| cbn; intros g E; discriminate E]).
    assert (M1 : MJ 0 d0 d1) by (split; [exact D1| split; [exact O1| apply mf_set_h; [apply mf_refl; [lia| exact (dinv_pc d0 Hd)]| lia]]]).
    assert (R1 : d_alloc_n d1 + GZCLOSE_TICKS_S < 2^31) by (subst d1; destruct d0; cbn in *; lia).
    eapply dT_conseq; [apply (kill_J _ _ _ d1 KG D1 O1 R1)| intros d E; exact E|].
    + intros g Eg. exact (Ho slot g Eg).
    + intros a d M. exact (MJ_trans 0 _ d0 d1 d M1 M ltac:(lia) G0).
Qed.

Lemma hput_J : forall kind p n (d0 : DS), KGZ_J -> dinv d0 -> OKG d0 -> d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 ->
  1 <= kind <= 64 -> 0 <= n < 2^64 -> hbytes_ok {| h_kind := kind; h_p := p; h_n := n |} ->
  (forall g, p = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g) ->
  dT (fun d => d = d0) (dsl_hput (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz KILLP kind p n) (fun _ d => MJ GZCLOSE_TICKS_S d0 d).
Proof.
  intros kind p n d0 KG Hd Ho Hr Hk Hn Hb Hg. unfold dsl_hput, DslPrimD.ret, DslPrimD.modify.
  assert (G0 : 0 <= GZCLOSE_TICKS_S) by (unfold GZCLOSE_TICKS_S; lia).
  replace GZCLOSE_TICKS_S with (0 + GZCLOSE_TICKS_S) by lia.
  eapply dT_bind; [exact (choice_J _ d0 Hd Ho)|]. intros slot. apply dT_at. intros d1 [_ M1]. pose proof M1 as (D1 & O1 & F1).
  assert (R1 : d_alloc_n d1 + GZCLOSE_TICKS_S < 2^31) by (destruct F1; lia).
  eapply dT_bind; [exact (hclear_J slot d1 KG D1 O1 R1)|]. intros []. apply dT_at. intros d2 M2. pose proof M2 as (D2 & O2 & F2).
  apply dT_modify_bind. apply dT_ret. intros d ->.
  pose proof (MJ_trans 0 _ d0 d1 d2 M1 M2 ltac:(lia) G0) as M3. destruct M3 as (_ & _ & F3).
  split; [| split; [apply OKG_set; [exact O2| cbn; exact Hg]| apply mf_set_h; [exact F3| lia]]].
  apply dinv_set_h; [exact D2| rewrite length_set_nthN; exact (vw_h_len _ (di_wf _ D2))| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D2))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D2)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D2)| exact Hb].
Qed.

Lemma hdrop_J : forall kind (d0 : DS), KGZ_J -> dinv d0 -> OKG d0 -> d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 ->
  dT (fun d => d = d0) (dsl_hdrop (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz KILLP kind) (fun _ d => MJ GZCLOSE_TICKS_S d0 d).
Proof.
  intros kind d0 KG Hd Ho Hr. unfold dsl_hdrop, DslPrimD.ret.
  assert (G0 : 0 <= GZCLOSE_TICKS_S) by (unfold GZCLOSE_TICKS_S; lia).
  replace GZCLOSE_TICKS_S with (0 + GZCLOSE_TICKS_S) by lia.
  eapply dT_bind; [exact (choice_J _ d0 Hd Ho)|]. intros start. apply dT_at. intros d1 [_ M1]. pose proof M1 as (D1 & O1 & F1).
  assert (R1 : d_alloc_n d1 + GZCLOSE_TICKS_S < 2^31) by (destruct F1; lia).
  apply dT_get_bind. cbv beta. destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start kind (d_h d1)) as [slot|].
  - eapply dT_bind; [exact (hclear_J slot d1 KG D1 O1 R1)|]. intros []. apply dT_ret. intros d M2.
    exact (MJ_trans 0 _ d0 d1 d M1 M2 ltac:(lia) G0).
  - apply dT_ret. intros d ->. exact (MJ_trans 0 _ d0 d1 d1 M1 (MJ_mono 0 _ d1 d1 (MJ_refl d1 D1 O1) G0) ltac:(lia) G0).
Qed.
