(* [comment removed for export]



 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZInfKeep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWantL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWantI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZArmsD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

(* ===================================================================== *)
(** ** What a block-keeping inflate call keeps: the two block ids, the mode, wbits *)
(* ===================================================================== *)
Definition ikp (s : inflate_state) : N * option N * Z * Z := (is_self_blk s, is_window_blk s, is_mode s, is_wbits s).

(* zlib 1.4 (      ,           ): OI_D's third clause is InflateCarReq.CARq, about (reqwrap, reqbits), which [ikp]
   does not carry: the call also keeps CARq.  The calls that leave the pair alone keep it by OIdef.CARq_rqk (the
   [_rq] lemmas below give `rqk s' = rqk s`); inflateValidate14 changes reqwrap as it changes wrap and keeps CARq
   ([ivalidate14_carq]) *)
#[local] Abbreviation CARq := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq.
Lemma ikp_facts : forall z z' s s', ikp s' = ikp s -> (CARq s -> CARq s') -> OI_D (ZO_inf z s) ->
  inf_blks s' = inf_blks s /\ OI_D (ZO_inf z' s').
Proof.
  intros z z' s s' E K HOI. unfold ikp in E. injection E as E1 E2 E3 E4. cbn [OI_D] in HOI |- *.
  destruct HOI as (G & W & Q). unfold inf_blks, gmode, pmode in *. rewrite E1, E2, E3, E4.
  split; [reflexivity| split; [exact G| split; [exact W| exact (K Q)]]].
Qed.
Lemma iprime_rq : forall s bits value s' rc, inflatePrime_m s bits value = (s', rc) -> rqk s' = rqk s.
Proof.
  intros s bits value s' rc E. unfold inflatePrime_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; reflexivity|].
  destruct (bits =? 0); [injection E as <- _; reflexivity|].
  destruct (bits <? 0); [injection E as <- _; reflexivity|].
  destruct (_ || _); injection E as <- _; reflexivity.
Qed.
Lemma iundermine_rq : forall s c s' rc, inflateUndermine_m s c = (s', rc) -> rqk s' = rqk s.
Proof.
  intros s c s' rc E. unfold inflateUndermine_m in E. destruct (inflateStateCheck s); injection E as <- _; reflexivity.
Qed.

(** bit 4 of reqwrap set or cleared: the low two bits stay *)
Lemma land_lnot4_3 : forall r, Z.land (Z.land r (Z.lnot 4)) 3 = Z.land r 3.
Proof. intros r. rewrite <- Z.land_assoc. reflexivity. Qed.
Lemma land_lor4_3 : forall r, Z.land (Z.lor r 4) 3 = Z.land r 3.
Proof. intros r. rewrite Z.land_lor_distr_l. change (Z.land 4 3) with 0. apply Z.lor_0_r. Qed.
(** CARq of a state whose reqwrap is rewritten *)
Lemma carq_set_reqwrap : forall S v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvW.WBH (is_reqbits S) -> (is_reqbits S = 0 -> v <> 0) ->
  is_reqbits S <= 15 -> (Z.land v 3 = 0 -> v = 0) -> CARq (iset_reqwrap S v).
Proof. intros S v A B C D. exact (conj A (conj B (conj C D))). Qed.
Lemma ivalidate14_carq : forall s c s' rc, Api14.inflateValidate14_m s c = (s', rc) -> CARq s -> CARq s'.
Proof.
  intros s c s' rc E Q. unfold Api14.inflateValidate14_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; exact Q|].
  cbv zeta in E.
  assert (K : forall S1 (b : bool), rqk S1 = rqk s ->
            CARq (if (b && negb (is_reqwrap S1 =? 0))%bool then iset_reqwrap S1 (Z.lor (is_reqwrap S1) 4)
                  else iset_reqwrap S1 (Z.land (is_reqwrap S1) (Z.lnot 4)))).
  { intros S1 b ES. unfold rqk in ES. injection ES as R1 R2. destruct Q as (H1 & H2 & H3 & H4).
    rewrite <- R1 in H2, H4. rewrite <- R2 in H1, H2, H3.
    assert (LOW : is_reqwrap S1 <> 0 -> Z.land (is_reqwrap S1) 3 <> 0) by (intros NZ L; exact (NZ (H4 L))).
    destruct (Z.eqb_spec (is_reqwrap S1) 0) as [Z0|NZ];
      [cbn [negb]; rewrite Bool.andb_false_r; cbv iota| destruct b; cbn [negb andb]].
    - (* reqwrap = 0: it stays 0 *)
      apply carq_set_reqwrap; [exact H1| | exact H3| intros _; rewrite Z0; reflexivity].
      intros Hb. exfalso. exact (H2 Hb Z0).
    - (* bit 4 set *)
      apply carq_set_reqwrap; [exact H1| | exact H3|].
      + intros _ Hz. apply Z.lor_eq_0_iff in Hz. destruct Hz as [_ Hz]. discriminate Hz.
      + intros L. rewrite land_lor4_3 in L. exfalso. exact (LOW NZ L).
    - (* bit 4 cleared *)
      apply carq_set_reqwrap; [exact H1| | exact H3|].
      + intros _ Hz. apply (LOW NZ). rewrite <- (land_lnot4_3 (is_reqwrap S1)), Hz. reflexivity.
      + intros L. rewrite land_lnot4_3 in L. exfalso. exact (LOW NZ L). }
  destruct (negb (c =? 0) && negb (is_wrap s =? 0)); injection E as <- _;
    lazymatch goal with |- CARq (if (?b && _)%bool then iset_reqwrap ?S1 _ else _) => exact (K S1 b eq_refl) end.
Qed.

Lemma iprime_ikp : forall s bits value s' rc, inflatePrime_m s bits value = (s', rc) -> ikp s' = ikp s.
Proof.
  intros s bits value s' rc E. unfold inflatePrime_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; reflexivity|].
  destruct (bits =? 0); [injection E as <- _; reflexivity|].
  destruct (bits <? 0); [injection E as <- _; reflexivity|].
  destruct (_ || _); injection E as <- _; reflexivity.
Qed.
Lemma ivalidate_ikp : forall s c s' rc, inflateValidate_m s c = (s', rc) -> ikp s' = ikp s.
Proof.
  intros s c s' rc E. unfold inflateValidate_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; reflexivity|]. destruct (_ && _); injection E as <- _; reflexivity.
Qed.
(* zlib 1.4 (      ): arm 21 calls Api14.inflateValidate14_m, which also sets / clears bit 4 of reqwrap *)
Lemma ivalidate14_ikp : forall s c s' rc, Api14.inflateValidate14_m s c = (s', rc) -> ikp s' = ikp s.
Proof.
  intros s c s' rc E. unfold Api14.inflateValidate14_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; reflexivity|].
  cbv zeta in E. destruct (negb (c =? 0) && negb (is_wrap s =? 0)); destruct (_ && _) in E; injection E as <- _; reflexivity.
Qed.
Lemma iundermine_ikp : forall s c s' rc, inflateUndermine_m s c = (s', rc) -> ikp s' = ikp s.
Proof.
  intros s c s' rc E. unfold inflateUndermine_m in E. destruct (inflateStateCheck s); injection E as <- _; reflexivity.
Qed.

(* ===================================================================== *)
(** ** P *)
(* ===================================================================== *)
Section P.
  Theorem arm17_P : armPZ 17%N.
  Proof.
    intros d0 X D L HR. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_getdict.
    apply (armG_specP X 6 d0 _ D L P); [cbv; discriminate|].
    apply armG_want_inf; [lia| cbv; discriminate| exact HR|]. intros w Hw.
    asteps.
  Qed.

  Theorem arm19_P : armPZ 19%N.
  Proof.
    intros d0 X D L HR. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_prime.
    apply (armG_specP X 4 d0 _ D L P); [cbv; discriminate|].
    apply armG_want_inf_lock; [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    hsteps.
    cbn -[OI_D] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI).
    lazymatch goal with E : inflatePrime_m _ _ _ = (?st', ?rc) |- armGH _ _ _ _ (bindD (hstore _ _ (ZO_inf ?z _) _) _) _ =>
      destruct (ikp_facts _ z _ _ (iprime_ikp _ _ _ _ _ E) (CARq_rqk _ _ (iprime_rq _ _ _ _ _ E)) HOI) as [HB HO] end.
    eapply (armGH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HO| cbv; split; discriminate| exact Hn64|].
    asteps.
  Qed.

  Theorem arm21_P : armPZ 21%N.
  Proof.
    (* r2 (         ): op_inf_query_r2 = want_inf; inflateMark; note -- no store, the arm17 shape *)
    intros d0 X D L HR. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_query_r2.
    apply (armG_specP X 4 d0 _ D L P); [cbv; discriminate|].
    apply armG_want_inf; [lia| cbv; discriminate| exact HR|]. intros w Hw.
    asteps.
  Qed.
  (** the arena request, chain form *)
  Lemma armG_zalloc : forall {B} (g : bool -> DslMonad.MD PState bptr zt zobj B) X k (d0 : DS) n Q,
    (forall ok, armG X k d0 (g ok) Q) -> armG X k d0 (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) g) Q.
  Proof. intros B g X k d0 n Q Hg. apply armG_step; [intros; apply dsl_zalloc_mfZ; assumption| exact Hg]. Qed.

  Theorem arm14_P : armPZ 14%N.
  Proof.
    intros d0 X D L HR. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_new. unfold note_msg.
    apply (armG_specP X 4 d0 _ D L P); [cbv; discriminate|].
    (* the operands: base (with its range), mode, plain *)
    apply (armG_stepv _ _ X 0 d0 (fun c => (8%N <> 0%N -> (c < 8)%N))); [intros; apply (ArmKitP.dsl_choice_mfv _ _ _ _ AMZ); assumption|].
    intros bs Hbs. specialize (Hbs ltac:(discriminate)).
    asteps. apply armG_zalloc; intros ok. asteps.
    (* inflateInit2_ under the hooks: the unbalanced atom *)
    intros d1 M1.
    lazymatch goal with |- dspecP _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => inflateInit2_m _ hk ?zc ?wb)) _) _ =>
      eapply (zliftD_new _ _ X 0 1 d0 d1 req_fa G0 RIf (RIs wb));
        [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflateInit2_runN| |] end.
    - (* failure: balanced; the note and the message line under MP *)
      intros [os zr] d2 HRf M2. unfold RIf in HRf. cbn [fst] in HRf. subst os. cbv beta iota.
      lazymatch goal with |- dspecP (atG X ?d) ?m ?Q => enough (G : armG X (0 + 1) d0 m Q) by exact (G d M2) end.
      asteps.
    - (* [comment removed for export] *)
      intros [os zr] d2 es HRs M2. unfold RIs in HRs. cbn [fst snd] in HRs. destruct HRs as (st & Hos & Hrc & Hbl & HOI). subst os. cbv beta iota.
      rewrite Hrc, Z.eqb_refl.
      unfold znote at 1. eapply bind_stG.
      { eapply stG_weaken; [apply (note_X X (za_ids es) (0 + 1) d0 d2); [exact M2| lia| destruct M2 as (_ & _ & F2); destruct F2; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d3 M3; exact M3]. }
      intros [] d3 M3. cbv beta iota.
      lazymatch goal with |- context [?wb + WB_BIAS] => assert (Hn64 : 0 <= wb + WB_BIAS < 2^64) end.
      { unfold WB_BIAS. lazymatch goal with |- 0 <= (if ?pl then _ else iwb_of ?b ?m) + _ < _ =>
          pose proof (iwb_of_range b m ltac:(lia)) as Hw; destruct pl; lia end. }
      eapply bind_stGv.
      { eapply (hput_fileX X (za_ids es) (0 + 1 + 1) d0 d3 _ _ _ M3);
          [lia| reflexivity| exact HOI| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
      intros slot d4 (M4 & _ & _). eapply resG_stGv; [apply ret_G|]. split; [eapply MP_mono; [exact M4| lia]| cbv; split; discriminate].
  Qed.
End P.


(* ===================================================================== *)
(** ** L *)
(* ===================================================================== *)
Section L.
  Theorem arm17_L : armLZ 17%N.
  Proof.
    intros d0 X D L HR HX. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_getdict.
    apply (armQ_specL X 6 d0 _ D L P HX); [cbv; discriminate|].
    apply armQ_want_inf; [lia| cbv; discriminate| exact HR|]. intros w Hw.
    lsteps.
  Qed.

  Theorem arm19_L : armLZ 19%N.
  Proof.
    intros d0 X D L HR HX. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_prime.
    apply (armQ_specL X 4 d0 _ D L P HX); [cbv; discriminate|].
    apply armQ_want_inf_lock; [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    lhsteps.
    cbn -[OI_D] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI).
    lazymatch goal with E : inflatePrime_m _ _ _ = (?st', ?rc) |- armQH _ _ _ _ (bindD (hstore _ _ (ZO_inf ?z _) _) _) _ =>
      destruct (ikp_facts _ z _ _ (iprime_ikp _ _ _ _ _ E) (CARq_rqk _ _ (iprime_rq _ _ _ _ _ E)) HOI) as [HB HO] end.
    eapply (armQH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HO| cbv; split; discriminate| exact Hn64|].
    lsteps.
  Qed.

  Theorem arm21_L : armLZ 21%N.
  Proof.
    (* r2 (         ): op_inf_query_r2 = want_inf; inflateMark; note -- no store, the arm17 shape *)
    intros d0 X D L HR HX. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_query_r2.
    apply (armQ_specL X 4 d0 _ D L P HX); [cbv; discriminate|].
    apply armQ_want_inf; [lia| cbv; discriminate| exact HR|]. intros w Hw.
    lsteps.
  Qed.
  (** the arena request, chain form *)
  Lemma armQ_zalloc : forall {B} (g : bool -> DslMonad.MD PState bptr zt zobj B) (X : list (bptr * Z)) k (d0 : DS) n Q,
    (forall ok, armQ X k d0 (g ok) Q) -> armQ X k d0 (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) g) Q.
  Proof. intros B g X k d0 n Q Hg. apply armQ_step; [intros; apply dsl_zalloc_mfLZ; assumption| exact Hg]. Qed.

  Theorem arm14_L : armLZ 14%N.
  Proof.
    intros d0 X D L HR HX. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_new. unfold note_msg.
    apply (armQ_specL X 4 d0 _ D L P HX); [cbv; discriminate|].
    (* the operands: base (with its range), mode, plain *)
    apply (armQ_stepv _ _ X 0 d0 (fun c => (8%N <> 0%N -> (c < 8)%N))); [intros; apply (ArmKitL.dsl_choice_mfv _ _ _ _ AMZ); assumption|].
    intros bs Hbs. specialize (Hbs ltac:(discriminate)).
    lsteps. apply armQ_zalloc; intros ok. lsteps.
    (* inflateInit2_ under the hooks: the unbalanced atom *)
    intros d1 M1.
    lazymatch goal with |- dspecL _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => inflateInit2_m _ hk ?zc ?wb)) _) _ =>
      eapply (zliftD_newL _ _ X 0 1 d0 d1 req_fa G0 RIf (RIs wb));
        [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflateInit2_runN| |] end.
    - (* failure: balanced; the note and the message line under MP *)
      intros [os zr] d2 HRf M2. unfold RIf in HRf. cbn [fst] in HRf. subst os. cbv beta iota.
      lazymatch goal with |- dspecL (atQ X ?d) ?m ?Q => enough (G : armQ X (0 + 1) d0 m Q) by exact (G d M2) end.
      lsteps.
    - (* [comment removed for export] *)
      intros [os zr] d2 es HRs M2. unfold RIs in HRs. cbn [fst snd] in HRs. destruct HRs as (st & Hos & Hrc & Hbl & HOI). subst os. cbv beta iota.
      rewrite Hrc, Z.eqb_refl.
      unfold znote at 1. eapply bind_stQ.
      { eapply stQ_weaken; [apply (note_XL X (za_ids es) (0 + 1) d0 d2); [exact M2| lia| destruct M2 as (_ & _ & F2); destruct F2; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d3 M3; exact M3]. }
      intros [] d3 M3. cbv beta iota.
      lazymatch goal with |- context [?wb + WB_BIAS] => assert (Hn64 : 0 <= wb + WB_BIAS < 2^64) end.
      { unfold WB_BIAS. lazymatch goal with |- 0 <= (if ?pl then _ else iwb_of ?b ?m) + _ < _ =>
          pose proof (iwb_of_range b m ltac:(lia)) as Hw; destruct pl; lia end. }
      eapply bind_stQv.
      { eapply (hput_fileXL X (za_ids es) (0 + 1 + 1) d0 d3 _ _ _ M3);
          [lia| reflexivity| exact HOI| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
      intros slot d4 (M4 & _ & _). eapply resQ_stQv; [apply ret_Q|]. split; [eapply MPL_mono; [exact M4| lia]| cbv; split; discriminate].
  Qed.
End L.

