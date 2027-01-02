(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState GzCloseRunNoWf ZHooksS StrError GzErrorS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio PState KEv ModelInv
  LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure SpineFactsP LiveD SpineFactsL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef LibInvD ZArmsD ZArmsGenS48 LibInvZtEs ArmKitP ArmKitL
  ZLiftSFacts ZLiftSFactsP ZKillGzFactsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzOpenArmS GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgDinv37S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBufferLawsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunBig GzRunBigPf GzRunFacts GzWriteRun GzSetparamsM
  GzSetparamsRun GzSetparamsRunW GzSetparamsRunWPf GzSetparamsRunH GzSetparamsRunHPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzOpenM GzDopenM GzOpenRunNoWf GzDopenRun GzDopenRunO GzRunNoWf GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvX DinvKeepGz DinvKeep35 ZKillGzFactsQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ArmPendP ArmPendL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsModelSD ZArmsFactsS28_34.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsWalkS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Unset Lia Cache.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation libinvS := ZArmsModelSD.libinvSD.
#[local] Abbreviation ZKD := ZArmsModelS.ZKD.
#[local] Abbreviation ZKI := ZArmsModelS.ZKI.
#[local] Abbreviation ZKG := ZArmsModelS.ZKG.
#[local] Abbreviation OIG g := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_gz g)).
#[local] Abbreviation MPX := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.MPX.
#[local] Abbreviation MPXL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendL.MPXL.
#[local] Abbreviation KH_hget := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget.
#[local] Abbreviation KH_choice := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_choice.
#[local] Abbreviation KH_bounded := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_bounded.
#[local] Abbreviation KH_flag := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_flag.
#[local] Abbreviation KB_hget := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepS.KB_hget.
#[local] Abbreviation KB_choice := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepS.KB_choice.
#[local] Abbreviation KB_flag := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepS.KB_flag.
#[local] Abbreviation KB_bounded := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZ.KB_bounded.

Local Ltac skip_to_dinv := repeat (match goal with |- dinv _ -> _ => fail 1 | |- _ -> _ => intros _ end).
Local Ltac wf_at d H := first [exact (H ltac:(lia)) | exact (proj1 (H ltac:(lia)))].

 
 
 

 
Lemma bz_blks_OI : forall g sz, OIG g -> (sz <> 2^31 -> 0 <= sz <= 65536) ->
  GzStateS.gz_blks (snd (GzBufferS.gzbuffer_m g sz)) = GzStateS.gz_blks g /\ OIG (snd (GzBufferS.gzbuffer_m g sz)).
Proof.
  intros g sz H SZ. unfold GzBufferS.gzbuffer_m. cbv zeta.
  destruct (GzBufferS.gzbuffer_rc (GzStateS.gz_mode g) (GzStateS.gz_size g) sz =? 0) eqn:RC; cbn [snd];
    [| split; [reflexivity| exact H]].
  apply Z.eqb_eq in RC. unfold GzBufferS.gzbuffer_rc in RC.
  destruct (negb ((GzStateS.gz_mode g =? GzStateS.GZ_WRITE) || (GzStateS.gz_mode g =? GzStateS.GZ_READ))); [discriminate|].
  destruct (Z.leb_spec (2^31) sz) as [Lt|Lt]; [discriminate|].
  destruct (Z.eqb_spec (GzStateS.gz_size g) 0) as [S0|S0]; cbn [negb] in RC; [| discriminate].
  assert (WR : 8 <= GzBufferS.gzbuffer_want sz <= 65536).
  { assert (sz <= 65536) by (apply SZ; lia). unfold GzBufferS.gzbuffer_want. destruct (Z.ltb_spec 8 sz); lia. }
  set (v := GzBufferS.gzbuffer_want sz) in *.
  assert (EB : GzStateS.gz_blks (GzStateS.gz_set_want v g) = GzStateS.gz_blks g) by (destruct g; reflexivity).
  split; [exact EB|].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz in H as (ND & MD & ER).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz.
  split; [rewrite EB; exact ND|]. split; [| destruct g; exact ER].
  destruct MD as [(MR & RH & RQ)|(MW & WW)].
  -  
    left. split; [destruct g; exact MR|].
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBufferLawsS.gz_rhinv_set_want g v RH WR)|].
    destruct g; exact RQ.
  -  
    right. split; [destruct g; exact MW|].
    first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBufferLawsS.gz_wokw_set_want g v WW S0 WR)
          | split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBufferLawsS.gz_wokw_set_want g v (proj1 WW) S0 WR)
                   | destruct g; exact (proj2 WW)] ].
Qed.

 
Lemma bz_refile_same : forall (d : DS) slot g g1 n, dinv d -> libinvS d -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
  GzStateS.gz_blks g1 = GzStateS.gz_blks g -> OIG g1 ->
  libinvS (sd_h d (set_nthN slot (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := n |})).
Proof.
  intros d slot g g1 n D L Hp Eb HOI.
  pose proof (vw_alloc_n _ (di_wf _ D)) as Ha.
  assert (HP : Permutation (GzStateS.gz_blks g1) (GzRunS.gz_kept (GzStateS.gz_blks g) [])).
  { rewrite Eb. exact (Permutation_refl _). }
  pose proof (refile_gzS d slot g g1 [] [] n D L Hp I eq_refl ltac:(cbn; lia) (List.Forall_nil _) HP HOI
                ltac:(rewrite Eb; exact (wk_slot_big d slot g L Hp))) as R.
  apply (wk_libinvS_same _ _ R); destruct d; reflexivity.
Qed.

 
 
 
Definition M38 (g : GzStateS.gzst) (level strategy : Z) : GH -> SMG (Z * GzStateS.gzst) :=
  fun hk => GzSetparamsM.gzsetparams_m hk (@GzErrorS.gz_error_h _ hk) StrError.strerror_m g level strategy.

Definition HR38 (r : Z * GzStateS.gzst) (kept : list N) : Prop :=
  List.NoDup kept -> Permutation (GzStateS.gz_blks (snd r)) kept /\ OIG (snd r).

 
Lemma run38_read : forall g level strategy (R : Z * GzStateS.gzst -> list N -> Prop),
  GzStateS.gz_mode g <> GzStateS.GZ_WRITE -> R (ZIface.Z_STREAM_ERROR, g) (GzStateS.gz_blks g) ->
  GzRunFacts.gz_runL 9 0 ZHooksD.G0 (M38 g level strategy) (GzStateS.gz_blks g) R.
Proof.
  intros g level strategy R Hm HR gh SW.
  assert (E : forall hk, M38 g level strategy hk = ZIface.sret (ZIface.Z_STREAM_ERROR, g)).
  { intros hk. unfold M38, GzSetparamsM.gzsetparams_m.
    destruct (Z.eqb_spec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [E|_]; [contradiction| reflexivity]. }
  destruct (GzRunFacts.gz_runL_ret 9 0 ZHooksD.G0 (ZIface.Z_STREAM_ERROR, g) (GzStateS.gz_blks g) R
              ltac:(lia) ltac:(lia) HR gh SW) as (a & gh' & es & H1 & H2).
  exists a, gh', es. rewrite E. split; [exact H1| exact H2].
Qed.

 
Lemma runS_weaken38 : forall {A} n j garb (m : GH -> SMG A) own (R R' : A -> list N -> Prop),
  GzRunS.gz_runS n j garb m own R -> (forall a k, R a k -> R' a k) -> GzRunS.gz_runS n j garb m own R'.
Proof.
  intros A n j garb m own R R' H W gh L0 SW.
  destruct (H gh L0 SW) as (a & gh' & E & S1 & S2 & EV & TK & NT & RQ & PK & SW' & HR).
  exists a, gh'. split; [exact E|]. split; [exact S1|]. split; [exact S2|]. split; [exact EV|]. split; [exact TK|].
  split; [exact NT|]. split; [exact RQ|]. split; [exact PK|]. split; [exact SW'|]. exact (W _ _ HR).
Qed.

 
Lemma run38_write : forall g level strategy, GzStateS.gz_mode g = GzStateS.GZ_WRITE -> OIG g ->
  GzRunS.gz_runS 9 9 ZHooksD.G0 (M38 g level strategy) (GzStateS.gz_blks g) HR38.
Proof.
  intros g level strategy Hm HOI.
  pose proof (fun _ : GzStateS.gz_mode g = GzStateS.GZ_WRITE => wk_wokw_of_OI g HOI Hm) as WK.
  pose proof (GzSetparamsRunWPf.gzsetparams_run_w g level strategy WK) as W0.
  apply GzRunFacts.gz_runS_of_runL in W0.
  pose proof (GzSetparamsRunHPf.gzsetparams_run_h g level strategy WK) as H0.
  pose proof (wk_runS_conjL _ _ _ _ _ _ _ _ _ W0 H0) as W2.
  apply (runS_weaken38 _ _ _ _ _ _ _ W2).
  intros r kept [[[[Hp Hs] Hmd] Hw] Hh] ND. split; [exact Hp|].
  apply (wk_OI_wokw_g g (snd r) kept HOI Hm); [apply Hw; rewrite Hmd; exact Hm| exact Hh| exact Hp| exact ND].
Qed.

Lemma run38_runS : forall g level strategy, OIG g ->
  exists j, GzRunS.gz_runS 9 j ZHooksD.G0 (M38 g level strategy) (GzStateS.gz_blks g) HR38.
Proof.
  intros g level strategy HOI.
  destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [Hm|Hm].
  - exists 9. exact (run38_write g level strategy Hm HOI).
  - exists 0. apply GzRunFacts.gz_runS_of_runL. apply run38_read; [exact Hm|].
    intros ND. split; [exact (Permutation_refl _)| exact HOI].
Qed.

 
Lemma gzsetparams_big : forall g level strategy, (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) ->
  GzRunBig.gz_big_run g (M38 g level strategy).
Proof.
  intros g level strategy WK.
  apply (GzRunBigPf.big_run_of_bigL g _ (GzRunBigPf.kb g) (fun _ => True)); [unfold GzRunBigPf.kb; lia|].
  unfold M38, GzSetparamsM.gzsetparams_m. destruct (_ || _) eqn:EG; [apply GzRunBigPf.bigL_ret; exact I|].
  assert (MW : GzStateS.gz_mode g = GzStateS.GZ_WRITE)
    by (destruct (GzStateS.gz_mode g =? GzStateS.GZ_WRITE) eqn:E; [apply Z.eqb_eq; exact E| cbn in EG; discriminate]).
  destruct (GzRunBigPf.wokw_facts g (WK MW)) as [W2 PB]. rewrite <- (Nat.add_0_l (GzRunBigPf.kb g)).
  apply (GzRunBigPf.bigL_bind 0 (GzRunBigPf.kb g) _ _ (fun g1 => GzRunBigPf.gsame g g1));
    [apply GzRunBigPf.gzerr_ok_none; exact PB|].
  intros g1 S1. destruct S1 as (Sp & Ss & Sw) eqn:ES1.
  assert (KB : GzRunBigPf.kb g1 = GzRunBigPf.kb g) by (unfold GzRunBigPf.kb; rewrite Ss; reflexivity).
  assert (W2' : 2 <= GzStateS.gz_want g1) by (rewrite Sw; exact W2).
  assert (PB' : GzRunBigPf.pbound g1) by (exact (GzRunBigPf.pbound_same _ _ S1 PB)).
  destruct ((level =? GzStateS.gz_level g1) && (strategy =? GzStateS.gz_strategy g1)); [apply GzRunBigPf.bigL_ret; exact I|].
  rewrite <- (Nat.add_0_r (GzRunBigPf.kb g)).
  apply (GzRunBigPf.bigL_bind (GzRunBigPf.kb g) 0 _ _
           (fun rz => GzStateS.gz_path (snd rz) = GzStateS.gz_path g1 /\ GzStateS.gz_want (snd rz) = GzStateS.gz_want g1)).
  - destruct (GzStateS.gz_skip g1 =? 0).
    + eapply GzRunBigPf.bigL_weaken with (k := 0%nat)
        (P := fun rz : Z * GzStateS.gzst => GzStateS.gz_path (snd rz) = GzStateS.gz_path g1
                                            /\ GzStateS.gz_want (snd rz) = GzStateS.gz_want g1);
        [lia| | apply GzRunBigPf.bigL_ret; split; reflexivity].
      intros a P. exact P.
    + rewrite <- KB. eapply GzRunBigPf.bigL_weaken with (k := GzRunBigPf.kb g1); [lia| | apply GzRunBigPf.big_zero; assumption].
      intros r (P1 & P2 & _). split; [exact P1| exact P2].
  - intros [r1 g2] [Hp2 Hw2]. cbn [fst snd] in Hp2, Hw2.
    assert (W22 : 2 <= GzStateS.gz_want g2) by (rewrite Hw2; exact W2').
    assert (PB2 : GzRunBigPf.pbound g2) by (unfold GzRunBigPf.pbound; rewrite Hp2; exact PB').
    destruct (r1 =? -1); [apply GzRunBigPf.bigL_ret; exact I|].
    apply (GzRunBigPf.bigL_bind0 _ _ (fun _ => True)).
    + destruct (GzStateS.gz_size g2 =? 0) eqn:EZ; [apply GzRunBigPf.bigL_ret; exact I|].
      destruct (GzStateS.gz_avail_in g2 =? 0); [apply GzRunBigPf.bigL_ret; exact I|].
      apply (GzRunBigPf.bigL_bind0 _ _ (fun r => GzRunBigPf.gsame g2 (snd r))).
      * apply GzRunBigPf.big_comp_m0; [exact W22| exact PB2| apply Z.eqb_neq; exact EZ].
      * intros [r2 g3] _. apply GzRunBigPf.bigL_ret. exact I.
    + intros [r2 g3] _. destruct (r2 =? -1); apply GzRunBigPf.bigL_ret; exact I.
Qed.

 
 
 
 
 
 
 
Definition spost {G A} (m : ZIface.SM G A) (P : A -> Prop) : Prop :=
  forall s a s', m s = Prog.MRet (a, s') -> P a.
Lemma spost_ret : forall {G A} (a : A) (P : A -> Prop), P a -> @spost G A (ZIface.sret a) P.
Proof. intros G A a P H s a' s' E. unfold ZIface.sret in E. injection E as <- _. exact H. Qed.
Lemma spost_bind : forall {G A B} (m : ZIface.SM G A) (f : A -> ZIface.SM G B) (P : B -> Prop),
  (forall a, spost (f a) P) -> spost (ZIface.sbind m f) P.
Proof.
  intros G A B m f P H s b s' E. unfold ZIface.sbind in E.
  destruct (GzRunBigPf.mbind_ret_inv _ _ _ E) as ([a s1] & E1 & E2). cbn [fst snd] in E2. exact (H a s1 b s' E2).
Qed.
Lemma spost_bind2 : forall {G A B} (m : ZIface.SM G A) (f : A -> ZIface.SM G B) (P1 : A -> Prop) (P : B -> Prop),
  spost m P1 -> (forall a, P1 a -> spost (f a) P) -> spost (ZIface.sbind m f) P.
Proof.
  intros G A B m f P1 P Hm H s b s' E. unfold ZIface.sbind in E.
  destruct (GzRunBigPf.mbind_ret_inv _ _ _ E) as ([a s1] & E1 & E2). cbn [fst snd] in E2.
  exact (H a (Hm s a s1 E1) s1 b s' E2).
Qed.

 
Definition shapeP (path : list Z) (r : option GzStateS.gzst) : Prop :=
  forall g, r = Some g -> exists self pblk gm fd st, g = GzStateS.gz_opened self pblk path gm fd st.

Lemma open_tail_shape : forall {G} (hk : ZHooksS.gzhooks G) self pblk path gm fd,
  spost (GzOpenM.gz_open_tail hk self pblk path gm fd) (shapeP path).
Proof.
  intros G hk self pblk path gm fd. unfold GzOpenM.gz_open_tail.
  destruct (_ =? _); [| destruct (_ =? _)];
    repeat (apply spost_bind; intros ?); apply spost_ret; intros g E; injection E as <-; do 5 eexists; reflexivity.
Qed.

Lemma open_m_shape : forall {G} (hk : ZHooksS.gzhooks G) path fd mode,
  spost (GzOpenM.gz_open_m hk path fd mode) (shapeP path).
Proof.
  intros G hk path fd mode. unfold GzOpenM.gz_open_m. apply spost_bind. intros [[self x]|]; [| apply spost_ret; intros g E; discriminate E].
  destruct (GzStateS.gz_mode_of mode) as [gm|]; [| apply spost_bind; intros _; apply spost_ret; intros g E; discriminate E].
  apply spost_bind. intros [[pblk y]|]; [| apply spost_bind; intros _; apply spost_ret; intros g E; discriminate E].
  destruct (fd =? -1).
  - apply spost_bind. intros fd'. destruct (fd' =? -1); [| apply open_tail_shape].
    repeat (apply spost_bind; intros _); apply spost_ret; intros g E; discriminate E.
  - apply spost_bind. intros _. apply open_tail_shape.
Qed.

Lemma dopen_m_shape : forall {G} (hk : ZHooksS.gzhooks G) fd mode,
  spost (GzDopenM.gzdopen_m hk fd mode) (shapeP (GzDopenM.gzdopen_path fd)).
Proof.
  intros G hk fd mode. unfold GzDopenM.gzdopen_m. destruct (fd <? 0); [apply spost_ret; intros g E; discriminate E|].
  apply spost_bind. intros [[pb x]|]; [| apply spost_ret; intros g E; discriminate E].
  apply (spost_bind2 _ _ (shapeP (GzDopenM.gzdopen_path fd))); [apply open_m_shape|].
  intros r Hr. apply spost_bind. intros _. apply spost_ret. exact Hr.
Qed.

 
Lemma oi_opened : forall self pblk path gm fd st,
  GzOpenRunNoWf.gz_open_ok (GzStateS.gz_opened self pblk path gm fd st) ->
  List.NoDup (GzStateS.gz_blks (GzStateS.gz_opened self pblk path gm fd st)) ->
  OIG (GzStateS.gz_opened self pblk path gm fd st).
Proof.
  intros self pblk path gm fd st (MD & _ & ER) ND. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz.
  split; [exact ND|]. split; [| exact ER].
  destruct MD as [(MR & RH)|(MW & WW)]; [left| right].
  -  
    split; [exact MR|]. split; [exact RH|].
    repeat first [ intros z s0 E; cbn in E; discriminate E
                 | intros E; cbn in E; discriminate E
                 | intros _; cbn; split; reflexivity
                 | intros _; cbn; match goal with |- context [if ?b then _ else _] => destruct b end; split; reflexivity
                 | intros _; cbn; reflexivity
                 | cbn; exact I
                 | split ].
  -  
    first [ split; [exact MW| exact WW] | split; [exact MW| split; [exact WW| cbn; reflexivity]] ].
Qed.

 
Lemma gz_rw_range : forall s, ZArmsD.gz_rw s = 0 \/ ZArmsD.gz_rw s = GZ_R \/ ZArmsD.gz_rw s = GZ_W.
Proof.
  intros s. unfold ZArmsD.gz_rw.
  assert (H : forall l acc, acc = 0 \/ acc = GZ_R \/ acc = GZ_W ->
            let r := fold_left (fun rw ch => if ch =? 114 then GZ_R else if (ch =? 119) || (ch =? 97) then GZ_W else rw) l acc in
            r = 0 \/ r = GZ_R \/ r = GZ_W).
  { induction l as [|c l IH]; intros acc Ha; cbn [fold_left]; [exact Ha|]. apply IH.
    destruct (c =? 114); [tauto|]. destruct ((c =? 119) || (c =? 97)); tauto. }
  exact (H s 0 (or_introl eq_refl)).
Qed.

Lemma zliftS_new_core : forall {A B} (m : GH -> SMG A) (k : A -> MDP B) X kk nt (d0 d1 : DS) garb
    (R : A -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitP.MP libinvS kk d0 d1 -> 0 <= kk -> 0 <= nt -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  lift_at nt garb m [] R d1 ->
  (forall a d2 kept, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh')) ->
     R a kept -> List.NoDup kept -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.MPX kept (kk + nt) d0 d2 ->
     dspecP (atG X d2) (k a) Q) ->
  dspecP (atG X d1) (bindD (ZHooksS.zliftS raw_malloc raw_free garb m) k) Q.
Proof.
  intros A B m k X kk nt d0 d1 garb R Q (D1 & L1 & F1) Hkk Hnt Hkn Hroom (a & gh' & Erun & Hev & Htk & Hntk & Hreq & Hkept) Hk.
  pose proof (ArmKitP.mf_alloc_n _ _ _ F1) as Ha1. pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  pose proof (DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as [FZ NZ].
  rewrite DinvKeepGz.gz_ntick_rev in FZ.
  assert (HND : List.NoDup (GzRunS.gz_kept [] (rev (ZHooksS.gs_log gh')))) by (apply DinvKeep35.gz_kept_nodup; exact NZ).
  pose proof (di_ids _ D1) as [Fi NDd].
  destruct L1 as (P1 & O1 & S1 & B1).
  assert (Hlt : forall b, In b (map fst (d_blocks d1)) -> Z.of_N b < d_alloc_n d1).
  { intros b Hb. apply in_map_iff in Hb as (x & <- & Hx). exact (proj1 (Forall_forall _ _) Fi x Hx). }
  eapply dspecP_bind.
  { eapply ZLiftSFactsP.zliftS_G; [exact Erun| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.req_okT_P_all; exact Hreq]. }
  intros a'. apply dspecP_pointwise. intros dd s0 mo0 (-> & (ps & Hlen & ->) & HG).
  eapply dspecP_pre;
    [apply (Hk a (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' d1) _ (ex_intro _ gh' Erun) Hkept HND)
    | intros d s mo (-> & -> & ->); split; [reflexivity| exact HG]].
  split; [| split].
  - apply wk_dinv_zapplyS; [exact D1| | rewrite Htk; lia]. rewrite Htk. split; assumption.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.libinvXZ,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvX.libinvX.
    rewrite wk_zapplyS_h, wk_zapplyS_blocks.
    split; [| split; [exact O1| split; [apply wk_rapply_sizes; [apply Forall_rev; exact Hreq| exact S1]|]]].
    + pose proof (ZKillGzFactsQ.rapply_gz (rev (ZHooksS.gs_log gh')) (d_alloc_n d1) [] [] []
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d1)) ps (d_blocks d1) (d_alloc_n d1)
                    Hev ltac:(rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA_rev; exact Hlen)
                    ltac:(rewrite app_nil_r; exact P1) NDd) as PB.
      assert (PB' : Permutation (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.rapply
                                            (rev (ZHooksS.gs_log gh')) ps (d_blocks d1)))
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d1)
                       ++ GzRunS.gz_kept [] (rev (ZHooksS.gs_log gh')))).
      { apply PB.
        - intros b Hb. apply Hlt. apply (Permutation_in _ (Permutation_sym P1)). exact Hb.
        - intros b [].
        - intros b [].
        - intros b [].
        - intros b [].
        - lia.
        - rewrite DinvKeepGz.gz_ntick_rev. lia. }
      etransitivity; [exact PB'| apply Permutation_app_comm].
    + apply Forall_forall. intros e He.
      eapply Nat.le_trans; [apply wk_nbigE_rapply_le| exact (proj1 (Forall_forall _ _) B1 e He)].
      intros b Hb Hin. pose proof (proj1 (Forall_forall _ _) FZ b Hb) as H1. cbv beta in H1.
      assert (Hin2 : In b (map fst (d_blocks d1))).
      { apply (Permutation_in _ (Permutation_sym P1)). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks.
        apply in_flat_map. exists e. split; assumption. }
      pose proof (Hlt b Hin2). lia.
  - pose proof (wk_mf_zapplyS_h kk nt d0 d1 (rev (ZHooksS.gs_log gh')) ps gh' (d_h d1) F1 Hnt ltac:(rewrite Htk; lia)) as F2.
    replace (sd_h (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' d1) (d_h d1))
      with (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' d1) in F2
      by (unfold ZLiftSFacts.zapplyS; destruct d1; reflexivity).
    exact F2.
Qed.

 
Lemma zliftS_new_coreL : forall {A B} (m : GH -> SMG A) (k : A -> MDP B) X kk nt (d0 d1 : DS) garb
    (R : A -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitL.MPL libinvS kk d0 d1 -> 0 <= kk -> 0 <= nt -> nt <= 20 -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  lift_at nt garb m [] R d1 ->
  (forall a d2 kept, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh')) ->
     R a kept -> List.NoDup kept -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendL.MPXL kept (kk + nt) d0 d2 ->
     dspecL (atQ X d2) (k a) Q) ->
  dspecL (atQ X d1) (bindD (ZHooksS.zliftS raw_malloc raw_free garb m) k) Q.
Proof.
  intros A B m k X kk nt d0 d1 garb R Q (D1 & L1 & F1) Hkk Hnt Hn20 Hkn Hroom (a & gh' & Erun & Hev & Htk & Hntk & Hreq & Hkept) Hk.
  pose proof (ArmKitL.mfL_alloc_n _ _ _ F1) as Ha1. pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  pose proof (DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as [FZ NZ].
  rewrite DinvKeepGz.gz_ntick_rev in FZ.
  assert (HND : List.NoDup (GzRunS.gz_kept [] (rev (ZHooksS.gs_log gh')))) by (apply DinvKeep35.gz_kept_nodup; exact NZ).
  assert (HT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.lib_transient
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA (ZHooksS.gs_log gh')) (d_blocks d1)).
  { apply wk_lib_transient_20;
      [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.LI_facts_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D d1 D1 L1)|].
    pose proof (ZKillGzFactsQ.nZA_le_ntick (ZHooksS.gs_log gh')). lia. }
  pose proof (di_ids _ D1) as [Fi NDd].
  destruct L1 as (P1 & O1 & S1 & B1).
  assert (Hlt : forall b, In b (map fst (d_blocks d1)) -> Z.of_N b < d_alloc_n d1).
  { intros b Hb. apply in_map_iff in Hb as (x & <- & Hx). exact (proj1 (Forall_forall _ _) Fi x Hx). }
  eapply dspecL_bind.
  { eapply ZLiftSFactsP.zliftS_L; [exact Erun| exact Hreq| exact D1| exact HT]. }
  intros a'. apply dspecL_pointwise. intros dd s0 mo0 (-> & (ps & Hlen & ->) & HQC).
  eapply dspecL_pre;
    [apply (Hk a (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' d1) _ (ex_intro _ gh' Erun) Hkept HND)
    | intros d s mo (-> & -> & ->); split; [reflexivity| exact HQC]].
  split; [| split].
  - apply wk_dinv_zapplyS; [exact D1| | rewrite Htk; lia]. rewrite Htk. split; assumption.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.libinvXZ,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvX.libinvX.
    rewrite wk_zapplyS_h, wk_zapplyS_blocks.
    split; [| split; [exact O1| split; [apply wk_rapply_sizes; [apply Forall_rev; exact Hreq| exact S1]|]]].
    + pose proof (ZKillGzFactsQ.rapply_gz (rev (ZHooksS.gs_log gh')) (d_alloc_n d1) [] [] []
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d1)) ps (d_blocks d1) (d_alloc_n d1)
                    Hev ltac:(rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA_rev; exact Hlen)
                    ltac:(rewrite app_nil_r; exact P1) NDd) as PB.
      assert (PB' : Permutation (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.rapply
                                            (rev (ZHooksS.gs_log gh')) ps (d_blocks d1)))
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d1)
                       ++ GzRunS.gz_kept [] (rev (ZHooksS.gs_log gh')))).
      { apply PB.
        - intros b Hb. apply Hlt. apply (Permutation_in _ (Permutation_sym P1)). exact Hb.
        - intros b [].
        - intros b [].
        - intros b [].
        - intros b [].
        - lia.
        - rewrite DinvKeepGz.gz_ntick_rev. lia. }
      etransitivity; [exact PB'| apply Permutation_app_comm].
    + apply Forall_forall. intros e He.
      eapply Nat.le_trans; [apply wk_nbigE_rapply_le| exact (proj1 (Forall_forall _ _) B1 e He)].
      intros b Hb Hin. pose proof (proj1 (Forall_forall _ _) FZ b Hb) as H1. cbv beta in H1.
      assert (Hin2 : In b (map fst (d_blocks d1))).
      { apply (Permutation_in _ (Permutation_sym P1)). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks.
        apply in_flat_map. exists e. split; assumption. }
      pose proof (Hlt b Hin2). lia.
  - pose proof (wk_mfL_zapplyS_h kk nt d0 d1 (rev (ZHooksS.gs_log gh')) ps gh' (d_h d1) F1 Hnt ltac:(rewrite Htk; lia)) as F2.
    replace (sd_h (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' d1) (d_h d1))
      with (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' d1) in F2
      by (unfold ZLiftSFacts.zapplyS; destruct d1; reflexivity).
    exact F2.
Qed.

Section GzArmsS.
  Variable zstepD : N -> MDP Z.
  Hypothesis AM : arm_model zstepD ZKD ZKI ZKG libinvS.

  Lemma zsteps_37 : forall sc, ZArmsModelS.ZSTEPS sc 37%N = @GzCfgArmsS.op_gz_buffer PState bptr ps_so set_so_ps.
  Proof. intros sc. reflexivity. Qed.
  Lemma zsteps_38 : forall sc, ZArmsModelS.ZSTEPS sc 38%N =
    @GzCfgArmsS.op_gz_setparams PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h).
  Proof. intros sc. reflexivity. Qed.

   
  Lemma keepD_raw_mf : forall X (d0 : DS) p, dinv d0 -> libinvS d0 -> d_pc d0 <= d_fe d0 ->
    d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 ->
    dspecP (atG X d0) (ZArmsD.keepD raw_malloc raw_free K_RAW p) (stG X (ArmKitP.MP libinvS GZCLOSE_TICKS_S d0)).
  Proof using AM.
    intros X d0 p D L P Hr.
    eapply (ZArmsFactsS28_34.keep_capD_mf zstepD libinvS AM X d0 K_RAW); [exact D| exact L| exact P| exact Hr| left; reflexivity|].
    vm_compute. reflexivity.
  Qed.
  Lemma keepD_raw_mfL : forall X (d0 : DS) p, dinv d0 -> libinvS d0 -> d_pc d0 <= d_fe d0 ->
    d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 ->
    dspecL (atQ X d0) (ZArmsD.keepD raw_malloc raw_free K_RAW p) (stQ X (ArmKitL.MPL libinvS GZCLOSE_TICKS_S d0)).
  Proof using AM.
    intros X d0 p D L P Hr.
    eapply (ZArmsFactsS28_34.keep_capD_mfL zstepD libinvS AM X d0 K_RAW); [exact D| exact L| exact P| exact Hr| left; reflexivity|].
    vm_compute. reflexivity.
  Qed.

   
  Lemma armPS_37_W : forall sc, ZArmsModelSD.armPSD sc 37%N.
  Proof using AM.
    intros sc d X. skip_to_dinv. intros D L (P & Hal & Hob). rewrite zsteps_37.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity.
    apply (walkP_specP X 1 d); [lia|]. unfold GzCfgArmsS.op_gz_buffer.
    eapply bind_stGv; [apply (wk_dsl_hget_slot zstepD AM X d K_GZ D L P)|].
    intros w d1 (M1 & HW).
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (ArmKitP.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 21 D1 L1 P1)| apply KH_choice| apply KB_choice]. }
    intros sel d2 [(Hsel & M2) (Eh2 & Eb2 & Et2)].
    pose proof M2 as (D2 & L2 & F2).
    assert (F02 : ArmKitP.mf 0 d d2) by (exact (ArmKitP.mf_trans 0 0 d d1 d2 F1 F2 ltac:(lia) ltac:(lia))).
    assert (M02 : ArmKitP.MP libinvS 0 d d2) by (split; [exact D2| split; [exact L2| exact F02]]).
    destruct w as [[slot e]|]; [| apply (ArmKitP.ret_rc_mf libinvS X 0 1 d d2); [exact M02| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitP.ret_rc_mf libinvS X 0 1 d d2); [exact M02| lia| cbv; split; discriminate]).
    assert (Ho2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite Eh2; exact Ho).
    pose proof (wk_slot_OI d2 slot g L2 Ho2) as HOI.
    pose proof (bz_blks_OI g (nthN sel GzCfgArmsS.GZ_BUFFER_SIZES 0) HOI
                  (GzCfgDinv37S.tbl37m sel ltac:(apply Hsel; discriminate))) as [Eb' HOI'].
    cbv zeta.
    destruct (GzBufferS.gzbuffer_m g (nthN sel GzCfgArmsS.GZ_BUFFER_SIZES 0)) as [r g'] eqn:EB.
    cbn [snd] in Eb', HOI'. cbv beta iota.
    set (E' := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN slot (d_h d1) h_empty) |}).
    assert (M3 : ArmKitP.MP libinvS 0 d (sd_h d2 (set_nthN slot (d_h d2) E'))).
    { split; [| split].
      - apply wk_dinv_store_gz; [exact D2| exact Hn].
      - exact (bz_refile_same d2 slot g g' _ D2 L2 Ho2 Eb' HOI').
      - pose proof (ArmKitP.MP_pc _ _ _ _ M02) as P2.
        assert (F23 : ArmKitP.mf 0 d2 (sd_h d2 (set_nthN slot (d_h d2) E'))).
        { clear -P2. destruct d2; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. }
        exact (ArmKitP.mf_trans 0 0 d d2 _ F02 F23 ltac:(lia) ltac:(lia)). }
    eapply (bind_stG _ _ X _ (fun d' => d' = sd_h d2 (set_nthN slot (d_h d2) E'))).
    { eapply resG_stG; [apply modify_G; exact (wk_dheld_sd_h _ _)| reflexivity]. }
    intros [] d3 ->. unfold znote.
    eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X 0 d); [exact M3| lia| lia|].
    intros d4 M4. apply (ArmKitP.ret_rc_mf libinvS X (0 + 1) 1 d d4); [exact M4| lia|].
    destruct (r =? 0); cbv; split; discriminate.
  Qed.

  Lemma armLS_37_W : forall sc, ZArmsModelSD.armLSD sc 37%N.
  Proof using AM.
    intros sc d X. skip_to_dinv. intros D L (P & Hal & Hob) HX. rewrite zsteps_37.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity.
    apply (walkL_specL X 1 d); [exact HX| lia|]. unfold GzCfgArmsS.op_gz_buffer.
    eapply bind_stQv; [apply (wk_dsl_hget_slotL zstepD AM X d K_GZ D L P)|].
    intros w d1 (M1 & HW).
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (ArmKitL.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 21 D1 L1 P1)| apply KH_choice| apply KB_choice]. }
    intros sel d2 [(Hsel & M2) (Eh2 & Eb2 & Et2)].
    pose proof M2 as (D2 & L2 & F2).
    assert (F02 : ArmKitL.mfL 0 d d2) by (exact (ArmKitL.mfL_trans 0 0 d d1 d2 F1 F2 ltac:(lia) ltac:(lia))).
    assert (M02 : ArmKitL.MPL libinvS 0 d d2) by (split; [exact D2| split; [exact L2| exact F02]]).
    destruct w as [[slot e]|]; [| apply (ArmKitL.ret_rc_mf libinvS X 0 1 d d2); [exact M02| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitL.ret_rc_mf libinvS X 0 1 d d2); [exact M02| lia| cbv; split; discriminate]).
    assert (Ho2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite Eh2; exact Ho).
    pose proof (wk_slot_OI d2 slot g L2 Ho2) as HOI.
    pose proof (bz_blks_OI g (nthN sel GzCfgArmsS.GZ_BUFFER_SIZES 0) HOI
                  (GzCfgDinv37S.tbl37m sel ltac:(apply Hsel; discriminate))) as [Eb' HOI'].
    cbv zeta.
    destruct (GzBufferS.gzbuffer_m g (nthN sel GzCfgArmsS.GZ_BUFFER_SIZES 0)) as [r g'] eqn:EB.
    cbn [snd] in Eb', HOI'. cbv beta iota.
    set (E' := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN slot (d_h d1) h_empty) |}).
    assert (M3 : ArmKitL.MPL libinvS 0 d (sd_h d2 (set_nthN slot (d_h d2) E'))).
    { split; [| split].
      - apply wk_dinv_store_gz; [exact D2| exact Hn].
      - exact (bz_refile_same d2 slot g g' _ D2 L2 Ho2 Eb' HOI').
      - pose proof (ArmKitL.MPL_pc _ _ _ _ M02) as P2.
        assert (F23 : ArmKitL.mfL 0 d2 (sd_h d2 (set_nthN slot (d_h d2) E'))).
        { clear -P2. destruct d2; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. }
        exact (ArmKitL.mfL_trans 0 0 d d2 _ F02 F23 ltac:(lia) ltac:(lia)). }
    eapply (bind_stQ _ _ X _ (fun d' => d' = sd_h d2 (set_nthN slot (d_h d2) E'))).
    { eapply resQ_stQ; [apply modify_Q; exact (wk_held_sd_h _ _)| reflexivity]. }
    intros [] d3 ->. unfold znote.
    eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X 0 d); [exact M3| lia| lia|].
    intros d4 M4. apply (ArmKitL.ret_rc_mf libinvS X (0 + 1) 1 d d4); [exact M4| lia|].
    destruct (r =? 0); cbv; split; discriminate.
  Qed.

   
  Lemma armPS_38_W : forall sc, ZArmsModelSD.armPSD sc 38%N.
  Proof using AM.
    intros sc d X _ _ _ Hwf0 _ D L (P & Hal & Hob).
    assert (Hwf : SysState.sys_wf (zt_sys (d_t d))) by (wf_at d Hwf0).
    rewrite zsteps_38.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkP_specP X 10 d); [lia|]. unfold GzCfgArmsS.op_gz_setparams.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (wk_dsl_hget_slot zstepD AM X d K_GZ D L P)| apply KH_hget| apply KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (ArmKitP.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 14 D1 L1 P1)| apply KH_choice| apply KB_choice]. }
    intros lv d2 [(Hlv & M2) (Eh2 & Eb2 & Et2)].
    pose proof (wk_MP_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
    pose proof M02 as (D2 & L2 & F2). pose proof (ArmKitP.MP_pc _ _ _ _ M02) as P2.
    eapply bind_stGv.
    { eapply wk_step_keepP; [apply (ArmKitP.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvS AM X d2 9 D2 L2 P2)| apply KH_choice| apply KB_choice]. }
    intros sv d3 [(Hsv & M3) (Eh3 & Eb3 & Et3)].
    pose proof (wk_MP_join 0 0 d d2 d3 M02 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
    pose proof M03 as (D3 & L3 & F3).
    assert (Hlv' : (lv < 14)%N) by (apply Hlv; discriminate). assert (Hsv' : (sv < 9)%N) by (apply Hsv; discriminate).
    cbv zeta.
    destruct w as [[slot e]|]; [| apply (ArmKitP.ret_rc_mf libinvS X 0 10 d d3); [exact M03| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitP.ret_rc_mf libinvS X 0 10 d d3); [exact M03| lia| cbv; split; discriminate]).
    assert (Ho3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite Eh3, Eh2; exact Ho).
    assert (Hwf3 : SysState.sys_wf (zt_sys (d_t d3))) by (rewrite Et3, Et2, Et1; exact Hwf).
    pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
    destruct (run38_runS g (Z.of_N lv - 2) (Z.of_N sv - 2) HOI) as [j RUN].
    pose proof (gzsetparams_big g (Z.of_N lv - 2) (Z.of_N sv - 2) (wk_wokw_of_OI g HOI)) as BIG.
    eapply (zliftS_hstore_mf2W (M38 g (Z.of_N lv - 2) (Z.of_N sv - 2)) _ X 0 9 j d d3 ZHooksD.G0 slot
              (h_n (nthN slot (d_h d1) h_empty)) g);
      [exact M03| lia| lia| lia| exact Hal| exact Hn| exact Ho3| exact Hwf3| exact RUN| | |].
    - intros a kept HRa HND. exact (HRa HND).
    - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ HRa.
      pose proof (ArmKitP.mf_alloc_n _ _ _ F3) as Ha3.
      pose proof (wk_kept_nodup d3 slot g _ D3 L3 Ho3 Hev ltac:(lia)) as HND.
      apply (big_bigok d3 slot g (snd a) _ ps D3 L3 Ho3 Hev); [lia| exact (proj1 (HRa HND))|].
      apply gz_bigok_rev_n. exact (BIG ZHooksD.G0 (ZHooksS.gs0 d3) a gh' eq_refl Erun').
    - intros r g1 d4 M4. unfold znote.
      eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X (0 + 9) d d4); [exact M4| lia| lia|].
      intros d5 M5. apply (ArmKitP.ret_rc_mf libinvS X (0 + 9 + 1) 10 d d5); [exact M5| lia|].
      destruct (r =? ZIface.Z_OK); cbv; split; discriminate.
  Qed.

  Lemma armLS_38_W : forall sc, ZArmsModelSD.armLSD sc 38%N.
  Proof using AM.
    intros sc d X _ _ _ Hwf0 _ D L (P & Hal & Hob) HX.
    assert (Hwf : SysState.sys_wf (zt_sys (d_t d))) by (wf_at d Hwf0).
    rewrite zsteps_38.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    apply (walkL_specL X 10 d); [exact HX| lia|]. unfold GzCfgArmsS.op_gz_setparams.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (wk_dsl_hget_slotL zstepD AM X d K_GZ D L P)| apply KH_hget| apply KB_hget]. }
    intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
    pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (ArmKitL.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 14 D1 L1 P1)| apply KH_choice| apply KB_choice]. }
    intros lv d2 [(Hlv & M2) (Eh2 & Eb2 & Et2)].
    pose proof (wk_MPL_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
    pose proof M02 as (D2 & L2 & F2). pose proof (ArmKitL.MPL_pc _ _ _ _ M02) as P2.
    eapply bind_stQv.
    { eapply wk_step_keepL; [apply (ArmKitL.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvS AM X d2 9 D2 L2 P2)| apply KH_choice| apply KB_choice]. }
    intros sv d3 [(Hsv & M3) (Eh3 & Eb3 & Et3)].
    pose proof (wk_MPL_join 0 0 d d2 d3 M02 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
    pose proof M03 as (D3 & L3 & F3).
    assert (Hlv' : (lv < 14)%N) by (apply Hlv; discriminate). assert (Hsv' : (sv < 9)%N) by (apply Hsv; discriminate).
    cbv zeta.
    destruct w as [[slot e]|]; [| apply (ArmKitL.ret_rc_mf libinvS X 0 10 d d3); [exact M03| lia| cbv; split; discriminate]].
    destruct (HW slot e eq_refl) as [He Hn]. subst e.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
      try (apply (ArmKitL.ret_rc_mf libinvS X 0 10 d d3); [exact M03| lia| cbv; split; discriminate]).
    assert (Ho3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite Eh3, Eh2; exact Ho).
    assert (Hwf3 : SysState.sys_wf (zt_sys (d_t d3))) by (rewrite Et3, Et2, Et1; exact Hwf).
    pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
    destruct (run38_runS g (Z.of_N lv - 2) (Z.of_N sv - 2) HOI) as [j RUN].
    pose proof (gzsetparams_big g (Z.of_N lv - 2) (Z.of_N sv - 2) (wk_wokw_of_OI g HOI)) as BIG.
    eapply (zliftS_hstore_mfL2W (M38 g (Z.of_N lv - 2) (Z.of_N sv - 2)) _ X 0 9 j d d3 ZHooksD.G0 slot
              (h_n (nthN slot (d_h d1) h_empty)) g);
      [exact M03| lia| lia| lia| lia| exact Hal| exact Hn| exact Ho3| exact Hwf3| exact RUN| | |].
    - intros a kept HRa HND. exact (HRa HND).
    - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ HRa.
      pose proof (ArmKitL.mfL_alloc_n _ _ _ F3) as Ha3.
      pose proof (wk_kept_nodup d3 slot g _ D3 L3 Ho3 Hev ltac:(lia)) as HND.
      apply (big_bigok d3 slot g (snd a) _ ps D3 L3 Ho3 Hev); [lia| exact (proj1 (HRa HND))|].
      apply gz_bigok_rev_n. exact (BIG ZHooksD.G0 (ZHooksS.gs0 d3) a gh' eq_refl Erun').
    - intros r g1 d4 M4. unfold znote.
      eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X (0 + 9) d d4); [exact M4| lia| lia|].
      intros d5 M5. apply (ArmKitL.ret_rc_mf libinvS X (0 + 9 + 1) 10 d d5); [exact M5| lia|].
      destruct (r =? ZIface.Z_OK); cbv; split; discriminate.
  Qed.

  Lemma gz_extrasD_mf : forall k X (d0 : DS), dinv d0 -> libinvS d0 -> d_pc d0 <= d_fe d0 ->
    dspecP (atG X d0) (@ZArmsD.gz_extrasD PState bptr k) (stG X (ArmKitP.MP libinvS 0 d0)).
  Proof using AM.
    induction k as [|k IH]; intros X d0 D L P; cbn [ZArmsD.gz_extrasD].
    - apply (ArmKitP.ret_mf libinvS); assumption.
    - replace 0 with (0 + 0) by lia.
      eapply (ArmKitP.bind_mf libinvS _ _ X 0 0); [apply (ArmKitP.dsl_choice_mf zstepD _ _ _ libinvS AM); assumption| | lia| lia].
      intros c d1 (D1 & L1 & F1). replace 0 with (0 + 0) by lia.
      eapply (ArmKitP.bind_mf libinvS _ _ X 0 0); [apply IH; [exact D1| exact L1| destruct F1; lia]| | lia| lia].
      intros t d2 (D2 & L2 & F2). apply (ArmKitP.ret_mf libinvS); [exact D2| exact L2| destruct F2; lia].
  Qed.

  Lemma gz_modeD_mfv : forall X (d0 : DS), dinv d0 -> libinvS d0 -> d_pc d0 <= d_fe d0 ->
    dspecP (atG X d0) (@ZArmsD.gz_modeD PState bptr)
      (stGv X (fun mr d' => ArmKitP.MP libinvS 0 d0 d' /\ (snd mr = 0 \/ snd mr = GZ_R \/ snd mr = GZ_W))).
  Proof using AM.
    intros X d0 D L P. unfold ZArmsD.gz_modeD.
    eapply (bind_stG _ _ X _ (ArmKitP.MP libinvS 0 d0)); [apply (ArmKitP.dsl_choice_mf zstepD _ _ _ libinvS AM); assumption|].
    intros b d1 M1. pose proof M1 as (D1 & L1 & F1).
    eapply (bind_stG _ _ X _ (ArmKitP.MP libinvS 0 d0)).
    { eapply stG_weaken; [apply (ArmKitP.dsl_choice_mf zstepD _ _ _ libinvS AM); [exact D1| exact L1| destruct F1; lia]|].
      intros d2 M2. destruct M1 as (_ & _ & G1). destruct M2 as (D2 & L2 & G2).
      split; [exact D2| split; [exact L2| exact (ArmKitP.mf_trans 0 0 _ _ _ G1 G2 ltac:(lia) ltac:(lia))]]. }
    intros nx d2 M2. pose proof M2 as (D2 & L2 & F2).
    eapply (bind_stG _ _ X _ (ArmKitP.MP libinvS 0 d0)).
    { eapply stG_weaken; [apply gz_extrasD_mf; [exact D2| exact L2| destruct F2; lia]|].
      intros d3 M3. destruct M2 as (_ & _ & G2). destruct M3 as (D3 & L3 & G3).
      split; [exact D3| split; [exact L3| exact (ArmKitP.mf_trans 0 0 _ _ _ G2 G3 ltac:(lia) ltac:(lia))]]. }
    intros xs d3 M3. cbv zeta. eapply resG_stGv; [apply ret_G|]. split; [exact M3| apply gz_rw_range].
  Qed.

  Lemma cstr_len_mfv : forall X (d0 : DS) cap, dinv d0 -> libinvS d0 -> d_pc d0 <= d_fe d0 ->
    dspecP (atG X d0) (dsl_cstr (T:=zt) (H:=zobj) raw_malloc Lz cap)
      (stGv X (fun so d' => ArmKitP.MP libinvS 0 d0 d' /\ forall cs, so = Some cs -> (length cs <= N.to_nat cap + 1)%nat)).
  Proof using AM.
    intros X d0 cap Hd Hl Hpc. unfold dsl_cstr.
    eapply bind_stGv; [apply (ArmKitP.dsl_take_mfv zstepD _ _ _ libinvS AM X d0 cap Hd Hl Hpc)|].
    intros p d1 [[_ Hlen] M1]. pose proof M1 as (D1 & L1 & F1).
    eapply dspecP_post; [apply (ArmKitP.dsl_dup_mfv zstepD _ _ _ libinvS AM X d1 p 1 D1 L1 (ArmKitP.MP_pc _ _ _ _ M1))|].
    intros q d' s mo [[M2 Hq] HG]. split; [| exact HG]. split.
    - destruct M1 as (_ & _ & G1). destruct M2 as (D2 & L2 & G2).
      split; [exact D2| split; [exact L2| exact (ArmKitP.mf_trans 0 0 d0 d1 d' G1 G2 ltac:(lia) ltac:(lia))]].
    - intros cs E. rewrite (Hq cs E), length_app, length_map, repeatN_repeat, repeat_length. lia.
  Qed.
  Lemma gz_extrasD_mfL : forall k X (d0 : DS), dinv d0 -> libinvS d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@ZArmsD.gz_extrasD PState bptr k) (stQ X (ArmKitL.MPL libinvS 0 d0)).
  Proof using AM.
    induction k as [|k IH]; intros X d0 D L P; cbn [ZArmsD.gz_extrasD].
    - apply (ArmKitL.ret_mf libinvS); assumption.
    - replace 0 with (0 + 0) by lia.
      eapply (ArmKitL.bind_mf libinvS _ _ X 0 0); [apply (ArmKitL.dsl_choice_mf zstepD _ _ _ libinvS AM); assumption| | lia| lia].
      intros c d1 (D1 & L1 & F1). replace 0 with (0 + 0) by lia.
      eapply (ArmKitL.bind_mf libinvS _ _ X 0 0); [apply IH; [exact D1| exact L1| destruct F1; lia]| | lia| lia].
      intros t d2 (D2 & L2 & F2). apply (ArmKitL.ret_mf libinvS); [exact D2| exact L2| destruct F2; lia].
  Qed.

  Lemma gz_modeD_mfvL : forall X (d0 : DS), dinv d0 -> libinvS d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@ZArmsD.gz_modeD PState bptr)
      (stQv X (fun mr d' => ArmKitL.MPL libinvS 0 d0 d' /\ (snd mr = 0 \/ snd mr = GZ_R \/ snd mr = GZ_W))).
  Proof using AM.
    intros X d0 D L P. unfold ZArmsD.gz_modeD.
    eapply (bind_stQ _ _ X _ (ArmKitL.MPL libinvS 0 d0)); [apply (ArmKitL.dsl_choice_mf zstepD _ _ _ libinvS AM); assumption|].
    intros b d1 M1. pose proof M1 as (D1 & L1 & F1).
    eapply (bind_stQ _ _ X _ (ArmKitL.MPL libinvS 0 d0)).
    { eapply stQ_weaken; [apply (ArmKitL.dsl_choice_mf zstepD _ _ _ libinvS AM); [exact D1| exact L1| destruct F1; lia]|].
      intros d2 M2. destruct M1 as (_ & _ & G1). destruct M2 as (D2 & L2 & G2).
      split; [exact D2| split; [exact L2| exact (ArmKitL.mfL_trans 0 0 _ _ _ G1 G2 ltac:(lia) ltac:(lia))]]. }
    intros nx d2 M2. pose proof M2 as (D2 & L2 & F2).
    eapply (bind_stQ _ _ X _ (ArmKitL.MPL libinvS 0 d0)).
    { eapply stQ_weaken; [apply gz_extrasD_mfL; [exact D2| exact L2| destruct F2; lia]|].
      intros d3 M3. destruct M2 as (_ & _ & G2). destruct M3 as (D3 & L3 & G3).
      split; [exact D3| split; [exact L3| exact (ArmKitL.mfL_trans 0 0 _ _ _ G2 G3 ltac:(lia) ltac:(lia))]]. }
    intros xs d3 M3. cbv zeta. eapply resQ_stQv; [apply ret_Q|]. split; [exact M3| apply gz_rw_range].
  Qed.

  Lemma cstr_len_mfvL : forall X (d0 : DS) cap, dinv d0 -> libinvS d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (dsl_cstr (T:=zt) (H:=zobj) raw_malloc Lz cap)
      (stQv X (fun so d' => ArmKitL.MPL libinvS 0 d0 d' /\ forall cs, so = Some cs -> (length cs <= N.to_nat cap + 1)%nat)).
  Proof using AM.
    intros X d0 cap Hd Hl Hpc. unfold dsl_cstr.
    eapply bind_stQv; [apply (ArmKitL.dsl_take_mfv zstepD _ _ _ libinvS AM X d0 cap Hd Hl Hpc)|].
    intros p d1 [[_ Hlen] M1]. pose proof M1 as (D1 & L1 & F1).
    eapply dspecL_post; [apply (ArmKitL.dsl_dup_mfv zstepD _ _ _ libinvS AM X d1 p 1 D1 L1 (ArmKitL.MPL_pc _ _ _ _ M1))|].
    intros q d' s mo [[M2 Hq] HG]. split; [| exact HG]. split.
    - destruct M1 as (_ & _ & G1). destruct M2 as (D2 & L2 & G2).
      split; [exact D2| split; [exact L2| exact (ArmKitL.mfL_trans 0 0 d0 d1 d' G1 G2 ltac:(lia) ltac:(lia))]].
    - intros cs E. rewrite (Hq cs E), length_app, length_map, repeatN_repeat, repeat_length. lia.
  Qed.

   
  Lemma zsteps_35 : forall sc, ZArmsModelS.ZSTEPS sc 35%N = @GzOpenArmS.op_gz_open PState bptr raw_malloc raw_free ps_so set_so_ps.
  Proof. intros sc. reflexivity. Qed.
  Lemma zsteps_36 : forall sc, ZArmsModelS.ZSTEPS sc 36%N = @GzCfgArmsS.op_gz_dopen PState bptr raw_malloc raw_free ps_so set_so_ps.
  Proof. intros sc. reflexivity. Qed.

  Section Op35_36.
    Hypothesis GZ : GzCloseRunNoWf.gzclose_run_nowf_stmt.

  Lemma armPS_35_W : forall sc, ZArmsModelSD.armPSD sc 35%N.
  Proof using AM GZ.
    intros sc d X. skip_to_dinv. intros D L (P & Hal & Hob). rewrite zsteps_35.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    assert (HG : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (walkP_specP X 18 d); [lia|]. unfold GzOpenArmS.op_gz_open.
    eapply bind_stGv; [apply (cstr_len_mfv X d 255 D L P)|].
    intros pc d1 [M1 Hpc]. pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
    destruct pc as [l|]; [| apply (ArmKitP.ret_rc_mf libinvS X 0 18 d d1); [exact M1| lia| cbv; split; discriminate]].
    cbv zeta.
    eapply bind_stGv; [apply (gz_modeD_mfv X d1 D1 L1 P1)|].
    intros [mode rw] d2 [M2 Hrw]. cbn [snd] in Hrw.
    pose proof (wk_MP_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
    pose proof (Hpc l eq_refl) as Hl. change (N.to_nat 255 + 1)%nat with 256%nat in Hl.
    assert (HP : Z.of_nat (length (firstn (DeflateApi2.zstrlen l) l)) <= GzPathS.GZ_PATH_MAX).
    { rewrite length_firstn. unfold GzPathS.GZ_PATH_MAX. lia. }
    pose proof (GzOpenRunNoWf.gz_open_runL ZHooksD.G0 [] (firstn (DeflateApi2.zstrlen l) l) (-1) mode HP) as RUNL.
    pose proof (lift_at_nowf _ _ ZHooksD.G0 _ [] _ d2 (GzRunNoWf.gz_runS_of_runL_nowf _ _ _ _ _ _ RUNL)) as LA.
    cbv beta iota.
    eapply (zliftS_new_core _ _ X 0 GzOpenRunNoWf.GZOPEN_TICKS d d2 ZHooksD.G0 _ _ M02 ltac:(lia) ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS; lia)
              ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS; lia) Hal LA).
    intros r d3 kept (gh' & Erun) [HN HS] ND M3.
    eapply bind_stGv; [apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.tget_X X kept _ d d3 M3)|].
    intros t d4 [_ M4]. unfold znote.
    pose proof M4 as (D4 & L4 & F4). pose proof (ArmKitP.mf_out_bytes _ _ _ F4) as Ob4. pose proof (ArmKitP.mf_alloc_n _ _ _ F4) as Ha4.
    eapply (bind_stG _ _ X _ (MPX kept (0 + GzOpenRunNoWf.GZOPEN_TICKS + 1) d)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.note_X X kept _ d d4 _ M4);
        unfold GzOpenRunNoWf.GZOPEN_TICKS in *; lia. }
    intros [] d5 M5.
    destruct r as [g|].
    - destruct (HS g eq_refl) as [Ek Hok]. cbn [app] in Ek.
      destruct (open_m_shape _ _ _ _ _ _ _ Erun g eq_refl) as (self & pblk & gm & fd & st & Eg).
      assert (NDg : List.NoDup (GzStateS.gz_blks g)) by (rewrite <- Ek; exact ND).
      assert (HOI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_gz g))
        by (subst g; exact (oi_opened _ _ _ _ _ _ Hok NDg)).
      assert (H5 : (length (GzStateS.gz_blks g) <= 5)%nat) by (subst g; cbn; lia).
      eapply bind_stGv.
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.hput_fileX GZ X kept _ d d5 K_GZ (ZO_gz g) _ M5);
          [unfold GzOpenRunNoWf.GZOPEN_TICKS; lia| unfold GzOpenRunNoWf.GZOPEN_TICKS; lia| exact H5| reflexivity| exact HOI|
           cbn; rewrite Ek; apply Permutation_refl| cbv; split; discriminate|].
        destruct Hrw as [-> | [-> | ->]]; (vm_compute; split; [discriminate| reflexivity]). }
      intros slot d6 [M6 _].
      apply (ArmKitP.ret_rc_mf libinvS X (0 + GzOpenRunNoWf.GZOPEN_TICKS + 1 + GZCLOSE_TICKS_S) 18 d d6);
        [exact M6| unfold GzOpenRunNoWf.GZOPEN_TICKS; lia|].
      cbv; split; discriminate.
    - assert (Ek : kept = []) by (apply Permutation_nil, Permutation_sym; exact (HN eq_refl)). subst kept.
      apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.MPX_nil _ _ _)) in M5.
      apply (ArmKitP.ret_rc_mf libinvS X (0 + GzOpenRunNoWf.GZOPEN_TICKS + 1) 18 d d5);
        [exact M5| unfold GzOpenRunNoWf.GZOPEN_TICKS; lia| cbv; split; discriminate].
  Qed.
  Lemma armLS_35_W : forall sc, ZArmsModelSD.armLSD sc 35%N.
  Proof using AM GZ.
    intros sc d X. skip_to_dinv. intros D L (P & Hal & Hob) HX. rewrite zsteps_35.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    assert (HG : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (walkL_specL X 18 d); [exact HX| lia|]. unfold GzOpenArmS.op_gz_open.
    eapply bind_stQv; [apply (cstr_len_mfvL X d 255 D L P)|].
    intros pc d1 [M1 Hpc]. pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
    destruct pc as [l|]; [| apply (ArmKitL.ret_rc_mf libinvS X 0 18 d d1); [exact M1| lia| cbv; split; discriminate]].
    cbv zeta.
    eapply bind_stQv; [apply (gz_modeD_mfvL X d1 D1 L1 P1)|].
    intros [mode rw] d2 [M2 Hrw]. cbn [snd] in Hrw.
    pose proof (wk_MPL_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
    pose proof (Hpc l eq_refl) as Hl. change (N.to_nat 255 + 1)%nat with 256%nat in Hl.
    assert (HP : Z.of_nat (length (firstn (DeflateApi2.zstrlen l) l)) <= GzPathS.GZ_PATH_MAX).
    { rewrite length_firstn. unfold GzPathS.GZ_PATH_MAX. lia. }
    pose proof (GzOpenRunNoWf.gz_open_runL ZHooksD.G0 [] (firstn (DeflateApi2.zstrlen l) l) (-1) mode HP) as RUNL.
    pose proof (lift_at_nowf _ _ ZHooksD.G0 _ [] _ d2 (GzRunNoWf.gz_runS_of_runL_nowf _ _ _ _ _ _ RUNL)) as LA.
    cbv beta iota.
    eapply (zliftS_new_coreL _ _ X 0 GzOpenRunNoWf.GZOPEN_TICKS d d2 ZHooksD.G0 _ _ M02 ltac:(lia) ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS; lia)
              ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS; lia)
              ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS; lia) Hal LA).
    intros r d3 kept (gh' & Erun) [HN HS] ND M3.
    eapply bind_stQv; [apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendL.tget_XL X kept _ d d3 M3)|].
    intros t d4 [_ M4]. unfold znote.
    pose proof M4 as (D4 & L4 & F4). pose proof (ArmKitL.mfL_out_bytes _ _ _ F4) as Ob4. pose proof (ArmKitL.mfL_alloc_n _ _ _ F4) as Ha4.
    eapply (bind_stQ _ _ X _ (MPXL kept (0 + GzOpenRunNoWf.GZOPEN_TICKS + 1) d)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendL.note_XL X kept _ d d4 _ M4);
        unfold GzOpenRunNoWf.GZOPEN_TICKS in *; lia. }
    intros [] d5 M5.
    destruct r as [g|].
    - destruct (HS g eq_refl) as [Ek Hok]. cbn [app] in Ek.
      destruct (open_m_shape _ _ _ _ _ _ _ Erun g eq_refl) as (self & pblk & gm & fd & st & Eg).
      assert (NDg : List.NoDup (GzStateS.gz_blks g)) by (rewrite <- Ek; exact ND).
      assert (HOI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_gz g))
        by (subst g; exact (oi_opened _ _ _ _ _ _ Hok NDg)).
      assert (H5 : (length (GzStateS.gz_blks g) <= 5)%nat) by (subst g; cbn; lia).
      eapply bind_stQv.
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendL.hput_fileXL GZ X kept _ d d5 K_GZ (ZO_gz g) _ M5);
          [unfold GzOpenRunNoWf.GZOPEN_TICKS; lia| unfold GzOpenRunNoWf.GZOPEN_TICKS; lia| exact H5| reflexivity| exact HOI|
           cbn; rewrite Ek; apply Permutation_refl| cbv; split; discriminate|].
        destruct Hrw as [-> | [-> | ->]]; (vm_compute; split; [discriminate| reflexivity]). }
      intros slot d6 [M6 _].
      apply (ArmKitL.ret_rc_mf libinvS X (0 + GzOpenRunNoWf.GZOPEN_TICKS + 1 + GZCLOSE_TICKS_S) 18 d d6);
        [exact M6| unfold GzOpenRunNoWf.GZOPEN_TICKS; lia|].
      cbv; split; discriminate.
    - assert (Ek : kept = []) by (apply Permutation_nil, Permutation_sym; exact (HN eq_refl)). subst kept.
      apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendL.MPXL_nil _ _ _)) in M5.
      apply (ArmKitL.ret_rc_mf libinvS X (0 + GzOpenRunNoWf.GZOPEN_TICKS + 1) 18 d d5);
        [exact M5| unfold GzOpenRunNoWf.GZOPEN_TICKS; lia| cbv; split; discriminate].
  Qed.
  Lemma armPS_36_W : forall sc, ZArmsModelSD.armPSD sc 36%N.
  Proof using AM GZ.
    intros sc d X. skip_to_dinv. intros D L (P & Hal & Hob). rewrite zsteps_36.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    assert (HG : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (walkP_specP X 19 d); [lia|]. unfold GzCfgArmsS.op_gz_dopen.
    eapply bind_stGv; [apply (ArmKitP.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvS AM X d 4 D L P)|].
    intros src d1 [_ M1]. pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
    eapply (bind_stGv _ _ X _ (fun _ d' => ArmKitP.MP libinvS 0 d d')).
    { destruct (src =? 0)%N; [| destruct (src =? 1)%N; [| destruct (src =? 2)%N]].
      - eapply bind_stGv; [apply (ArmKitP.dsl_hget_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 K_FD D1 L1 P1)|].
        intros w d2 [M2 _]. eapply resG_stGv; [apply ret_G|]. exact (wk_MP_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)).
      - eapply bind_stGv; [apply (ArmKitP.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 16 D1 L1 P1)|].
        intros c d2 [_ M2]. cbv zeta. eapply resG_stGv; [apply ret_G|]. exact (wk_MP_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)).
      - eapply resG_stGv; [apply ret_G|]. exact M1.
      - eapply bind_stGv; [apply (ArmKitP.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 (Z.to_N SysState.NFD) D1 L1 P1)|].
        intros c d2 [_ M2]. eapply resG_stGv; [apply ret_G|]. exact (wk_MP_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)). }
    intros fdo d2 M2. pose proof M2 as (D2 & L2 & F2). pose proof (ArmKitP.MP_pc _ _ _ _ M2) as P2.
    destruct fdo as [fd|]; [| apply (ArmKitP.ret_rc_mf libinvS X 0 19 d d2); [exact M2| lia| cbv; split; discriminate]].
    eapply bind_stGv; [apply (gz_modeD_mfv X d2 D2 L2 P2)|].
    intros [mode rw] d3 [M3 Hrw]. cbn [snd] in Hrw.
    pose proof (wk_MP_join 0 0 d d2 d3 M2 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
    pose proof (GzDopenRunO.gzdopen_run_o ZHooksD.G0 fd mode) as RUNL.
    pose proof (lift_at_nowf _ _ ZHooksD.G0 _ [] _ d3 (GzRunNoWf.gz_runS_of_runL_nowf _ _ _ _ _ _ RUNL)) as LA.
    cbv beta iota.
    eapply (zliftS_new_core _ _ X 0 GzDopenRun.GZDOPEN_TICKS d d3 ZHooksD.G0 _ _ M03 ltac:(lia)
              ltac:(unfold GzDopenRun.GZDOPEN_TICKS; lia) ltac:(unfold GzDopenRun.GZDOPEN_TICKS; lia) Hal LA).
    intros r d4 kept (gh' & Erun) [HN HS] ND M4. unfold znote.
    pose proof M4 as (D4 & L4 & F4). pose proof (ArmKitP.mf_out_bytes _ _ _ F4) as Ob4. pose proof (ArmKitP.mf_alloc_n _ _ _ F4) as Ha4.
    eapply (bind_stG _ _ X _ (MPX kept (0 + GzDopenRun.GZDOPEN_TICKS + 1) d)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.note_X X kept _ d d4 _ M4);
        unfold GzDopenRun.GZDOPEN_TICKS in *; lia. }
    intros [] d5 M5.
    destruct r as [g|].
    - destruct (HS g eq_refl) as [Ek Hok]. cbn [app] in Ek.
      destruct (dopen_m_shape _ _ _ _ _ _ Erun g eq_refl) as (self & pblk & gm & fd' & st & Eg).
      assert (NDg : List.NoDup (GzStateS.gz_blks g)) by (rewrite <- Ek; exact ND).
      assert (HOI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_gz g))
        by (subst g; exact (oi_opened _ _ _ _ _ _ Hok NDg)).
      assert (H5 : (length (GzStateS.gz_blks g) <= 5)%nat) by (subst g; cbn; lia).
      eapply bind_stGv.
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.hput_fileX GZ X kept _ d d5 K_GZ (ZO_gz g) _ M5);
          [unfold GzDopenRun.GZDOPEN_TICKS; lia| unfold GzDopenRun.GZDOPEN_TICKS; lia| exact H5| reflexivity| exact HOI|
           cbn; rewrite Ek; apply Permutation_refl| cbv; split; discriminate|].
        destruct Hrw as [-> | [-> | ->]]; (vm_compute; split; [discriminate| reflexivity]). }
      intros slot d6 [M6 _].
      apply (ArmKitP.ret_rc_mf libinvS X (0 + GzDopenRun.GZDOPEN_TICKS + 1 + GZCLOSE_TICKS_S) 19 d d6);
        [exact M6| unfold GzDopenRun.GZDOPEN_TICKS; lia|].
      cbv; split; discriminate.
    - assert (Ek : kept = []) by (apply Permutation_nil, Permutation_sym; exact (HN eq_refl)). subst kept.
      apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.MPX_nil _ _ _)) in M5.
      apply (ArmKitP.ret_rc_mf libinvS X (0 + GzDopenRun.GZDOPEN_TICKS + 1) 19 d d5);
        [exact M5| unfold GzDopenRun.GZDOPEN_TICKS; lia| cbv; split; discriminate].
  Qed.
  Lemma armLS_36_W : forall sc, ZArmsModelSD.armLSD sc 36%N.
  Proof using AM GZ.
    intros sc d X. skip_to_dinv. intros D L (P & Hal & Hob) HX. rewrite zsteps_36.
    assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
    assert (HG : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (walkL_specL X 19 d); [exact HX| lia|]. unfold GzCfgArmsS.op_gz_dopen.
    eapply bind_stQv; [apply (ArmKitL.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvS AM X d 4 D L P)|].
    intros src d1 [_ M1]. pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
    eapply (bind_stQv _ _ X _ (fun _ d' => ArmKitL.MPL libinvS 0 d d')).
    { destruct (src =? 0)%N; [| destruct (src =? 1)%N; [| destruct (src =? 2)%N]].
      - eapply bind_stQv; [apply (ArmKitL.dsl_hget_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 K_FD D1 L1 P1)|].
        intros w d2 [M2 _]. eapply resQ_stQv; [apply ret_Q|]. exact (wk_MPL_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)).
      - eapply bind_stQv; [apply (ArmKitL.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 16 D1 L1 P1)|].
        intros c d2 [_ M2]. cbv zeta. eapply resQ_stQv; [apply ret_Q|]. exact (wk_MPL_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)).
      - eapply resQ_stQv; [apply ret_Q|]. exact M1.
      - eapply bind_stQv; [apply (ArmKitL.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 (Z.to_N SysState.NFD) D1 L1 P1)|].
        intros c d2 [_ M2]. eapply resQ_stQv; [apply ret_Q|]. exact (wk_MPL_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)). }
    intros fdo d2 M2. pose proof M2 as (D2 & L2 & F2). pose proof (ArmKitL.MPL_pc _ _ _ _ M2) as P2.
    destruct fdo as [fd|]; [| apply (ArmKitL.ret_rc_mf libinvS X 0 19 d d2); [exact M2| lia| cbv; split; discriminate]].
    eapply bind_stQv; [apply (gz_modeD_mfvL X d2 D2 L2 P2)|].
    intros [mode rw] d3 [M3 Hrw]. cbn [snd] in Hrw.
    pose proof (wk_MPL_join 0 0 d d2 d3 M2 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
    pose proof (GzDopenRunO.gzdopen_run_o ZHooksD.G0 fd mode) as RUNL.
    pose proof (lift_at_nowf _ _ ZHooksD.G0 _ [] _ d3 (GzRunNoWf.gz_runS_of_runL_nowf _ _ _ _ _ _ RUNL)) as LA.
    cbv beta iota.
    eapply (zliftS_new_coreL _ _ X 0 GzDopenRun.GZDOPEN_TICKS d d3 ZHooksD.G0 _ _ M03 ltac:(lia)
              ltac:(unfold GzDopenRun.GZDOPEN_TICKS; lia)
              ltac:(unfold GzDopenRun.GZDOPEN_TICKS; lia) ltac:(unfold GzDopenRun.GZDOPEN_TICKS; lia) Hal LA).
    intros r d4 kept (gh' & Erun) [HN HS] ND M4. unfold znote.
    pose proof M4 as (D4 & L4 & F4). pose proof (ArmKitL.mfL_out_bytes _ _ _ F4) as Ob4. pose proof (ArmKitL.mfL_alloc_n _ _ _ F4) as Ha4.
    eapply (bind_stQ _ _ X _ (MPXL kept (0 + GzDopenRun.GZDOPEN_TICKS + 1) d)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendL.note_XL X kept _ d d4 _ M4);
        unfold GzDopenRun.GZDOPEN_TICKS in *; lia. }
    intros [] d5 M5.
    destruct r as [g|].
    - destruct (HS g eq_refl) as [Ek Hok]. cbn [app] in Ek.
      destruct (dopen_m_shape _ _ _ _ _ _ Erun g eq_refl) as (self & pblk & gm & fd' & st & Eg).
      assert (NDg : List.NoDup (GzStateS.gz_blks g)) by (rewrite <- Ek; exact ND).
      assert (HOI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_gz g))
        by (subst g; exact (oi_opened _ _ _ _ _ _ Hok NDg)).
      assert (H5 : (length (GzStateS.gz_blks g) <= 5)%nat) by (subst g; cbn; lia).
      eapply bind_stQv.
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendL.hput_fileXL GZ X kept _ d d5 K_GZ (ZO_gz g) _ M5);
          [unfold GzDopenRun.GZDOPEN_TICKS; lia| unfold GzDopenRun.GZDOPEN_TICKS; lia| exact H5| reflexivity| exact HOI|
           cbn; rewrite Ek; apply Permutation_refl| cbv; split; discriminate|].
        destruct Hrw as [-> | [-> | ->]]; (vm_compute; split; [discriminate| reflexivity]). }
      intros slot d6 [M6 _].
      apply (ArmKitL.ret_rc_mf libinvS X (0 + GzDopenRun.GZDOPEN_TICKS + 1 + GZCLOSE_TICKS_S) 19 d d6);
        [exact M6| unfold GzDopenRun.GZDOPEN_TICKS; lia|].
      cbv; split; discriminate.
    - assert (Ek : kept = []) by (apply Permutation_nil, Permutation_sym; exact (HN eq_refl)). subst kept.
      apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendL.MPXL_nil _ _ _)) in M5.
      apply (ArmKitL.ret_rc_mf libinvS X (0 + GzDopenRun.GZDOPEN_TICKS + 1) 19 d d5);
        [exact M5| unfold GzDopenRun.GZDOPEN_TICKS; lia| cbv; split; discriminate].
  Qed.
  End Op35_36.
End GzArmsS.

 
 
 
Lemma armPSD_35 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armPSD sc 35.
Proof. intros GZ sc. exact (armPS_35_W _ (ZArmsWalkS.AM0D GZ) GZ sc). Qed.
Lemma armLSD_35 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armLSD sc 35.
Proof. intros GZ sc. exact (armLS_35_W _ (ZArmsWalkS.AM0D GZ) GZ sc). Qed.
Lemma armPSD_36 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armPSD sc 36.
Proof. intros GZ sc. exact (armPS_36_W _ (ZArmsWalkS.AM0D GZ) GZ sc). Qed.
Lemma armLSD_36 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armLSD sc 36.
Proof. intros GZ sc. exact (armLS_36_W _ (ZArmsWalkS.AM0D GZ) GZ sc). Qed.
Lemma armPSD_37 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armPSD sc 37.
Proof. intros GZ sc. exact (armPS_37_W _ (ZArmsWalkS.AM0D GZ) sc). Qed.
Lemma armLSD_37 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armLSD sc 37.
Proof. intros GZ sc. exact (armLS_37_W _ (ZArmsWalkS.AM0D GZ) sc). Qed.
Lemma armPSD_38 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armPSD sc 38.
Proof. intros GZ sc. exact (armPS_38_W _ (ZArmsWalkS.AM0D GZ) sc). Qed.
Lemma armLSD_38 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelSD.armLSD sc 38.
Proof. intros GZ sc. exact (armLS_38_W _ (ZArmsWalkS.AM0D GZ) sc). Qed.
