(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzErrorS StrError GzRunS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
 

 
Definition gz_runS_nowf {A : Type} (n j : Z) (garb : Z -> Z -> Z)
    (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (own : list N) (R : A -> list N -> Prop) : Prop :=
  forall gh, ZHooksS.gs_log gh = [] ->
    exists a gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh')
      /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh
      /\ GzRunS.gz_events_ok (ZHooksS.gs_tick gh) own [] (rev (ZHooksS.gs_log gh'))
      /\ ZHooksS.gs_tick gh' = ZLiftFacts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gh')) (ZHooksS.gs_tick gh)
      /\ Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh')) <= n
      /\ Forall ZLiftFacts.req_okT (ZHooksS.gs_log gh')
      /\ GzRunS.gz_peak 0 (rev (ZHooksS.gs_log gh')) <= j
      /\ R a (GzRunS.gz_kept own (rev (ZHooksS.gs_log gh'))).

 
Definition gz_runL_nowf {A : Type} (n j : Z) (garb : Z -> Z -> Z) (m : GH -> SMG A) (own : list N)
    (R : A -> list N -> Prop) : Prop :=
  forall gh,
    exists a gh' es, m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh')
      /\ ZHooksS.gs_log gh' = rev es ++ ZHooksS.gs_log gh
      /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh
      /\ GzRunS.gz_events_ok (ZHooksS.gs_tick gh) own [] es
      /\ ZHooksS.gs_tick gh' = GzRunFacts.gz_tick_end (ZHooksS.gs_tick gh) es
      /\ Z.of_nat (GzRunS.gz_ntick es) <= n
      /\ Forall ZLiftFacts.req_okT es
      /\ GzRunS.gz_peak 0 es <= j
      /\ R a (GzRunS.gz_kept own es).

 
Definition gz_runLd_nowf {A : Type} (n : A -> Z) (j : Z) (garb : Z -> Z -> Z) (m : GH -> SMG A) (own : list N)
    (R : A -> list N -> Prop) : Prop :=
  forall gh,
    exists a gh' es, m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh')
      /\ ZHooksS.gs_log gh' = rev es ++ ZHooksS.gs_log gh
      /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh
      /\ GzRunS.gz_events_ok (ZHooksS.gs_tick gh) own [] es
      /\ ZHooksS.gs_tick gh' = GzRunFacts.gz_tick_end (ZHooksS.gs_tick gh) es
      /\ Z.of_nat (GzRunS.gz_ntick es) <= n a
      /\ Forall ZLiftFacts.req_okT es
      /\ GzRunS.gz_peak 0 es <= j
      /\ R a (GzRunS.gz_kept own es).

 
 

 
Lemma gz_runS_of_runL_nowf : forall {A} n j garb (m : GH -> SMG A) own R,
  gz_runL_nowf n j garb m own R -> gz_runS_nowf n j garb m own R.
Proof.
  intros A n j garb m own R H gh L0.
  destruct (H gh) as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & HR).
  rewrite L0, app_nil_r in L. exists a, gh'. rewrite L, rev_involutive.
  split; [exact E|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
  split; [rewrite T; unfold GzRunFacts.gz_tick_end; rewrite GzRunFacts.gz_ntick_rev; reflexivity|].
  split; [rewrite GzRunFacts.gz_ntick_rev; exact K|]. split; [apply Forall_rev; exact Q|].
  split; [exact P|]. exact HR.
Qed.

 
Lemma gz_runL_ret_nowf : forall {A} n j garb (a : A) own R, 0 <= n -> 0 <= j -> R a own ->
  gz_runL_nowf n j garb (fun _ => ZIface.sret a) own R.
Proof.
  intros A n j garb a own R N0 J0 HR gh. exists a, gh, [].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact I|]. split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|].
  split; [cbn; lia|]. exact HR.
Qed.

 
Lemma gz_runL_weaken_nowf : forall {A} n j n' j' garb (m : GH -> SMG A) own R R',
  n <= n' -> j <= j' -> (forall a kept, R a kept -> R' a kept) ->
  gz_runL_nowf n j garb m own R -> gz_runL_nowf n' j' garb m own R'.
Proof.
  intros A n j n' j' garb m own R R' Hn Hj HR H gh.
  destruct (H gh) as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & R0).
  exists a, gh', es. repeat (split; [eassumption|]). split; [lia|]. split; [exact Q|]. split; [lia|].
  exact (HR _ _ R0).
Qed.

 
Lemma gz_runL_bind_nowf : forall {A B} n1 j1 n2 j2 garb (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  0 <= j2 ->
  gz_runL_nowf n1 j1 garb m own R1 ->
  (forall a kept, R1 a kept -> gz_runL_nowf n2 j2 garb (k a) kept R) ->
  gz_runL_nowf (n1 + n2) (j1 + j2) garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B n1 j1 n2 j2 garb m k own R1 R J2 H1 H2 gh.
  destruct (H1 gh) as (a & gh1 & es1 & E1 & L1 & S1 & C1 & EV1 & T1 & N1 & Q1 & P1 & HR1).
  destruct (H2 a _ HR1 gh1) as (b & gh2 & es2 & E2 & L2 & S2 & C2 & EV2 & T2 & N2 & Q2 & P2 & HR2).
  exists b, gh2, (es1 ++ es2).
  split; [unfold ZIface.sbind; rewrite E1; cbn [Prog.mbind fst snd]; exact E2|].
  split; [rewrite L2, L1, rev_app_distr, app_assoc; reflexivity|].
  split; [rewrite S2, S1; reflexivity|]. split; [rewrite C2, C1; reflexivity|].
  split.
  { apply GzRunFacts.gz_events_ok_app. split; [exact EV1|]. rewrite <- T1.
    eapply GzRunFacts.gz_events_ok_mono2; [exact EV2 | | intros x []].
    intros x Hx. destruct (GzRunFacts.gz_kept_incl es1 own x Hx) as [Hx'|Hx']; [left; exact Hx'|].
    right. rewrite app_nil_r. apply in_rev. rewrite rev_involutive. exact Hx'. }
  split; [rewrite T2, T1, GzRunFacts.gz_tick_end_app; reflexivity|].
  split; [rewrite GzRunFacts.gz_ntick_app, Nat2Z.inj_add; lia|].
  split; [apply Forall_app; split; [exact Q1 | exact Q2]|].
  split; [exact (GzRunFacts.gz_peak_app_le es1 es2 j1 j2 P1 P2 J2)|].
  rewrite GzRunS.gz_kept_app. exact HR2.
Qed.

 
Lemma gz_runLd_bind_nowf : forall {A B} (n1 n2 : A -> Z) j1 j2 N garb (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  0 <= j2 -> (forall a, n1 a + n2 a <= N) ->
  gz_runLd_nowf n1 j1 garb m own R1 ->
  (forall a kept, R1 a kept -> gz_runL_nowf (n2 a) j2 garb (k a) kept R) ->
  gz_runL_nowf N (j1 + j2) garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B n1 n2 j1 j2 N garb m k own R1 R J2 HN H1 H2 gh.
  destruct (H1 gh) as (a & gh1 & es1 & E1 & L1 & S1 & C1 & EV1 & T1 & N1 & Q1 & P1 & HR1).
  destruct (H2 a _ HR1 gh1) as (b & gh2 & es2 & E2 & L2 & S2 & C2 & EV2 & T2 & N2 & Q2 & P2 & HR2).
  exists b, gh2, (es1 ++ es2).
  split; [unfold ZIface.sbind; rewrite E1; cbn [Prog.mbind fst snd]; exact E2|].
  split; [rewrite L2, L1, rev_app_distr, app_assoc; reflexivity|].
  split; [rewrite S2, S1; reflexivity|]. split; [rewrite C2, C1; reflexivity|].
  split.
  { apply GzRunFacts.gz_events_ok_app. split; [exact EV1|]. rewrite <- T1.
    eapply GzRunFacts.gz_events_ok_mono2; [exact EV2 | | intros x []].
    intros x Hx. destruct (GzRunFacts.gz_kept_incl es1 own x Hx) as [Hx'|Hx']; [left; exact Hx'|].
    right. rewrite app_nil_r. apply in_rev. rewrite rev_involutive. exact Hx'. }
  split; [rewrite T2, T1, GzRunFacts.gz_tick_end_app; reflexivity|].
  split; [rewrite GzRunFacts.gz_ntick_app, Nat2Z.inj_add; specialize (HN a); lia|].
  split; [apply Forall_app; split; [exact Q1 | exact Q2]|].
  split; [exact (GzRunFacts.gz_peak_app_le es1 es2 j1 j2 P1 P2 J2)|].
  rewrite GzRunS.gz_kept_app. exact HR2.
Qed.

 
Lemma gz_runL_perm_nowf : forall {A} n j garb (m : GH -> SMG A) own own' R,
  Permutation own own' -> (forall a k k', Permutation k k' -> R a k -> R a k') ->
  gz_runL_nowf n j garb m own R -> gz_runL_nowf n j garb m own' R.
Proof.
  intros A n j garb m own own' R P HR H gh.
  destruct (H gh) as (a & gh' & es & E & L & S & C & EV & T & K & Q & Pk & R0).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|].
  split; [eapply GzRunFacts.gz_events_ok_mono2;
          [exact EV | intros b Hb; left; eapply Permutation_in; [exact P | exact Hb] | intros b Hb; exact Hb]|].
  split; [exact T|]. split; [exact K|]. split; [exact Q|]. split; [exact Pk|].
  exact (HR _ _ _ (GzRunFacts.gz_kept_perm es own own' P) R0).
Qed.

 
Lemma gz_runL_free_nowf : forall garb b own R, In b own -> R tt (GzRunS.gz_rem1 b own) ->
  gz_runL_nowf 0 0 garb (fun hk => ZHooksS.gh_free hk b) own R.
Proof.
  intros garb b own R Hb HR gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_free]. unfold ZHooksS.tramp_free.
  eexists _, _, [ZHooksD.ZF b]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [split; [left; exact Hb | exact I]|].
  split; [reflexivity|]. split; [cbn; lia|]. split; [repeat constructor|]. split; [cbn; lia|].
  exact HR.
Qed.

 
Lemma gz_runL_zfree_nowf : forall garb b own R, In b own -> R tt (GzRunS.gz_rem1 b own) ->
  gz_runL_nowf 0 0 garb (fun hk => ZIface.zfree (ZHooksS.gh_z hk) b) own R.
Proof.
  intros garb b own R Hb HR gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_z ZIface.zfree]. unfold ZHooksS.tramp_free.
  eexists _, _, [ZHooksD.ZF b]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [split; [left; exact Hb | exact I]|].
  split; [reflexivity|]. split; [cbn; lia|]. split; [repeat constructor|]. split; [cbn; lia|].
  exact HR.
Qed.

 
Lemma gz_runL_sys_step_nowf : forall {A} garb (f : SysState.sysS -> Z -> A * Z * SysState.sysS) own R,
  (forall a, R a own) ->
  gz_runL_nowf 0 0 garb (fun _ => ZHooksS.sys_step f) own R.
Proof.
  intros A garb f own R HR gh. unfold ZHooksS.sys_step.
  destruct (f (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh)) as [[r e'] s'].
  eexists _, _, []. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|].
  split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|]. split; [cbn; lia|].
  exact (HR _).
Qed.

 
Lemma gz_runL_close_nowf : forall garb fd own R, (forall r, R r own) ->
  gz_runL_nowf 0 0 garb (fun hk => ZHooksS.gh_close hk fd) own R.
Proof.
  intros garb fd own R HR. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_close].
  apply (gz_runL_sys_step_nowf garb (fun s e => SysState.sys_close s e fd) own R). exact HR.
Qed.

 
 

 
Lemma gz_runL_bind00_nowf : forall {A B} garb (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  gz_runL_nowf 0 0 garb m own R1 -> (forall a kept, R1 a kept -> gz_runL_nowf 0 0 garb (k a) kept R) ->
  gz_runL_nowf 0 0 garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof. intros A B garb m k own R1 R H1 H2. exact (gz_runL_bind_nowf 0 0 0 0 garb m k own R1 R (Z.le_refl 0) H1 H2). Qed.

 
Lemma gz_runL_try_free_nowf : forall garb (o : option N) rest,
  gz_runL_nowf 0 0 garb (fun hk => Deflate.try_free (ZHooksS.gh_z hk) o) (gz_oblk o ++ rest)
    (fun _ kept => kept = rest).
Proof.
  intros garb [b|] rest; cbn [Deflate.try_free gz_oblk app].
  - apply gz_runL_zfree_nowf; [left; reflexivity|]. cbn [GzRunS.gz_rem1]. rewrite N.eqb_refl. reflexivity.
  - apply gz_runL_ret_nowf; [lia | lia | reflexivity].
Qed.

 
Lemma gz_runL_bindN_nowf : forall {A B} n1 j1 n2 j2 n j garb (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  n1 + n2 <= n -> j1 + j2 <= j -> 0 <= j2 ->
  gz_runL_nowf n1 j1 garb m own R1 -> (forall a kept, R1 a kept -> gz_runL_nowf n2 j2 garb (k a) kept R) ->
  gz_runL_nowf n j garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B n1 j1 n2 j2 n j garb m k own R1 R Hn Hj J2 H1 H2.
  eapply gz_runL_weaken_nowf; [exact Hn | exact Hj | intros a kp HR; exact HR |].
  exact (gz_runL_bind_nowf n1 j1 n2 j2 garb m k own R1 R J2 H1 H2).
Qed.

 
Lemma end_core_runL_nowf : forall garb (s : DeflateState.deflate_state) ob oh op ow b0 rest,
  DeflateState.ds_pending_buf_blk s = ob -> DeflateState.ds_head_blk s = oh -> DeflateState.ds_prev_blk s = op ->
  DeflateState.ds_window_blk s = ow -> DeflateState.ds_self_blk s = b0 ->
  gz_runL_nowf 0 0 garb (fun hk => Deflate.deflateEnd_core (ZHooksS.gh_z hk) s)
    (gz_oblk ob ++ gz_oblk oh ++ gz_oblk op ++ gz_oblk ow ++ [b0] ++ rest) (fun _ kept => kept = rest).
Proof.
  intros garb s ob oh op ow b0 rest E1 E2 E3 E4 E5. unfold Deflate.deflateEnd_core. cbv zeta.
  rewrite E1, E2, E3, E4, E5.
  eapply gz_runL_bind00_nowf; [apply gz_runL_try_free_nowf|]. intros ? kept E; cbv beta in E; subst kept.
  eapply gz_runL_bind00_nowf; [apply gz_runL_try_free_nowf|]. intros ? kept E; cbv beta in E; subst kept.
  eapply gz_runL_bind00_nowf; [apply gz_runL_try_free_nowf|]. intros ? kept E; cbv beta in E; subst kept.
  eapply gz_runL_bind00_nowf; [apply gz_runL_try_free_nowf|]. intros ? kept E; cbv beta in E; subst kept.
  eapply gz_runL_bind00_nowf.
  - apply (gz_runL_zfree_nowf garb b0 ([b0] ++ rest) (fun _ kept => kept = rest)); [left; reflexivity|].
    cbn [app GzRunS.gz_rem1]. rewrite N.eqb_refl. reflexivity.
  - intros ? kept E; cbv beta in E; subst kept. apply gz_runL_ret_nowf; [lia | lia | reflexivity].
Qed.



Lemma def_end_framed_nowf : forall garb z (ds : DeflateState.deflate_state) extra, Deflate.deflateStateCheck ds = false ->
  gz_runL_nowf 0 0 garb (fun hk => Deflate.deflateEnd_m (ZHooksS.gh_z hk) ds (mkZCall [] 0 z))
    (gz_def_blks ds ++ extra) (fun _ kept => Permutation kept extra).
Proof.
  intros garb z ds extra DSC. unfold Deflate.deflateEnd_m. rewrite DSC. cbv beta iota.
  eapply (gz_runL_bindN_nowf 0 0 0 0) with (R1 := fun _ kept => Permutation kept extra); [lia | lia | lia | |].
  - apply (gz_runL_perm_nowf 0 0 garb _
             (gz_oblk (DeflateState.ds_pending_buf_blk ds) ++ gz_oblk (DeflateState.ds_head_blk ds)
              ++ gz_oblk (DeflateState.ds_prev_blk ds) ++ gz_oblk (DeflateState.ds_window_blk ds)
              ++ [DeflateState.ds_self_blk ds] ++ extra)).
    + unfold gz_def_blks.
      replace (gz_oblk (DeflateState.ds_pending_buf_blk ds) ++ gz_oblk (DeflateState.ds_head_blk ds)
               ++ gz_oblk (DeflateState.ds_prev_blk ds) ++ gz_oblk (DeflateState.ds_window_blk ds)
               ++ [DeflateState.ds_self_blk ds] ++ extra)
        with ((gz_oblk (DeflateState.ds_pending_buf_blk ds) ++ gz_oblk (DeflateState.ds_head_blk ds)
               ++ gz_oblk (DeflateState.ds_prev_blk ds) ++ gz_oblk (DeflateState.ds_window_blk ds)
               ++ [DeflateState.ds_self_blk ds]) ++ extra) by (rewrite <- !app_assoc; reflexivity).
      apply Permutation_app_tail. exact (GzWriteRunPf.perm5 _ _ _ _ [DeflateState.ds_self_blk ds]).
    + intros ? k k' P Hk. exact (perm_trans (Permutation_sym P) Hk).
    + eapply gz_runL_weaken_nowf with (n := 0) (j := 0) (R := fun _ kept => kept = extra);
        [lia | lia | intros ? k E; subst k; apply Permutation_refl |].
      apply end_core_runL_nowf; reflexivity.
  - intros ? kept PK. apply gz_runL_ret_nowf; [lia | lia | exact PK].
Qed.

 
 

 
Definition gz_comp_run_L_stmt_nowf : Prop :=
  forall g flush, GzWriteRun.gz_wokw g -> 0 <= flush <= 5 ->
    gz_runL_nowf 8 8 ZHooksD.G0
      (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush) (gz_blks g) (GzWriteRun.wrel g).

 
Definition gz_comp_run_bufs_stmt_nowf : Prop :=
  forall g flush, GzWriteRun.gz_wokw g -> 0 <= flush <= 5 -> gz_size g <> 0 ->
    gz_runL_nowf 1 1 ZHooksD.G0
      (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush) (gz_blks g) (GzWriteRun.wrel g).

 
Definition gz_zero_run_fine_stmt_nowf : Prop :=
  forall g, GzWriteRun.gz_wokw g -> 0 < gz_skip g ->
    gz_runLd_nowf (fun r => if gz_size (snd r) =? 0 then 7 else 8) 8 ZHooksD.G0
      (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (gz_blks g) (GzWriteRun.wrel g).
