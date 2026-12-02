(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNI ErrnoNIKit ErrnoNIPrim ZArmsD.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNIKit ErrnoNIPrim ErrnoNID ErrnoNISA ErrnoNIKitSA ErrnoNIPrimSA.
Open Scope Z_scope.

#[local] Abbreviation DSA := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDPA := (DslMonad.MD ModelA.PStateA AsanCtrl.aptr zt zobj).
#[local] Abbreviation md_errno_okA := ErrnoNISA.md_errno_okA.
#[local] Abbreviation md_blindA := ErrnoNIPrimSA.md_blindA.

Lemma md_errno_ok_getA : forall {B : Type} (k : DSA -> MDPA B),
  (forall d e, k (ErrnoNIKitSA.feA e d) = k d) -> (forall d, md_errno_okA (k d)) -> md_errno_okA (DslMonad.bindD DslMonad.getD k).
Proof.
  intros B k Hk Hb. apply ErrnoNIKitSA.md_rel2_get_blindA; [exact Hk|]. intros d.
  eapply ErrnoNIKitSA.md_rel2_monoA with (P := ErrnoNISA.nstA) (RA := eq) (Q := fun _ => ErrnoNISA.nstA);
    [exact (Hb d)| | auto| auto].
  intros d' [_ H]. exact H.
Qed.

Lemma md_errno_ok_tgetA : forall {B : Type} (k : zt -> MDPA B),
  (forall t e, k (zt_set_errno t e) = k t) -> (forall t, md_errno_okA (k t)) ->
  md_errno_okA (DslMonad.bindD (@DslPrimD.tget ModelA.PStateA AsanCtrl.aptr zt zobj) k).
Proof.
  intros B k Hk Hb. change (md_errno_okA (DslMonad.bindD DslMonad.getD (fun d : DSA => k (d_t d)))).
  apply md_errno_ok_getA; [intros d e; exact (Hk (d_t d) e)|]. intros d. apply Hb.
Qed.

Lemma md_rel2_mrep_auxA : forall {A : Type} (P : DSA -> Prop) (f : N -> MDPA A),
  (forall i, ErrnoNISA.md_rel2A eq P (fun _ => P) (f i) (f i)) ->
  forall k i acc, ErrnoNISA.md_rel2A eq P (fun _ => P) (DslPrimD.mrep_aux k i f acc) (DslPrimD.mrep_aux k i f acc).
Proof.
  intros A P f Hf k. induction k as [|k IH]; intros i acc; cbn [DslPrimD.mrep_aux].
  - apply ErrnoNIKitSA.md_rel2_retA; auto.
  - eapply ErrnoNIKitSA.md_rel2_bindA; [exact (Hf i)|]. intros a b <-. apply IH.
Qed.

Lemma md_rel2_mrepA : forall {A : Type} (P : DSA -> Prop) (f : N -> MDPA A) (n : N),
  (forall i, ErrnoNISA.md_rel2A eq P (fun _ => P) (f i) (f i)) ->
  ErrnoNISA.md_rel2A eq P (fun _ => P) (DslPrimD.mrep n f) (DslPrimD.mrep n f).
Proof. intros A P f n Hf. exact (md_rel2_mrep_auxA P f Hf (N.to_nat n) 0%N []). Qed.

Lemma md_blind_mrepA : forall {A : Type} (f : N -> MDPA A) (n : N), (forall i, md_blindA (f i)) -> md_blindA (DslPrimD.mrep n f).
Proof. intros A f n Hf P HP. apply md_rel2_mrepA. intros i. exact (Hf i P HP). Qed.

Lemma md_errno_ok_mrepA : forall {A : Type} (f : N -> MDPA A) (n : N),
  (forall i, md_errno_okA (f i)) -> md_errno_okA (DslPrimD.mrep n f).
Proof. intros A f n Hf. exact (md_rel2_mrepA ErrnoNISA.nstA f n Hf). Qed.

Lemma nst_allemptyA : forall d : DSA, (forall i, nthN i (d_h d) h_empty = h_empty) -> ErrnoNISA.nstA d.
Proof. intros d H (i & g & Hg & _). rewrite H in Hg. cbn in Hg. discriminate Hg. Qed.

Lemma frame_hdr_blindA : md_blindA (@DslRunD.frame_hdrD ModelA.PStateA AsanCtrl.aptr zt zobj).
Proof.
  unfold DslRunD.frame_hdrD. apply ErrnoNIPrimSA.md_blind_pureA. split.
  - intros d e. cbv beta.
    change (DslRunD.hdrZ (d_prog (ErrnoNIKitSA.feA e d)) (d_pc (ErrnoNIKitSA.feA e d))) with (DslRunD.hdrZ (d_prog d) (d_pc d)).
    destruct (DslRunD.hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe']. reflexivity.
  - intros d. cbv beta. destruct (DslRunD.hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe']. split; reflexivity.
Qed.

Lemma account_blindA : forall opn r, md_blindA (@DslRunD.accountD ModelA.PStateA AsanCtrl.aptr zt zobj opn r).
Proof.
  intros opn r. unfold DslRunD.accountD. apply ErrnoNIPrimSA.md_blind_modifyA. cbv zeta.
  split; [intros d e; destruct (DslRunD.norm_rc r =? DSL_OK); [reflexivity|];
                      destruct (DslRunD.norm_rc r =? DSL_LIBERR); reflexivity
         | intros d; destruct (DslRunD.norm_rc r =? DSL_OK); [split; reflexivity|];
                     destruct (DslRunD.norm_rc r =? DSL_LIBERR); split; reflexivity].
Qed.

Lemma free_blocks_blindA : forall (dfree : AsanCtrl.aptr -> Monad.M ModelA.PStateA unit) bs,
  md_blindA (@DslRunD.free_blocksD ModelA.PStateA AsanCtrl.aptr zt zobj dfree bs).
Proof.
  intros dfree bs. induction bs as [|[p n] bs IH]; cbn [DslRunD.free_blocksD]; [apply ErrnoNIPrimSA.md_blind_retA|].
  apply ErrnoNIPrimSA.md_blind_bindA; [apply ErrnoNIPrimSA.md_blind_liftPA| intros _; exact IH].
Qed.

Ltac difA := first [ match goal with |- context [if ?c then _ else _] => destruct c end
                  | match goal with |- context [match ?x with _ => _ end] => destruct x end ].

Ltac bl1A :=
  cbv beta;
  lazymatch goal with
  | |- md_blindA (DslMonad.bindD DslMonad.getD _) =>
      apply ErrnoNIPrimSA.md_blind_getA; [intros ? ?; reflexivity| intros ?]
  | |- md_blindA (DslMonad.bindD DslPrimD.tget _) =>
      apply ErrnoNIPrimSA.md_blind_tgetA; [intros ? ?; reflexivity| intros ?]
  | |- md_blindA (DslMonad.bindD _ _) => apply ErrnoNIPrimSA.md_blind_bindA; [| intros ?]
  | |- md_blindA (DslPrimD.ret _) => apply ErrnoNIPrimSA.md_blind_retA
  | |- md_blindA (DslMonad.retD _) => apply ErrnoNIPrimSA.md_blind_retA
  | |- md_blindA (DslPrimD.modify _) =>
      apply ErrnoNIPrimSA.md_blind_modifyA; split; [intros ? ?; reflexivity| intros ?; split; reflexivity]
  | |- md_blindA (DslMonad.modifyD _) =>
      apply ErrnoNIPrimSA.md_blind_modifyA; split; [intros ? ?; reflexivity| intros ?; split; reflexivity]
  | |- md_blindA (DslMonad.liftP _) => apply ErrnoNIPrimSA.md_blind_liftPA
  | |- md_blindA DslMonad.unrD => apply ErrnoNIPrimSA.md_blind_unrA
  | |- md_blindA (DslPrimD.mrep _ _) => apply md_blind_mrepA; intros ?
  | |- md_blindA DslPrimD.dsl_u8 => apply ErrnoNIPrimSA.md_blind_u8A
  | |- md_blindA DslPrimD.dsl_u16 => apply ErrnoNIPrimSA.md_blind_u16A
  | |- md_blindA DslPrimD.dsl_u32 => apply ErrnoNIPrimSA.md_blind_u32A
  | |- md_blindA DslPrimD.dsl_u64 => apply ErrnoNIPrimSA.md_blind_u64A
  | |- md_blindA DslPrimD.dsl_flag => apply ErrnoNIPrimSA.md_blind_flagA
  | |- md_blindA (DslPrimD.dsl_choice _) => apply ErrnoNIPrimSA.md_blind_choiceA
  | |- md_blindA (DslPrimD.dsl_bounded _ _) => apply ErrnoNIPrimSA.md_blind_boundedA
  | |- md_blindA (DslPrimD.dsl_take _ _) => apply ErrnoNIPrimSA.md_blind_takeA
  | |- md_blindA DslPrimD.fr_avail => apply ErrnoNIPrimSA.md_blind_fr_availA
  | |- md_blindA DslPrimD.get_cfg => apply ErrnoNIPrimSA.md_blind_get_cfgA
  | |- md_blindA DslPrimD.dsl_rand => apply ErrnoNIPrimSA.md_blind_randA
  | |- md_blindA (DslPrimD.dsl_fill _) => apply ErrnoNIPrimSA.md_blind_fillA
  | |- md_blindA DslPrimD.get_handles => apply ErrnoNIPrimSA.md_blind_get_handlesA
  | |- md_blindA (DslPrimD.handle_at _) => apply ErrnoNIPrimSA.md_blind_handle_atA
  | |- md_blindA DslPrimD.get_live => apply ErrnoNIPrimSA.md_blind_get_liveA
  | |- md_blindA (DslPrimD.dsl_fold _) => apply ErrnoNIPrimSA.md_blind_foldA
  | |- md_blindA (DslPrimD.dsl_zalloc _ _ _) => apply ErrnoNIPrimSA.md_blind_zallocA
  | |- md_blindA (DslPrimD.dsl_dup _ _ _ _) => apply ErrnoNIPrimSA.md_blind_dupA
  | |- md_blindA (DslPrimD.dsl_cstr _ _ _) => apply ErrnoNIPrimSA.md_blind_cstrA
  | |- md_blindA (DslPrimD.dsl_buf _ _ _) => apply ErrnoNIPrimSA.md_blind_bufA
  | |- md_blindA (DslPrimD.emitD _ _ _) => apply ErrnoNIPrimSA.md_blind_emitA
  | |- md_blindA (DslPrimD.dsl_vnote_v _ _ _ _ _) => apply ErrnoNIPrimSA.md_blind_vnote_vA
  | |- md_blindA (DslPrimD.dsl_note _ _ _ _) => apply ErrnoNIPrimSA.md_blind_noteA
  | |- md_blindA (DslPrimD.dsl_vnote _ _ _ _) => apply ErrnoNIPrimSA.md_blind_vnoteA
  | |- md_blindA (DslPrimD.dsl_report _ _ _ _ _ _) => apply ErrnoNIPrimSA.md_blind_reportA
  | |- md_blindA (DslPrimD.emit_raw _ _ _) => apply ErrnoNIPrimSA.md_blind_emit_rawA
  | |- md_blindA (DslPrimD.dsl_hget _ _) => apply ErrnoNIPrimSA.md_blind_hget_rawA
  | |- md_blindA (DslZlibDS.znote _ _ _) => apply ErrnoNIPrimSA.md_blind_znoteA
  | |- md_blindA (DslZlibDS.zreport _ _ _ _ _) => apply ErrnoNIPrimSA.md_blind_zreportA
  | |- md_blindA DslRunD.frame_hdrD => apply frame_hdr_blindA
  | |- md_blindA (DslRunD.accountD _ _) => apply account_blindA
  | |- md_blindA (DslRunD.free_blocksD _ _) => apply free_blocks_blindA
  | |- md_blindA DslRunD.chk_enter => unfold DslRunD.chk_enter
  | |- md_blindA DslRunD.chk_fail => unfold DslRunD.chk_fail
  | |- md_blindA DslRunD.unreached_stepD => unfold DslRunD.unreached_stepD
  | |- md_blindA (DslRunD.snap_slotD _ _ _ _) => unfold DslRunD.snap_slotD
  | |- md_blindA (DslRunD.dsl_snapD _ _ _) => unfold DslRunD.dsl_snapD
  | |- md_blindA (DslRunD.vop_checkD _ _ _ _) => unfold DslRunD.vop_checkD
  | |- md_blindA (DslRunD.dsl_vopD _ _ _) => unfold DslRunD.dsl_vopD
  | |- md_blindA (DslRunD.summaryD _ _ _ _) => unfold DslRunD.summaryD
  | |- md_blindA (DslRunD.arena_releaseD _) => unfold DslRunD.arena_releaseD
  | |- md_blindA (DslRunD.dtD_serialize _ _ _ _) =>
      match goal with H : forall _ _ _, md_blindA (DslRunD.dtD_serialize _ _ _ _) |- _ => apply H end
  | |- md_blindA (if _ then _ else _) => difA
  | |- md_blindA (match _ with _ => _ end) => difA
  | |- md_blindA (let _ := _ in _) => cbv zeta
  end.

Ltac blA := repeat bl1A.

Lemma unreached_loop_blindA : forall fuel n, md_blindA (@DslRunD.unreached_loopD ModelA.PStateA AsanCtrl.aptr zt zobj fuel n).
Proof.
  intros fuel. induction fuel as [|f IH]; intros n; cbn [DslRunD.unreached_loopD]; blA; apply IH.
Qed.

Ltac eo1A :=
  cbv beta;
  lazymatch goal with
  | |- md_errno_okA (DslMonad.bindD DslMonad.getD _) => apply md_errno_ok_getA; [intros ? ?; reflexivity| intros ?]
  | |- md_errno_okA (DslMonad.bindD DslPrimD.tget _) => apply md_errno_ok_tgetA; [intros ? ?; reflexivity| intros ?]
  | |- md_errno_okA (DslMonad.bindD _ _) => apply ErrnoNIKitSA.md_errno_ok_bindA; [| intros ?]
  | |- md_errno_okA (DslPrimD.mrep _ _) => apply md_errno_ok_mrepA; intros ?
  | |- md_errno_okA (DslPrimD.dsl_hclear _ _) => apply ErrnoNIPrimSA.md_errno_ok_hclearA; assumption
  | |- md_errno_okA (if _ then _ else _) => difA
  | |- md_errno_okA (match _ with _ => _ end) => difA
  | |- md_errno_okA (let _ := _ in _) => cbv zeta
  | |- md_errno_okA _ => apply ErrnoNIPrimSA.md_blind_errno_okA; solve [blA]
  end.

Ltac eoA := repeat eo1A.

Section VMok.
  Variable dfree : AsanCtrl.aptr -> Monad.M ModelA.PStateA unit.
  Variables (get_so : ModelA.PStateA -> stdout_st) (set_so : stdout_st -> ModelA.PStateA -> ModelA.PStateA).
  Variable tgt : DslRunD.DslTargetD ModelA.PStateA AsanCtrl.aptr zt zobj.
  Hypothesis OPS : DslRunD.dtD_ops tgt <> 0%N.
  Hypothesis STEP : forall op, (op < DslRunD.dtD_ops tgt)%N -> md_errno_okA (DslRunD.dtD_step tgt op).
  Hypothesis BEGIN : md_errno_okA (DslRunD.dtD_begin tgt).
  Hypothesis END_ : md_errno_okA (DslRunD.dtD_end tgt).
  Hypothesis KILL : ErrnoNIPrimSA.kokA (DslRunD.dtD_kill tgt).
  Hypothesis SER : forall k p n, md_blindA (DslRunD.dtD_serialize tgt k p n).

  Lemma vop_blindA : md_blindA (DslRunD.dsl_vopD get_so set_so tgt).
  Proof. blA. Qed.

  Lemma unreached_blindA : md_blindA (DslRunD.dsl_unreachedD get_so set_so tgt).
  Proof. unfold DslRunD.dsl_unreachedD. blA; apply unreached_loop_blindA. Qed.

  Lemma frame_iter_okA : md_errno_okA (DslRunD.frame_iterD get_so set_so tgt).
  Proof.
    unfold DslRunD.frame_iterD.
    apply ErrnoNIKitSA.md_errno_ok_bindA; [apply ErrnoNIPrimSA.md_blind_errno_okA, frame_hdr_blindA|]. intros raw.
    apply ErrnoNIKitSA.md_errno_ok_bindA; [apply ErrnoNIPrimSA.md_blind_errno_okA; blA|]. intros _.
    apply ErrnoNIKitSA.md_errno_ok_bindA; [| intros _; apply ErrnoNIPrimSA.md_blind_errno_okA; blA].
    difA; [apply ErrnoNIPrimSA.md_blind_errno_okA, vop_blindA|].
    apply ErrnoNIKitSA.md_errno_ok_bindA; [apply ErrnoNIPrimSA.md_blind_errno_okA; blA|]. intros _. cbv zeta.
    apply ErrnoNIKitSA.md_errno_ok_bindA; [apply STEP; apply N.mod_lt; exact OPS|].
    intros r. apply ErrnoNIPrimSA.md_blind_errno_okA, account_blindA.
  Qed.

  Lemma run_frames_okA : forall fuel, md_errno_okA (DslRunD.run_framesD get_so set_so tgt fuel).
  Proof.
    intros fuel. induction fuel as [|f IH]; cbn [DslRunD.run_framesD];
      (apply md_errno_ok_getA; [intros d e; reflexivity|]); intros d; cbv beta; destruct (DslRunD.loop_live d).
    - apply ErrnoNIPrimSA.md_blind_errno_okA, ErrnoNIPrimSA.md_blind_unrA.
    - apply ErrnoNIPrimSA.md_blind_errno_okA, ErrnoNIPrimSA.md_blind_retA.
    - apply ErrnoNIKitSA.md_errno_ok_bindA; [exact frame_iter_okA| intros _; exact IH].
    - apply ErrnoNIPrimSA.md_blind_errno_okA, ErrnoNIPrimSA.md_blind_retA.
  Qed.

  Lemma clear_kind_okA : forall k, md_errno_okA (DslRunD.clear_kindD tgt k).
  Proof. intros k. unfold DslRunD.clear_kindD. eoA. Qed.

  Lemma clear_kinds_desc_okA : forall k, md_errno_okA (DslRunD.clear_kinds_descD tgt k).
  Proof.
    intros k. induction k as [|k IH]; cbn [DslRunD.clear_kinds_descD];
      [apply ErrnoNIPrimSA.md_blind_errno_okA, ErrnoNIPrimSA.md_blind_retA|].
    apply ErrnoNIKitSA.md_errno_ok_bindA; [apply clear_kind_okA| intros _; exact IH].
  Qed.

  Lemma teardown_okA : md_errno_okA (DslRunD.teardownD tgt).
  Proof.
    unfold DslRunD.teardownD. cbv zeta.
    apply ErrnoNIKitSA.md_errno_ok_bindA; [apply clear_kinds_desc_okA| intros _]. eoA.
  Qed.

  Lemma nst_freshA : forall cfg pl reps terse sm out sc an ac blA t,
    ErrnoNISA.nstA (DslRunD.fresh_dstate tgt cfg pl reps terse sm out sc an ac blA t).
  Proof. intros. apply nst_allemptyA. intros i. exact (ErrnoNID.nthN_repeatN h_empty _ i). Qed.

  Lemma rinit_okA : forall cfg pl reps terse sm, md_errno_okA (DslRunD.rinitD tgt cfg pl reps terse sm).
  Proof.
    intros cfg pl reps terse sm. unfold md_errno_okA, ErrnoNISA.md_errno_okA, DslRunD.rinitD.
    eapply ErrnoNIKitSA.md_rel2_bindA; [apply ErrnoNIKitSA.md_rel2_getA|]. intros a b Hab.
    eapply ErrnoNIKitSA.md_rel2_bindA with (RA := eq) (Q := fun _ => ErrnoNISA.nstA).
    - apply ErrnoNIKitSA.md_rel2_putA; [| right; apply nst_freshA].
      apply ErrnoNIKitSA.derr_invA in Hab. set (e := zt_errno (d_t b)) in Hab. clearbody e. subst b. reflexivity.
    - intros [] [] _. exact BEGIN.
  Qed.

  Lemma rbody_okA : forall rep, md_errno_okA (DslRunD.rbodyD dfree get_so set_so tgt rep).
  Proof.
    intros rep. unfold DslRunD.rbodyD.
    apply md_errno_ok_getA; [intros d e; reflexivity|]. intros d. cbv beta.
    apply ErrnoNIKitSA.md_errno_ok_bindA; [apply run_frames_okA| intros _].
    apply ErrnoNIKitSA.md_errno_ok_bindA; [apply ErrnoNIPrimSA.md_blind_errno_okA, unreached_blindA| intros _].
    apply ErrnoNIKitSA.md_errno_ok_bindA; [apply teardown_okA| intros _].
    apply ErrnoNIKitSA.md_errno_ok_bindA; [exact END_| intros _].
    apply ErrnoNIKitSA.md_errno_ok_bindA; [apply ErrnoNIPrimSA.md_blind_errno_okA; blA| intros _].
    apply ErrnoNIKitSA.md_errno_ok_bindA; [apply ErrnoNIPrimSA.md_blind_errno_okA; blA| intros _].
    apply ErrnoNIPrimSA.md_blind_errno_okA; blA.
  Qed.

  Lemma run_repeats_okA : forall k rep cfg pl reps terse sm status af,
    md_errno_okA (DslRunD.run_repeatsD dfree get_so set_so tgt k rep cfg pl reps terse sm status af).
  Proof.
    intros k. induction k as [|k IH]; intros rep cfg pl reps terse sm status af; cbn [DslRunD.run_repeatsD].
    - apply ErrnoNIPrimSA.md_blind_errno_okA, ErrnoNIPrimSA.md_blind_retA.
    - apply ErrnoNIKitSA.md_errno_ok_bindA; [apply rinit_okA| intros _].
      apply ErrnoNIKitSA.md_errno_ok_bindA; [apply rbody_okA| intros [failed saw]]. apply IH.
  Qed.
End VMok.

Section ZlibA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstep : N -> MDPA Z.
  Variables (zkill_def : zstrm -> deflate_state -> MDPA unit) (zkill_inf : zstrm -> inflate_state -> MDPA unit)
            (zkill_gz : GzStateS.gzst -> MDPA unit).
  Variables (zd : zt -> Z -> zstrm -> deflate_state -> list Z) (zi : zt -> Z -> zstrm -> inflate_state -> list Z)
            (zg : zt -> Z -> GzStateS.gzst -> list Z) (zf : zt -> Z -> list Z).
  Hypothesis Hd : forall t e n z ds, zd (zt_set_errno t e) n z ds = zd t n z ds.
  Hypothesis Hi : forall t e n z st, zi (zt_set_errno t e) n z st = zi t n z st.
  Hypothesis Hg : forall t e n g, zg (zt_set_errno t e) n g = zg t n g.
  Hypothesis Hf : forall t e n, zf (zt_set_errno t e) n = zf t n.
  Hypothesis HS : forall k, (k < 59)%N -> k <> 27%N -> md_errno_okA (zstep k).
  Hypothesis HKD : forall z ds, md_errno_okA (zkill_def z ds).
  Hypothesis HKI : forall z st, md_errno_okA (zkill_inf z st).
  Hypothesis HKG : forall g, md_errno_okA (zkill_gz g).

  #[local] Abbreviation KILLA := (@DslZlibDS.z_killS ModelA.PStateA AsanCtrl.aptr zkill_def zkill_inf zkill_gz).
  #[local] Abbreviation TGTA e0 := (@DslZlibDS.zlib_targetS_e ModelA.PStateA AsanCtrl.aptr (ModelA.amallocD RESV)
                                     ModelA.psa_so ModelA.set_so_psa zstep zkill_def zkill_inf zkill_gz zd zi zg zf e0).

   
  Lemma killA_ok : ErrnoNIPrimSA.kokA KILLA.
  Proof.
    intros k p n. unfold DslZlibDS.z_killS. destruct p as [o|]; [destruct o|]; cbv beta iota;
      first [ apply HKD | apply HKI | apply HKG | (apply ErrnoNIKitSA.md_rel2_retA; auto) ].
  Qed.

  Lemma hput_bytes_okA : forall L kind bs n,
    md_errno_okA (@DslPrimD.dsl_hput ModelA.PStateA AsanCtrl.aptr zt zobj L KILLA kind (Some (obj_of_kind kind bs)) n).
  Proof.
    intros L kind bs n. unfold ErrnoNISA.md_errno_okA.
    eapply ErrnoNIKitSA.md_rel2_monoA; [exact (ErrnoNIPrimSA.md_rel2_hputA L KILLA kind _ n killA_ok)| | auto| auto].
    intros d H. split; [exact H|]. intros g E. unfold obj_of_kind in E. destruct (kind =? K_ZBUF); discriminate E.
  Qed.

  Lemma mutate_okA :
    md_errno_okA (@DslZlibDS.op_mutateS ModelA.PStateA AsanCtrl.aptr (ModelA.amallocD RESV) ModelA.psa_so ModelA.set_so_psa
                                        zkill_def zkill_inf zkill_gz).
  Proof. unfold DslZlibDS.op_mutateS. eoA; apply hput_bytes_okA. Qed.

  Lemma serS_blindA : forall k p n,
    md_blindA (@DslZlibDS.z_serS ModelA.PStateA AsanCtrl.aptr ModelA.psa_so ModelA.set_so_psa zd zi zg zf k p n).
  Proof.
    intros k p n. unfold DslZlibDS.z_serS. destruct p as [o|]; [destruct o|]; cbv beta iota;
      (lazymatch goal with
       | |- md_blindA (DslMonad.bindD _ _) =>
           apply ErrnoNIPrimSA.md_blind_tgetA; [intros t e; cbv beta; rewrite ?Hd, ?Hi, ?Hg, ?Hf; reflexivity|
                                              intros t; apply ErrnoNIPrimSA.md_blind_retA]
       | |- _ => apply ErrnoNIPrimSA.md_blind_retA
       end).
  Qed.

  Lemma beginS_blindA : md_blindA (@DslZlibDS.z_beginS ModelA.PStateA AsanCtrl.aptr (ModelA.amallocD RESV)).
  Proof.
    unfold DslZlibDS.z_beginS.
    apply ErrnoNIPrimSA.md_blind_bindA; [apply ErrnoNIPrimSA.md_blind_zallocA| intros a].
    apply ErrnoNIPrimSA.md_blind_bindA; [apply ErrnoNIPrimSA.md_blind_zallocA| intros b].
    apply ErrnoNIPrimSA.md_blind_bindA; [apply ErrnoNIPrimSA.md_blind_zallocA| intros c].
    apply ErrnoNIPrimSA.md_blind_bindA; [apply ErrnoNIPrimSA.md_blind_zallocA| intros w].
    apply ErrnoNIPrimSA.md_blind_tupdateA; intros; reflexivity.
  Qed.

  Lemma endS_blindA : md_blindA (@DslZlibDS.z_endS ModelA.PStateA AsanCtrl.aptr).
  Proof. unfold DslZlibDS.z_endS. apply ErrnoNIPrimSA.md_blind_tupdateA; intros; reflexivity. Qed.

  Lemma stepS_okA : forall op, (op < 59)%N ->
    md_errno_okA (@DslZlibDS.z_stepS ModelA.PStateA AsanCtrl.aptr (ModelA.amallocD RESV) ModelA.psa_so ModelA.set_so_psa zstep
                                     zkill_def zkill_inf zkill_gz op).
  Proof.
    intros op Hop. unfold DslZlibDS.z_stepS.
    destruct (op =? 27)%N eqn:E27; [exact mutate_okA|]. apply N.eqb_neq in E27.
    destruct (28 <=? op)%N; [| exact (HS op Hop E27)].
    apply md_errno_ok_tgetA; [intros t e; reflexivity|]. intros t. cbv beta zeta.
    destruct (SysState.FILE_MAX <? SysState.sysm_file_size (zt_sys t)); [| exact (HS op Hop E27)].
    apply ErrnoNIPrimSA.md_blind_errno_okA. blA.
  Qed.

  Lemma run_repeats_zlibA : forall e0 k rep cfg pl reps terse sm status af,
    md_errno_okA (@DslRunD.run_repeatsD ModelA.PStateA AsanCtrl.aptr zt zobj ModelA.afreeD ModelA.psa_so ModelA.set_so_psa
                                        (TGTA e0) k rep cfg pl reps terse sm status af).
  Proof.
    intros e0. apply run_repeats_okA.
    all: first [ exact killA_ok
               | exact serS_blindA
               | exact (ErrnoNIPrimSA.md_blind_errno_okA _ beginS_blindA)
               | exact (ErrnoNIPrimSA.md_blind_errno_okA _ endS_blindA)
               | (intros op Hop; exact (stepS_okA op Hop))
               | (cbn; discriminate) ].
  Qed.

   
  Lemma loop_sameA : forall e0 e0',
    @DslRunD.run_repeatsD ModelA.PStateA AsanCtrl.aptr zt zobj ModelA.afreeD ModelA.psa_so ModelA.set_so_psa (TGTA e0)
    = @DslRunD.run_repeatsD ModelA.PStateA AsanCtrl.aptr zt zobj ModelA.afreeD ModelA.psa_so ModelA.set_so_psa (TGTA e0').
  Proof. intros e0 e0'. reflexivity. Qed.

  Lemma init_derrA : forall e0 e0' bitmap cfg pl,
    ErrnoNISA.derrA (DslRunD.init_dstate (TGTA e0) bitmap cfg pl) (DslRunD.init_dstate (TGTA e0') bitmap cfg pl).
  Proof. intros. reflexivity. Qed.

  Lemma init_nstA : forall e0 bitmap cfg pl, ErrnoNISA.nstA (DslRunD.init_dstate (TGTA e0) bitmap cfg pl).
  Proof. intros. apply nst_allemptyA. intros i. exact (ErrnoNID.nthN_repeatN h_empty _ i). Qed.

   
  Lemma errno_ni_coreA : forall (e0 e0' bitmap : Z) (config payload : list Z) (s : ModelA.PStateA),
    ErrnoNI.teq (DslZlibDSA.runD_zlibSA_e RESV zstep zkill_def zkill_inf zkill_gz zd zi zg zf e0 bitmap config payload s)
                (DslZlibDSA.runD_zlibSA_e RESV zstep zkill_def zkill_inf zkill_gz zd zi zg zf e0' bitmap config payload s).
  Proof.
    intros e0 e0' bitmap config payload s.
    unfold DslZlibDSA.runD_zlibSA_e, DslZlibDS.runD_zlibS_e, DslRunD.target_runD. cbv zeta.
    rewrite (loop_sameA e0' e0).
    unfold Monad.mbind. apply ErrnoNIKit.teqR_eq_teq.
    eapply ErrnoNIKit.teqR_mono with (P := ErrnoNIKit.excR eq);
      [| intros [|a] [|b] E; cbn in E; first [reflexivity| contradiction| (subst; reflexivity)]].
    eapply ErrnoNIKit.teqR_ebind;
      [exact (run_repeats_zlibA e0 _ _ _ _ _ _ _ _ _ _ _ s
                (init_derrA e0 e0' bitmap config payload)
                (or_intror (init_nstA e0 bitmap config payload)))|].
    intros [[st d] s1] [[st' d'] s2] (E1 & E2 & E3 & _). cbn in E1, E2, E3 |- *. subst st' s2.
    apply ErrnoNIKitSA.derr_invA in E3. rewrite E3. constructor. reflexivity.
  Qed.
End ZlibA.

 
 
 
Theorem runD_errno_ni_of_stepsA {rc : runConstT} (RESV : list (Z * Z)) : @ErrnoNISA.runD_errno_ni_of_stepsA_stmt rc RESV.
Proof.
  intros zstep zkd zki zkg HS HKD HKI HKG zd zi zg zf Hd Hi Hg Hf e0 e0' bitmap config payload s.
  apply errno_ni_coreA; assumption.
Qed.
