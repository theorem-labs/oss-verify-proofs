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
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation md_errno_ok := ErrnoNIKit.md_errno_ok.
#[local] Abbreviation md_blind := ErrnoNIPrim.md_blind.

 
 
 
Lemma md_errno_ok_get : forall {B : Type} (k : DS -> MDP B),
  (forall d e, k (ErrnoNIKit.fe e d) = k d) -> (forall d, md_errno_ok (k d)) -> md_errno_ok (DslMonad.bindD DslMonad.getD k).
Proof.
  intros B k Hk Hb. apply ErrnoNIKit.md_rel2_get_blind; [exact Hk|]. intros d.
  eapply ErrnoNIKit.md_rel2_mono with (P := ErrnoNIKit.nst) (RA := eq) (Q := fun _ => ErrnoNIKit.nst);
    [exact (Hb d)| | auto| auto].
  intros d' [_ H]. exact H.
Qed.

Lemma md_errno_ok_tget : forall {B : Type} (k : zt -> MDP B),
  (forall t e, k (zt_set_errno t e) = k t) -> (forall t, md_errno_ok (k t)) ->
  md_errno_ok (DslMonad.bindD (@DslPrimD.tget PState bptr zt zobj) k).
Proof.
  intros B k Hk Hb. change (md_errno_ok (DslMonad.bindD DslMonad.getD (fun d : DS => k (d_t d)))).
  apply md_errno_ok_get; [intros d e; exact (Hk (d_t d) e)|]. intros d. apply Hb.
Qed.

Lemma md_rel2_mrep_aux : forall {A : Type} (P : DS -> Prop) (f : N -> MDP A),
  (forall i, ErrnoNIKit.md_rel2 eq P (fun _ => P) (f i) (f i)) ->
  forall k i acc, ErrnoNIKit.md_rel2 eq P (fun _ => P) (DslPrimD.mrep_aux k i f acc) (DslPrimD.mrep_aux k i f acc).
Proof.
  intros A P f Hf k. induction k as [|k IH]; intros i acc; cbn [DslPrimD.mrep_aux].
  - apply ErrnoNIKit.md_rel2_ret; auto.
  - eapply ErrnoNIKit.md_rel2_bind; [exact (Hf i)|]. intros a b <-. apply IH.
Qed.

Lemma md_rel2_mrep : forall {A : Type} (P : DS -> Prop) (f : N -> MDP A) (n : N),
  (forall i, ErrnoNIKit.md_rel2 eq P (fun _ => P) (f i) (f i)) ->
  ErrnoNIKit.md_rel2 eq P (fun _ => P) (DslPrimD.mrep n f) (DslPrimD.mrep n f).
Proof. intros A P f n Hf. exact (md_rel2_mrep_aux P f Hf (N.to_nat n) 0%N []). Qed.

Lemma md_blind_mrep : forall {A : Type} (f : N -> MDP A) (n : N), (forall i, md_blind (f i)) -> md_blind (DslPrimD.mrep n f).
Proof. intros A f n Hf P HP. apply md_rel2_mrep. intros i. exact (Hf i P HP). Qed.

Lemma md_errno_ok_mrep : forall {A : Type} (f : N -> MDP A) (n : N),
  (forall i, md_errno_ok (f i)) -> md_errno_ok (DslPrimD.mrep n f).
Proof. intros A f n Hf. exact (md_rel2_mrep ErrnoNIKit.nst f n Hf). Qed.

 
Lemma nthN_repeatN_aux : forall {A : Type} (v : A) (k : nat) (acc : list A) (i : N),
  (forall j, nthN j acc v = v) -> nthN i (repeatN_aux k v acc) v = v.
Proof.
  intros A v k. induction k as [|k IH]; intros acc i H; cbn [repeatN_aux]; [apply H|].
  apply IH. intros j. cbn. destruct (j =? 0)%N; [reflexivity| apply H].
Qed.

Lemma nthN_repeatN : forall {A : Type} (v : A) (n i : N), nthN i (repeatN n v) v = v.
Proof. intros A v n i. unfold repeatN. apply nthN_repeatN_aux. intros j. reflexivity. Qed.

Lemma nst_allempty : forall d : DS, (forall i, nthN i (d_h d) h_empty = h_empty) -> ErrnoNIKit.nst d.
Proof. intros d H (i & g & Hg & _). rewrite H in Hg. cbn in Hg. discriminate Hg. Qed.

 
 
 
Lemma frame_hdr_blind : md_blind (@DslRunD.frame_hdrD PState bptr zt zobj).
Proof.
  unfold DslRunD.frame_hdrD. apply ErrnoNIPrim.md_blind_pure. split.
  - intros d e. cbv beta.
    change (DslRunD.hdrZ (d_prog (ErrnoNIKit.fe e d)) (d_pc (ErrnoNIKit.fe e d))) with (DslRunD.hdrZ (d_prog d) (d_pc d)).
    destruct (DslRunD.hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe']. reflexivity.
  - intros d. cbv beta. destruct (DslRunD.hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe']. split; reflexivity.
Qed.

Lemma account_blind : forall opn r, md_blind (@DslRunD.accountD PState bptr zt zobj opn r).
Proof.
  intros opn r. unfold DslRunD.accountD. apply ErrnoNIPrim.md_blind_modify. cbv zeta.
  split; [intros d e; destruct (DslRunD.norm_rc r =? DSL_OK); [reflexivity|];
                      destruct (DslRunD.norm_rc r =? DSL_LIBERR); reflexivity
         | intros d; destruct (DslRunD.norm_rc r =? DSL_OK); [split; reflexivity|];
                     destruct (DslRunD.norm_rc r =? DSL_LIBERR); split; reflexivity].
Qed.

Lemma free_blocks_blind : forall (dfree : bptr -> Monad.M PState unit) bs,
  md_blind (@DslRunD.free_blocksD PState bptr zt zobj dfree bs).
Proof.
  intros dfree bs. induction bs as [|[p n] bs IH]; cbn [DslRunD.free_blocksD]; [apply ErrnoNIPrim.md_blind_ret|].
  apply ErrnoNIPrim.md_blind_bind; [apply ErrnoNIPrim.md_blind_liftP| intros _; exact IH].
Qed.

 
Ltac dif := first [ match goal with |- context [if ?c then _ else _] => destruct c end
                  | match goal with |- context [match ?x with _ => _ end] => destruct x end ].

 
Ltac bl1 :=
  cbv beta;
  lazymatch goal with
  | |- md_blind (DslMonad.bindD DslMonad.getD _) =>
      apply ErrnoNIPrim.md_blind_get; [intros ? ?; reflexivity| intros ?]
  | |- md_blind (DslMonad.bindD DslPrimD.tget _) =>
      apply ErrnoNIPrim.md_blind_tget; [intros ? ?; reflexivity| intros ?]
  | |- md_blind (DslMonad.bindD _ _) => apply ErrnoNIPrim.md_blind_bind; [| intros ?]
  | |- md_blind (DslPrimD.ret _) => apply ErrnoNIPrim.md_blind_ret
  | |- md_blind (DslMonad.retD _) => apply ErrnoNIPrim.md_blind_ret
  | |- md_blind (DslPrimD.modify _) =>
      apply ErrnoNIPrim.md_blind_modify; split; [intros ? ?; reflexivity| intros ?; split; reflexivity]
  | |- md_blind (DslMonad.modifyD _) =>
      apply ErrnoNIPrim.md_blind_modify; split; [intros ? ?; reflexivity| intros ?; split; reflexivity]
  | |- md_blind (DslMonad.liftP _) => apply ErrnoNIPrim.md_blind_liftP
  | |- md_blind DslMonad.unrD => apply ErrnoNIPrim.md_blind_unr
  | |- md_blind (DslPrimD.mrep _ _) => apply md_blind_mrep; intros ?
  | |- md_blind DslPrimD.dsl_u8 => apply ErrnoNIPrim.md_blind_u8
  | |- md_blind DslPrimD.dsl_u16 => apply ErrnoNIPrim.md_blind_u16
  | |- md_blind DslPrimD.dsl_u32 => apply ErrnoNIPrim.md_blind_u32
  | |- md_blind DslPrimD.dsl_u64 => apply ErrnoNIPrim.md_blind_u64
  | |- md_blind DslPrimD.dsl_flag => apply ErrnoNIPrim.md_blind_flag
  | |- md_blind (DslPrimD.dsl_choice _) => apply ErrnoNIPrim.md_blind_choice
  | |- md_blind (DslPrimD.dsl_bounded _ _) => apply ErrnoNIPrim.md_blind_bounded
  | |- md_blind (DslPrimD.dsl_take _ _) => apply ErrnoNIPrim.md_blind_take
  | |- md_blind DslPrimD.fr_avail => apply ErrnoNIPrim.md_blind_fr_avail
  | |- md_blind DslPrimD.get_cfg => apply ErrnoNIPrim.md_blind_get_cfg
  | |- md_blind DslPrimD.dsl_rand => apply ErrnoNIPrim.md_blind_rand
  | |- md_blind (DslPrimD.dsl_fill _) => apply ErrnoNIPrim.md_blind_fill
  | |- md_blind DslPrimD.get_handles => apply ErrnoNIPrim.md_blind_get_handles
  | |- md_blind (DslPrimD.handle_at _) => apply ErrnoNIPrim.md_blind_handle_at
  | |- md_blind DslPrimD.get_live => apply ErrnoNIPrim.md_blind_get_live
  | |- md_blind (DslPrimD.dsl_fold _) => apply ErrnoNIPrim.md_blind_fold
  | |- md_blind (DslPrimD.dsl_zalloc _ _ _) => apply ErrnoNIPrim.md_blind_zalloc
  | |- md_blind (DslPrimD.dsl_dup _ _ _ _) => apply ErrnoNIPrim.md_blind_dup
  | |- md_blind (DslPrimD.dsl_cstr _ _ _) => apply ErrnoNIPrim.md_blind_cstr
  | |- md_blind (DslPrimD.dsl_buf _ _ _) => apply ErrnoNIPrim.md_blind_buf
  | |- md_blind (DslPrimD.emitD _ _ _) => apply ErrnoNIPrim.md_blind_emit
  | |- md_blind (DslPrimD.dsl_vnote_v _ _ _ _ _) => apply ErrnoNIPrim.md_blind_vnote_v
  | |- md_blind (DslPrimD.dsl_note _ _ _ _) => apply ErrnoNIPrim.md_blind_note
  | |- md_blind (DslPrimD.dsl_vnote _ _ _ _) => apply ErrnoNIPrim.md_blind_vnote
  | |- md_blind (DslPrimD.dsl_report _ _ _ _ _ _) => apply ErrnoNIPrim.md_blind_report
  | |- md_blind (DslPrimD.emit_raw _ _ _) => apply ErrnoNIPrim.md_blind_emit_raw
  | |- md_blind (DslPrimD.dsl_hget _ _) => apply ErrnoNIPrim.md_blind_hget_raw
  | |- md_blind (DslZlibDS.znote _ _ _) => apply ErrnoNIPrim.md_blind_znote
  | |- md_blind (DslZlibDS.zreport _ _ _ _ _) => apply ErrnoNIPrim.md_blind_zreport
  | |- md_blind DslRunD.frame_hdrD => apply frame_hdr_blind
  | |- md_blind (DslRunD.accountD _ _) => apply account_blind
  | |- md_blind (DslRunD.free_blocksD _ _) => apply free_blocks_blind
  | |- md_blind DslRunD.chk_enter => unfold DslRunD.chk_enter
  | |- md_blind DslRunD.chk_fail => unfold DslRunD.chk_fail
  | |- md_blind DslRunD.unreached_stepD => unfold DslRunD.unreached_stepD
  | |- md_blind (DslRunD.snap_slotD _ _ _ _) => unfold DslRunD.snap_slotD
  | |- md_blind (DslRunD.dsl_snapD _ _ _) => unfold DslRunD.dsl_snapD
  | |- md_blind (DslRunD.vop_checkD _ _ _ _) => unfold DslRunD.vop_checkD
  | |- md_blind (DslRunD.dsl_vopD _ _ _) => unfold DslRunD.dsl_vopD
  | |- md_blind (DslRunD.summaryD _ _ _ _) => unfold DslRunD.summaryD
  | |- md_blind (DslRunD.arena_releaseD _) => unfold DslRunD.arena_releaseD
  | |- md_blind (DslRunD.dtD_serialize _ _ _ _) =>
      match goal with H : forall _ _ _, md_blind (DslRunD.dtD_serialize _ _ _ _) |- _ => apply H end
  | |- md_blind (if _ then _ else _) => dif
  | |- md_blind (match _ with _ => _ end) => dif
  | |- md_blind (let _ := _ in _) => cbv zeta
  end.

Ltac bl := repeat bl1.

Lemma unreached_loop_blind : forall fuel n, md_blind (@DslRunD.unreached_loopD PState bptr zt zobj fuel n).
Proof.
  intros fuel. induction fuel as [|f IH]; intros n; cbn [DslRunD.unreached_loopD]; bl; apply IH.
Qed.

 
Ltac eo1 :=
  cbv beta;
  lazymatch goal with
  | |- md_errno_ok (DslMonad.bindD DslMonad.getD _) => apply md_errno_ok_get; [intros ? ?; reflexivity| intros ?]
  | |- md_errno_ok (DslMonad.bindD DslPrimD.tget _) => apply md_errno_ok_tget; [intros ? ?; reflexivity| intros ?]
  | |- md_errno_ok (DslMonad.bindD _ _) => apply ErrnoNIKit.md_errno_ok_bind; [| intros ?]
  | |- md_errno_ok (DslPrimD.mrep _ _) => apply md_errno_ok_mrep; intros ?
  | |- md_errno_ok (DslPrimD.dsl_hclear _ _) => apply ErrnoNIPrim.md_errno_ok_hclear; assumption
  | |- md_errno_ok (if _ then _ else _) => dif
  | |- md_errno_ok (match _ with _ => _ end) => dif
  | |- md_errno_ok (let _ := _ in _) => cbv zeta
  | |- md_errno_ok _ => apply ErrnoNIPrim.md_blind_errno_ok; solve [bl]
  end.

Ltac eo := repeat eo1.

 
 
 
Section VMok.
  Variable dfree : bptr -> Monad.M PState unit.
  Variables (get_so : PState -> stdout_st) (set_so : stdout_st -> PState -> PState).
  Variable tgt : DslRunD.DslTargetD PState bptr zt zobj.
  Hypothesis OPS : DslRunD.dtD_ops tgt <> 0%N.
  Hypothesis STEP : forall op, (op < DslRunD.dtD_ops tgt)%N -> md_errno_ok (DslRunD.dtD_step tgt op).
  Hypothesis BEGIN : md_errno_ok (DslRunD.dtD_begin tgt).
  Hypothesis END_ : md_errno_ok (DslRunD.dtD_end tgt).
  Hypothesis KILL : ErrnoNIPrim.kok (DslRunD.dtD_kill tgt).
  Hypothesis SER : forall k p n, md_blind (DslRunD.dtD_serialize tgt k p n).

  Lemma vop_blind : md_blind (DslRunD.dsl_vopD get_so set_so tgt).
  Proof. bl. Qed.

  Lemma unreached_blind : md_blind (DslRunD.dsl_unreachedD get_so set_so tgt).
  Proof. unfold DslRunD.dsl_unreachedD. bl; apply unreached_loop_blind. Qed.

  Lemma frame_iter_ok : md_errno_ok (DslRunD.frame_iterD get_so set_so tgt).
  Proof.
    unfold DslRunD.frame_iterD.
    apply ErrnoNIKit.md_errno_ok_bind; [apply ErrnoNIPrim.md_blind_errno_ok, frame_hdr_blind|]. intros raw.
    apply ErrnoNIKit.md_errno_ok_bind; [apply ErrnoNIPrim.md_blind_errno_ok; bl|]. intros _.
    apply ErrnoNIKit.md_errno_ok_bind; [| intros _; apply ErrnoNIPrim.md_blind_errno_ok; bl].
    dif; [apply ErrnoNIPrim.md_blind_errno_ok, vop_blind|].
    apply ErrnoNIKit.md_errno_ok_bind; [apply ErrnoNIPrim.md_blind_errno_ok; bl|]. intros _. cbv zeta.
    apply ErrnoNIKit.md_errno_ok_bind; [apply STEP; apply N.mod_lt; exact OPS|].
    intros r. apply ErrnoNIPrim.md_blind_errno_ok, account_blind.
  Qed.

  Lemma run_frames_ok : forall fuel, md_errno_ok (DslRunD.run_framesD get_so set_so tgt fuel).
  Proof.
    intros fuel. induction fuel as [|f IH]; cbn [DslRunD.run_framesD];
      (apply md_errno_ok_get; [intros d e; reflexivity|]); intros d; cbv beta; destruct (DslRunD.loop_live d).
    - apply ErrnoNIPrim.md_blind_errno_ok, ErrnoNIPrim.md_blind_unr.
    - apply ErrnoNIPrim.md_blind_errno_ok, ErrnoNIPrim.md_blind_ret.
    - apply ErrnoNIKit.md_errno_ok_bind; [exact frame_iter_ok| intros _; exact IH].
    - apply ErrnoNIPrim.md_blind_errno_ok, ErrnoNIPrim.md_blind_ret.
  Qed.

  Lemma clear_kind_ok : forall k, md_errno_ok (DslRunD.clear_kindD tgt k).
  Proof. intros k. unfold DslRunD.clear_kindD. eo. Qed.

  Lemma clear_kinds_desc_ok : forall k, md_errno_ok (DslRunD.clear_kinds_descD tgt k).
  Proof.
    intros k. induction k as [|k IH]; cbn [DslRunD.clear_kinds_descD];
      [apply ErrnoNIPrim.md_blind_errno_ok, ErrnoNIPrim.md_blind_ret|].
    apply ErrnoNIKit.md_errno_ok_bind; [apply clear_kind_ok| intros _; exact IH].
  Qed.

  Lemma teardown_ok : md_errno_ok (DslRunD.teardownD tgt).
  Proof.
    unfold DslRunD.teardownD. cbv zeta.
    apply ErrnoNIKit.md_errno_ok_bind; [apply clear_kinds_desc_ok| intros _]. eo.
  Qed.

  Lemma nst_fresh : forall cfg pl reps terse sm out sc an ac bl t,
    ErrnoNIKit.nst (DslRunD.fresh_dstate tgt cfg pl reps terse sm out sc an ac bl t).
  Proof. intros. apply nst_allempty. intros i. exact (nthN_repeatN h_empty _ i). Qed.

  Lemma rinit_ok : forall cfg pl reps terse sm, md_errno_ok (DslRunD.rinitD tgt cfg pl reps terse sm).
  Proof.
    intros cfg pl reps terse sm. unfold md_errno_ok, ErrnoNIKit.md_errno_ok, DslRunD.rinitD.
    eapply ErrnoNIKit.md_rel2_bind; [apply ErrnoNIKit.md_rel2_get|]. intros a b Hab.
    eapply ErrnoNIKit.md_rel2_bind with (RA := eq) (Q := fun _ => ErrnoNIKit.nst).
    - apply ErrnoNIKit.md_rel2_put; [| right; apply nst_fresh].
      apply ErrnoNIKit.derr_inv in Hab. set (e := zt_errno (d_t b)) in Hab. clearbody e. subst b. reflexivity.
    - intros [] [] _. exact BEGIN.
  Qed.

  Lemma rbody_ok : forall rep, md_errno_ok (DslRunD.rbodyD dfree get_so set_so tgt rep).
  Proof.
    intros rep. unfold DslRunD.rbodyD.
    apply md_errno_ok_get; [intros d e; reflexivity|]. intros d. cbv beta.
    apply ErrnoNIKit.md_errno_ok_bind; [apply run_frames_ok| intros _].
    apply ErrnoNIKit.md_errno_ok_bind; [apply ErrnoNIPrim.md_blind_errno_ok, unreached_blind| intros _].
    apply ErrnoNIKit.md_errno_ok_bind; [apply teardown_ok| intros _].
    apply ErrnoNIKit.md_errno_ok_bind; [exact END_| intros _].
    apply ErrnoNIKit.md_errno_ok_bind; [apply ErrnoNIPrim.md_blind_errno_ok; bl| intros _].
    apply ErrnoNIKit.md_errno_ok_bind; [apply ErrnoNIPrim.md_blind_errno_ok; bl| intros _].
    apply ErrnoNIPrim.md_blind_errno_ok; bl.
  Qed.

  Lemma run_repeats_ok : forall k rep cfg pl reps terse sm status af,
    md_errno_ok (DslRunD.run_repeatsD dfree get_so set_so tgt k rep cfg pl reps terse sm status af).
  Proof.
    intros k. induction k as [|k IH]; intros rep cfg pl reps terse sm status af; cbn [DslRunD.run_repeatsD].
    - apply ErrnoNIPrim.md_blind_errno_ok, ErrnoNIPrim.md_blind_ret.
    - apply ErrnoNIKit.md_errno_ok_bind; [apply rinit_ok| intros _].
      apply ErrnoNIKit.md_errno_ok_bind; [apply rbody_ok| intros [failed saw]]. apply IH.
  Qed.
End VMok.

 
 
 
Section Zlib.
  Variable zstep : N -> MDP Z.
  Variables (zd : zt -> Z -> zstrm -> deflate_state -> list Z) (zi : zt -> Z -> zstrm -> inflate_state -> list Z)
            (zg : zt -> Z -> GzStateS.gzst -> list Z) (zf : zt -> Z -> list Z).
  Hypothesis Hd : forall t e n z ds, zd (zt_set_errno t e) n z ds = zd t n z ds.
  Hypothesis Hi : forall t e n z st, zi (zt_set_errno t e) n z st = zi t n z st.
  Hypothesis Hg : forall t e n g, zg (zt_set_errno t e) n g = zg t n g.
  Hypothesis Hf : forall t e n, zf (zt_set_errno t e) n = zf t n.
  Hypothesis HS : forall k, (k < 59)%N -> k <> 27%N -> md_errno_ok (zstep k).
  Hypothesis HG : forall g, md_errno_ok (ZArmsD.zkillD_gzP g).

  #[local] Abbreviation KILLP := (@DslZlibDS.z_killS PState bptr ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP).
  #[local] Abbreviation TGT e0 := (@DslZlibDS.zlib_targetS_e PState bptr raw_malloc ps_so set_so_ps zstep
                                     ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP zd zi zg zf e0).

  Lemma killP_ok : ErrnoNIPrim.kok KILLP.
  Proof. exact (ErrnoNIPrim.md_errno_ok_killD raw_malloc raw_free HG). Qed.

  Lemma hput_bytes_ok : forall L kind bs n,
    md_errno_ok (@DslPrimD.dsl_hput PState bptr zt zobj L KILLP kind (Some (obj_of_kind kind bs)) n).
  Proof.
    intros L kind bs n. unfold ErrnoNIKit.md_errno_ok.
    eapply ErrnoNIKit.md_rel2_mono; [exact (ErrnoNIPrim.md_rel2_hput L KILLP kind _ n killP_ok)| | auto| auto].
    intros d H. split; [exact H|]. intros g E. unfold obj_of_kind in E. destruct (kind =? K_ZBUF); discriminate E.
  Qed.

  Lemma mutate_ok :
    md_errno_ok (@DslZlibDS.op_mutateS PState bptr raw_malloc ps_so set_so_ps ZArmsD.zkillD_defP ZArmsD.zkillD_infP
                                       ZArmsD.zkillD_gzP).
  Proof. unfold DslZlibDS.op_mutateS. eo; apply hput_bytes_ok. Qed.

  Lemma serS_blind : forall k p n, md_blind (@DslZlibDS.z_serS PState bptr ps_so set_so_ps zd zi zg zf k p n).
  Proof.
    intros k p n. unfold DslZlibDS.z_serS. destruct p as [o|]; [destruct o|]; cbv beta iota;
      (lazymatch goal with
       | |- md_blind (DslMonad.bindD _ _) =>
           apply ErrnoNIPrim.md_blind_tget; [intros t e; cbv beta; rewrite ?Hd, ?Hi, ?Hg, ?Hf; reflexivity|
                                             intros t; apply ErrnoNIPrim.md_blind_ret]
       | |- _ => apply ErrnoNIPrim.md_blind_ret
       end).
  Qed.

  Lemma beginS_blind : md_blind (@DslZlibDS.z_beginS PState bptr raw_malloc).
  Proof.
    unfold DslZlibDS.z_beginS.
    apply ErrnoNIPrim.md_blind_bind; [apply ErrnoNIPrim.md_blind_zalloc| intros a].
    apply ErrnoNIPrim.md_blind_bind; [apply ErrnoNIPrim.md_blind_zalloc| intros b].
    apply ErrnoNIPrim.md_blind_bind; [apply ErrnoNIPrim.md_blind_zalloc| intros c].
    apply ErrnoNIPrim.md_blind_bind; [apply ErrnoNIPrim.md_blind_zalloc| intros w].
    apply ErrnoNIPrim.md_blind_tupdate; intros; reflexivity.
  Qed.

  Lemma endS_blind : md_blind (@DslZlibDS.z_endS PState bptr).
  Proof. unfold DslZlibDS.z_endS. apply ErrnoNIPrim.md_blind_tupdate; intros; reflexivity. Qed.

  Lemma stepS_ok : forall op, (op < 59)%N ->
    md_errno_ok (@DslZlibDS.z_stepS PState bptr raw_malloc ps_so set_so_ps zstep ZArmsD.zkillD_defP ZArmsD.zkillD_infP
                                    ZArmsD.zkillD_gzP op).
  Proof.
    intros op Hop. unfold DslZlibDS.z_stepS.
    destruct (op =? 27)%N eqn:E27; [exact mutate_ok|]. apply N.eqb_neq in E27.
    destruct (28 <=? op)%N; [| exact (HS op Hop E27)].
    apply md_errno_ok_tget; [intros t e; reflexivity|]. intros t. cbv beta zeta.
    destruct (SysState.FILE_MAX <? SysState.sysm_file_size (zt_sys t)); [| exact (HS op Hop E27)].
    apply ErrnoNIPrim.md_blind_errno_ok. bl.
  Qed.

  Lemma run_repeats_zlib : forall e0 k rep cfg pl reps terse sm status af,
    md_errno_ok (@DslRunD.run_repeatsD PState bptr zt zobj raw_free ps_so set_so_ps (TGT e0) k rep cfg pl reps terse sm status af).
  Proof.
    intros e0. apply run_repeats_ok.
    all: first [ exact killP_ok
               | exact serS_blind
               | exact (ErrnoNIPrim.md_blind_errno_ok _ beginS_blind)
               | exact (ErrnoNIPrim.md_blind_errno_ok _ endS_blind)
               | (intros op Hop; exact (stepS_ok op Hop))
               | (cbn; discriminate) ].
  Qed.

   
  Lemma loop_same : forall e0 e0',
    @DslRunD.run_repeatsD PState bptr zt zobj raw_free ps_so set_so_ps (TGT e0)
    = @DslRunD.run_repeatsD PState bptr zt zobj raw_free ps_so set_so_ps (TGT e0').
  Proof. intros e0 e0'. reflexivity. Qed.

  Lemma init_derr : forall e0 e0' bitmap cfg pl,
    ErrnoNIKit.derr (DslRunD.init_dstate (TGT e0) bitmap cfg pl) (DslRunD.init_dstate (TGT e0') bitmap cfg pl).
  Proof. intros. reflexivity. Qed.

  Lemma init_nst : forall e0 bitmap cfg pl, ErrnoNIKit.nst (DslRunD.init_dstate (TGT e0) bitmap cfg pl).
  Proof. intros. apply nst_allempty. intros i. exact (nthN_repeatN h_empty _ i). Qed.
End Zlib.

 
 
 
Theorem runD_errno_ni_of_steps : forall zstep : N -> DslMonad.MD PState bptr zt zobj Z,
  (forall k : N, (k < 59)%N -> k <> 27%N -> ErrnoNIKit.md_errno_ok (zstep k)) ->
  (forall g : GzStateS.gzst, ErrnoNIKit.md_errno_ok (ZArmsD.zkillD_gzP g)) ->
  ErrnoNI.runD_zlibS_errno_ni_stmt zstep.
Proof.
  intros zstep HS HG zd zi zg zf Hd Hi Hg Hf e0 e0' bitmap config payload s.
  unfold DslZlibDS.runD_zlibSP_e, DslZlibDS.runD_zlibS_e, DslRunD.target_runD. cbv zeta.
  rewrite (loop_same zstep zd zi zg zf e0' e0).
  unfold Monad.mbind. apply ErrnoNIKit.teqR_eq_teq.
  eapply ErrnoNIKit.teqR_mono with (P := ErrnoNIKit.excR eq);
    [| intros [|a] [|b] E; cbn in E; first [reflexivity| contradiction| (subst; reflexivity)]].
  eapply ErrnoNIKit.teqR_ebind;
    [exact (run_repeats_zlib zstep zd zi zg zf Hd Hi Hg Hf HS HG e0 _ _ _ _ _ _ _ _ _ _ _ s
              (init_derr zstep zd zi zg zf e0 e0' bitmap config payload)
              (or_intror (init_nst zstep zd zi zg zf e0 bitmap config payload)))|].
  intros [[st d] s1] [[st' d'] s2] (E1 & E2 & E3 & _). cbn in E1, E2, E3 |- *. subst st' s2.
  apply ErrnoNIKit.derr_inv in E3. rewrite E3. constructor. reflexivity.
Qed.
