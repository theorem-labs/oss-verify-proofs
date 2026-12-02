(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState SysStateBody.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS GzCloseM ZHooksS GzCloseEndP.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysWfD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS DinvSysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation KILLP := (@z_killS PState bptr zkillD_defP zkillD_infP zkillD_gzP).

 
 
 
Lemma sysm_unlink_wfS : forall s r s', SysState.sysm_unlink s = (r, s') -> SysState.sys_wf s -> SysState.sys_wf s'.
Proof.
  intros s r s' E WF. unfold SysState.sysm_unlink in E.
  destruct (SysState.s_absent s || negb (SysState.nfds_open s =? 0)); injection E as _ <-; [exact WF|].
  apply SysStateBody.sys_wf_absent. apply SysStateBody.sys_wf_truncate; [exact WF| lia].
Qed.

Lemma sysm_close_wfS : forall s e fd r e' s', SysState.sysm_close s e fd = (r, e', s') -> SysState.sys_wf s -> SysState.sys_wf s'.
Proof.
  intros s e fd r e' s' E WF. unfold SysState.sysm_close in E.
  destruct (SysState.desc_of s fd) as [d|] eqn:D; injection E as _ _ <-; [| exact WF].
  apply SysStateBody.desc_of_some in D. destruct D as [Hfd ->].
  pose proof (SysStateBody.fd_slot_ok _ _ WF Hfd) as OK. unfold SysStateBody.desc_ok in OK.
  apply SysStateBody.sys_wf_set_slot; [exact Hfd| exact WF|].
  cbn [SysState.d_used SysState.d_acc SysState.d_status SysState.d_cloexec SysState.d_off]. lia.
Qed.

Lemma sysm_open_wfS : forall s e flags r e' s', SysState.sysm_open s e flags = (r, e', s') -> SysState.sys_wf s -> SysState.sys_wf s'.
Proof.
  intros s e flags r e' s' E WF. unfold SysState.sysm_open, SysState.open_commit in E. cbv zeta in E.
  destruct (negb (SysState.open_check s flags =? 0)); [injection E as _ _ <-; exact WF|].
  remember (if SysState.s_absent s then SysState.file_truncate (SysState.with_absent s false) 0
            else if negb (Z.land flags SysState.O_TRUNC =? 0) then SysState.file_truncate s 0 else s) as s1 eqn:Es1.
  assert (W1 : SysState.sys_wf s1).
  { subst s1. destruct (SysState.s_absent s).
    - apply SysStateBody.sys_wf_truncate; [apply SysStateBody.sys_wf_absent; exact WF| lia].
    - destruct (negb (Z.land flags SysState.O_TRUNC =? 0)); [apply SysStateBody.sys_wf_truncate; [exact WF| lia]| exact WF]. }
  destruct (SysState.first_free (firstn (Z.to_nat SysState.NFD) (SysState.s_fds s1)) 0) as [i|] eqn:FF;
    cbv beta iota in E; injection E as _ _ <-; [| exact W1].
  apply SysStateBody.first_free_range in FF.
  pose proof W1 as (_ & _ & LF1 & _).
  rewrite firstn_length_le in FF by (rewrite LF1; lia). unfold SysState.NFD in FF.
  change (Z.of_nat (Z.to_nat 64)) with 64 in FF.
  apply SysStateBody.sys_wf_set_slot; [unfold SysState.NFD; lia| exact W1|].
  cbn [SysState.d_used SysState.d_acc SysState.d_status SysState.d_cloexec SysState.d_off].
  pose proof (SysStateBody.land_mask_range flags SysState.O_ACCMODE ltac:(unfold SysState.O_ACCMODE; lia)).
  pose proof (SysStateBody.land_mask_range flags SysState.OPEN_STATUS_BITS ltac:(change SysState.OPEN_STATUS_BITS with 3072; lia)).
  pose proof (SysStateBody.b2z_range (negb (Z.land flags SysState.O_CLOEXEC =? 0))). lia.
Qed.

Lemma sysm_file_set_wfS : forall s src n null r s', SysState.sysm_file_set s src n null = (r, s') -> SysState.sys_wf s ->
  0 <= n -> Forall (fun b => 0 <= b < 256) src -> SysState.sys_wf s'.
Proof.
  intros s src n null r s' E WF Hn HS. unfold SysState.sysm_file_set in E.
  destruct ((n >? SysState.FILE_MAX) || (null && negb (n =? 0))) eqn:EC; [injection E as _ <-; exact WF|].
  cbv zeta in E. injection E as _ <-.
  apply Bool.orb_false_iff in EC. destruct EC as [EC _]. rewrite Z.gtb_ltb in EC. apply Z.ltb_ge in EC.
  assert (W1 : SysState.sys_wf (SysState.file_truncate (SysState.with_absent s false) 0))
    by (apply SysStateBody.sys_wf_truncate; [apply SysStateBody.sys_wf_absent; exact WF| lia]).
  apply SysStateBody.sys_wf_size; [| unfold SysState.FILE_MAX in EC; lia].
  destruct (n =? 0); [exact W1|].
  pose proof W1 as (LB1 & BB1 & _).
  apply SysStateBody.sys_wf_bytes; [exact W1| apply SysStateBody.length_upd_range|].
  apply SysStateBody.Forall_upd_range; [exact BB1| apply SysStateBody.Forall_firstnL; exact HS].
Qed.

 
Lemma plan_set_wfS : forall s kind n2 t', SysState.sys_wf s -> 0 <= kind < SysState.NKINDS -> 0 <= n2 <= SysState.PLAN_MAX ->
  length t' = Z.to_nat SysState.PLAN_MAX -> Forall (fun b => 0 <= b < 256) t' ->
  SysState.sys_wf (SysState.with_plan s (firstn (Z.to_nat kind) (SysState.s_tab s) ++ t' :: skipn (S (Z.to_nat kind)) (SysState.s_tab s))
                     (SysState.setz (SysState.s_len s) kind n2) (SysState.setz (SysState.s_pos s) kind 0)).
Proof.
  intros s kind n2 t' WF Hk Hn Lt Bt. pose proof WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & RL & RP & RC & RF).
  unfold SysState.NKINDS in Hk, LT. change (Z.to_nat 6) with 6%nat in LT.
  unfold SysState.sys_wf, SysState.with_plan.
  cbn [SysState.s_bytes SysState.s_fds SysState.s_tab SysState.s_len SysState.s_pos SysState.s_calls SysState.s_size].
  refine (conj LB (conj BB (conj LF (conj _ (conj _ (conj _ (conj _ (conj LC (conj SZ (conj _ (conj _ (conj RC RF)))))))))))).
  - unfold SysState.NKINDS. change (Z.to_nat 6) with 6%nat.
    rewrite length_app, firstn_length_le by lia. cbn [length]. rewrite length_skipn. lia.
  - apply Forall_app. split; [apply SysStateBody.Forall_firstnL; exact FT|].
    constructor; [split; [exact Lt| exact Bt]| apply SysStateBody.Forall_skipnL; exact FT].
  - rewrite SysStateBody.length_setz; [exact LL| rewrite LL; lia].
  - rewrite SysStateBody.length_setz; [exact LP| rewrite LP; lia].
  - apply SysStateBody.Forall_setz; [exact RL| exact Hn].
  - apply SysStateBody.Forall_setz; [exact RP| lia].
Qed.

Lemma sysm_plan_wfS : forall s kind e n null, SysState.sys_wf s -> 0 <= kind -> 0 <= n -> Forall (fun b => 0 <= b < 256) e ->
  SysState.sys_wf (SysState.sysm_plan s kind e n null).
Proof.
  intros s kind e n null WF Hk Hn HE.
  pose proof WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & RL & RP & RC & RF).
  unfold SysState.sysm_plan.
  destruct (kind >=? SysState.NKINDS) eqn:EK.
  - unfold SysState.sys_wf, SysState.with_plan, SysState.zeros6.
    cbn [SysState.s_bytes SysState.s_fds SysState.s_tab SysState.s_len SysState.s_pos SysState.s_calls SysState.s_size].
    refine (conj LB (conj BB (conj LF (conj LT (conj FT (conj _ (conj _ (conj LC (conj SZ (conj _ (conj _ (conj RC RF)))))))))))).
    + apply repeat_length.
    + apply repeat_length.
    + apply SysStateBody.Forall_repeatL. unfold SysState.PLAN_MAX. lia.
    + apply SysStateBody.Forall_repeatL. lia.
  - rewrite Z.geb_leb in EK. apply Z.leb_gt in EK. cbv zeta.
    remember (if null then 0 else n) as n1 eqn:En1.
    assert (H1 : 0 <= n1) by (subst n1; destruct null; lia).
    remember (if n1 >? SysState.PLAN_MAX then SysState.PLAN_MAX else n1) as n2 eqn:En2.
    assert (H2 : 0 <= n2 <= SysState.PLAN_MAX)
      by (subst n2; destruct (Z.gtb_spec n1 SysState.PLAN_MAX); unfold SysState.PLAN_MAX in *; lia).
    remember (nth (Z.to_nat kind) (SysState.s_tab s) []) as t0 eqn:Et0.
    assert (HT : length t0 = Z.to_nat SysState.PLAN_MAX /\ Forall (fun b => 0 <= b < 256) t0).
    { subst t0. apply (proj1 (Forall_forall _ _) FT). apply nth_In. rewrite LT. unfold SysState.NKINDS in *. lia. }
    apply plan_set_wfS; [exact WF| unfold SysState.NKINDS in *; lia| exact H2| |].
    + destruct (n2 =? 0); [exact (proj1 HT)| rewrite SysStateBody.length_upd_range; exact (proj1 HT)].
    + destruct (n2 =? 0); [exact (proj2 HT)|].
      apply SysStateBody.Forall_upd_range; [exact (proj2 HT)| apply SysStateBody.Forall_firstnL; exact HE].
Qed.

 
Lemma sw_set_sysS : forall t s, SysState.sys_wf s -> SysState.sys_wf (zt_sys (zt_set_sys t s)).
Proof. intros t s H. destruct t. exact H. Qed.
Lemma sw_set_errnoS : forall t e, SysState.sys_wf (zt_sys t) -> SysState.sys_wf (zt_sys (zt_set_errno t e)).
Proof. intros t e H. destruct t. exact H. Qed.

 
 
 
 
Lemma tall_andS : forall {R} (P Q : R -> Prop) (t : itree node (exc R)), tall P t -> tall Q t -> tall (fun r => P r /\ Q r) t.
Proof.
  intros R P Q t. induction t as [[|r]|n k IH]; cbn; intros HP HQ; [exact I| split; assumption|].
  intros rsp. apply IH; [apply HP| apply HQ].
Qed.

Lemma dT_andS : forall {A} (P : DS -> Prop) (m : MDP A) (Q1 Q2 : A -> DS -> Prop),
  dT P m Q1 -> dT P m Q2 -> dT P m (fun a d => Q1 a d /\ Q2 a d).
Proof. intros A P m Q1 Q2 H1 H2 d s HP. exact (tall_andS _ _ _ (H1 d s HP) (H2 d s HP)). Qed.

Definition TK {A} (m : MDP A) : Prop := forall t, dT (fun d => d_t d = t) m (fun _ d => d_t d = t).

Lemma TK_ret : forall {A} (a : A), TK (retD a : MDP A).
Proof. intros A a t. apply dT_ret. intros d E. exact E. Qed.
Lemma TK_unr : forall {A}, TK (unrD : MDP A).
Proof. intros A t. apply dT_unr. Qed.
Lemma TK_bind : forall {A B} (m : MDP A) (f : A -> MDP B), TK m -> (forall a, TK (f a)) -> TK (bindD m f).
Proof. intros A B m f Hm Hf t. eapply dT_bind; [exact (Hm t)| intros a; exact (Hf a t)]. Qed.
Lemma TK_pure : forall {A} (f : DS -> A * DS), (forall d, d_t (snd (f d)) = d_t d) -> TK (pureD f : MDP A).
Proof. intros A f Hf t. apply dT_pure. intros d E. rewrite Hf. exact E. Qed.
Lemma TK_modify : forall (f : DS -> DS), (forall d, d_t (f d) = d_t d) -> TK (modifyD f : MDP unit).
Proof. intros f Hf t. apply dT_modify. intros d E. rewrite Hf. exact E. Qed.
Lemma TK_get : TK (getD : MDP DS).
Proof. intros t. apply dT_get. intros d E. exact E. Qed.
Lemma TK_liftP : forall {A} (ma : Monad.M PState A), TK (liftP ma : MDP A).
Proof. intros A ma t. apply dT_liftP. intros a d E. exact E. Qed.
Lemma TK_at : forall {A} (m : MDP A) (d1 : DS), TK m -> dT (fun d => d = d1) m (fun _ d => d_t d = d_t d1).
Proof. intros A m d1 H. eapply dT_conseq; [exact (H (d_t d1))| intros d ->; reflexivity| intros a d E; exact E]. Qed.

Lemma TK_u8 : TK (@dsl_u8 PState bptr zt zobj).
Proof. unfold dsl_u8. apply TK_pure. intros d. destruct (d_fe d <=? d_pc d); [reflexivity| destruct d; reflexivity]. Qed.
Lemma TK_u16 : TK (@dsl_u16 PState bptr zt zobj).
Proof. unfold dsl_u16, DslPrimD.ret. apply TK_bind; [exact TK_u8| intros a]. apply TK_bind; [exact TK_u8| intros b]. apply TK_ret. Qed.
Lemma TK_choice : forall n, TK (@dsl_choice PState bptr zt zobj n).
Proof. intros n. unfold dsl_choice, DslPrimD.ret. apply TK_bind; [exact TK_u8| intros b]. apply TK_ret. Qed.
Lemma TK_bounded : forall cap, TK (@dsl_bounded PState bptr zt zobj Lz cap).
Proof. intros cap. unfold dsl_bounded, DslPrimD.ret. apply TK_bind; [exact TK_u16| intros x]. cbv zeta. apply TK_ret. Qed.
Lemma TK_take : forall cap, TK (@dsl_take PState bptr zt zobj Lz cap).
Proof.
  intros cap. unfold dsl_take. apply TK_bind; [exact (TK_bounded cap)| intros want].
  apply TK_pure. intros d. cbv zeta. destruct d; reflexivity.
Qed.
Lemma TK_fill : forall n, TK (@dsl_fill PState bptr zt zobj n).
Proof.
  intros n. unfold dsl_fill. apply TK_pure. intros d.
  match goal with |- context [match ?x with pair _ _ => _ end] => destruct x end. destruct d; reflexivity.
Qed.
Lemma TK_hget : forall kind, TK (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz kind).
Proof.
  intros kind. unfold dsl_hget. apply TK_bind; [exact (TK_choice _)| intros start].
  apply TK_pure. intros d. match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end; reflexivity.
Qed.
Lemma TK_tget : TK (@tget PState bptr zt zobj).
Proof. unfold tget. apply TK_pure. intros d. reflexivity. Qed.
Lemma TK_note : forall line, TK (dsl_note (ptr:=bptr) (T:=zt) (H:=zobj) ps_so set_so_ps Lz line).
Proof.
  intros line. unfold dsl_note, dsl_vnote_v, emitD, DslPrimD.ret, DslPrimD.modify. cbv zeta.
  apply TK_bind; [exact TK_get| intros d0].
  apply TK_bind; [apply TK_modify; intros d; destruct d; reflexivity| intros u].
  destruct (d_terse d0); [apply TK_ret|].
  match goal with |- TK (if ?c then _ else _) => destruct c end; [apply TK_ret|].
  apply TK_bind; [apply TK_modify; intros d; destruct d; reflexivity| intros u'].
  apply TK_liftP.
Qed.
Lemma TK_zalloc : forall n, TK (dsl_zalloc (T:=zt) (H:=zobj) raw_malloc Lz n).
Proof.
  intros n. unfold dsl_zalloc, DslPrimD.ret, DslPrimD.modify.
  apply TK_bind; [exact TK_get| intros d0].
  match goal with |- TK (if ?c then _ else _) => destruct c end; [apply TK_ret|]. cbv zeta.
  match goal with |- TK (if ?c then _ else _) => destruct c end; [apply TK_ret|].
  apply TK_bind; [apply TK_liftP| intros [q|]]; [| apply TK_unr].
  apply TK_bind; [apply TK_modify; intros d; destruct d; reflexivity| intros u]. apply TK_ret.
Qed.
Lemma TK_dup : forall p extra, TK (dsl_dup (T:=zt) (H:=zobj) raw_malloc Lz p extra).
Proof.
  intros p extra. unfold dsl_dup, DslPrimD.ret. cbv zeta.
  match goal with |- TK (if ?c then _ else _) => destruct c end; [apply TK_ret|].
  apply TK_bind; [apply TK_zalloc| intros ok]. apply TK_ret.
Qed.

 
 
 
Lemma kill_gz_swS : GzCloseRunS.gzclose_run_stmt -> forall g (d1 : DS), GzCloseRunS.gzclose_ok g ->
  SysState.sys_wf (zt_sys (d_t d1)) -> dT (fun d => d = d1) (zkillD_gzP g) (fun _ d => SysState.sys_wf (zt_sys (d_t d))).
Proof.
  intros RUN g d1 Hok SW. unfold zkillD_gzP, zkillD_gz, DslPrimD.ret.
  eapply dT_bind with (R := fun _ d => SysState.sys_wf (zt_sys (d_t d))); [| intros a; apply dT_ret; intros d H; exact H].
  unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind. cbv beta.
  destruct (RUN GzCloseEndP.inf_end_free GzCloseEndP.def_end_free g Hok (ZHooksS.gs0 d1) eq_refl SW)
    as (a & gh' & Erun & _ & _ & _ & _ & _ & _ & _ & SW' & _).
  cbv beta in Erun. rewrite Erun.
  eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & _ & ->). apply dT_modify_bind. apply dT_ret. intros d ->.
  destruct d1. exact SW'.
Qed.

Lemma kill_def_swS : forall z ds (d1 : DS), SysState.sys_wf (zt_sys (d_t d1)) ->
  dT (fun d => d = d1) (zkillD_defP z ds) (fun _ d => SysState.sys_wf (zt_sys (d_t d))).
Proof.
  intros z ds d1 SW. unfold zkillD_defP, zkillD_def, DslPrimD.ret.
  eapply dT_bind with (R := fun _ d => SysState.sys_wf (zt_sys (d_t d))); [| intros a; apply dT_ret; intros d H; exact H].
  unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind. cbv beta.
  lazymatch goal with |- dT _ (match ?x with _ => _ end) _ => destruct x as [[a g]|bs k|code|k]; try apply dT_unr end.
  eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & _ & ->). apply dT_modify_bind. apply dT_ret. intros d ->.
  destruct d1. exact SW.
Qed.

Lemma kill_inf_swS : forall z st (d1 : DS), SysState.sys_wf (zt_sys (d_t d1)) ->
  dT (fun d => d = d1) (zkillD_infP z st) (fun _ d => SysState.sys_wf (zt_sys (d_t d))).
Proof.
  intros z st d1 SW. unfold zkillD_infP, zkillD_inf, DslPrimD.ret.
  eapply dT_bind with (R := fun _ d => SysState.sys_wf (zt_sys (d_t d))); [| intros a; apply dT_ret; intros d H; exact H].
  unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind. cbv beta.
  lazymatch goal with |- dT _ (match ?x with _ => _ end) _ => destruct x as [[a g]|bs k|code|k]; try apply dT_unr end.
  eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & _ & ->). apply dT_modify_bind. apply dT_ret. intros d ->.
  destruct d1. exact SW.
Qed.

 
Lemma hput_swS : GzCloseRunS.gzclose_run_stmt -> forall kind p n (d1 : DS), dinv d1 -> OKG d1 -> SysState.sys_wf (zt_sys (d_t d1)) ->
  dT (fun d => d = d1) (dsl_hput (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz KILLP kind p n)
     (fun _ d => SysState.sys_wf (zt_sys (d_t d))).
Proof.
  intros RUN kind p n d1 D1 O1 SW. unfold dsl_hput.
  eapply dT_bind with (R := fun _ d => OKG d /\ SysState.sys_wf (zt_sys (d_t d))).
  { eapply dT_conseq; [exact (dT_andS _ _ _ _ (choice_J _ d1 D1 O1) (TK_at _ d1 (TK_choice _)))| intros d E; exact E|].
    intros a d [[_ (_ & O2 & _)] E]. split; [exact O2| rewrite E; exact SW]. }
  intros slot. apply dT_at. intros d2 [O2 SW2].
  eapply dT_bind with (R := fun _ d => SysState.sys_wf (zt_sys (d_t d))).
  { unfold dsl_hclear, handle_at, DslPrimD.ret, DslPrimD.modify.
    eapply dT_bind with (R := fun e d => e = nthN slot (d_h d2) h_empty /\ d = d2); [apply dT_pure; intros d ->; split; reflexivity|].
    intros e. apply dT_prop. intros ->.
    destruct (h_kind (nthN slot (d_h d2) h_empty) =? 0); [apply dT_ret; intros d ->; exact SW2|].
    apply dT_modify_bind.
    assert (SW3 : SysState.sys_wf (zt_sys (d_t (sd_h d2 (set_nthN slot (d_h d2) h_empty))))) by (destruct d2; exact SW2).
    unfold z_killS. destruct (h_p (nthN slot (d_h d2) h_empty)) as [o|] eqn:Ep; [destruct o|].
    all: first [ exact (kill_def_swS _ _ _ SW3)
               | exact (kill_inf_swS _ _ _ SW3)
               | exact (kill_gz_swS RUN _ _ (O2 slot _ Ep) SW3)
               | (apply dT_ret; intros d ->; exact SW3) ]. }
  intros []. apply dT_at. intros d3 SW4. unfold DslPrimD.modify, DslPrimD.ret.
  apply dT_modify_bind. apply dT_ret. intros d ->. destruct d3. exact SW4.
Qed.

 
 
 
Definition SW (k : Z) (d0 d : DS) : Prop := W k d0 d /\ SysState.sys_wf (zt_sys (d_t d)).

Lemma SW_start : forall (d0 : DS), dinv d0 -> arm_room d0 -> DPRE d0 -> SW 0 d0 d0.
Proof. intros d0 D R P. split; [exact (W_start d0 D (DPRE_okg d0 P) R)| exact (DPRE_sys d0 P)]. Qed.

Lemma stepSW_at : forall {A B} (m : MDP A) (g : A -> MDP B) j k (d0 d1 : DS) (V : A -> Prop) (Q : B -> DS -> Prop),
  SW k d0 d1 -> 0 <= j -> dT (fun d => d = d1) m (fun a d => V a /\ MJ j d1 d) -> TK m ->
  (forall a d2, V a -> SW (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q [W1 S1] Hj Hm T Hg. pose proof W1 as (M1 & R & Hk).
  eapply dT_bind with (R := fun a d => (V a /\ MJ j d1 d) /\ d_t d = d_t d1); [exact (dT_andS _ _ _ _ Hm (TK_at m d1 T))|].
  intros a. apply dT_at. intros d2 [[Va M2] E]. apply (Hg a d2 Va). split; [| rewrite E; exact S1].
  split; [exact (MJ_trans k j d0 d1 d2 M1 M2 Hk Hj)| split; [exact R| lia]].
Qed.

Lemma stepSW : forall {A B} (m : MDP A) (g : A -> MDP B) j k (d0 d1 : DS) (V : A -> Prop) (Q : B -> DS -> Prop),
  SW k d0 d1 -> 0 <= j -> JAt j m V -> TK m ->
  (forall a d2, V a -> SW (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q S1 Hj J T Hg. pose proof S1 as (((D1 & O1 & _) & _) & _).
  exact (stepSW_at m g j k d0 d1 V Q S1 Hj (J d1 D1 O1) T Hg).
Qed.

Lemma noteSW : forall {B} line (g : unit -> MDP B) k (d0 d1 : DS) (Q : B -> DS -> Prop),
  SW k d0 d1 -> k + 1 <= ARM_TICKS_MAX ->
  (forall d2, SW (k + 1) d0 d2 -> dT (fun d => d = d2) (g tt) Q) ->
  dT (fun d => d = d1) (bindD (dsl_note ps_so set_so_ps Lz line) g) Q.
Proof.
  intros B line g k d0 d1 Q S1 Hk Hg. pose proof S1 as (((D1 & O1 & F1) & (_ & _ & Hob) & Hk0) & _).
  eapply (stepSW_at _ g 1 k d0 d1 (fun _ => True) Q S1 ltac:(lia)).
  - eapply dT_conseq; [apply note_J; [exact D1| exact O1|]| intros d E; exact E| intros a d M; split; [exact I| exact M]].
    destruct F1. unfold ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX in *. lia.
  - apply TK_note.
  - intros [] d2 _ S2. exact (Hg d2 S2).
Qed.

Lemma putSW : forall {B} t (g : unit -> MDP B) k (d0 d1 : DS) (Q : B -> DS -> Prop),
  SW k d0 d1 -> SysState.sys_wf (zt_sys t) ->
  (forall d2, SW k d0 d2 -> dT (fun d => d = d2) (g tt) Q) ->
  dT (fun d => d = d1) (bindD (@tput PState bptr zt zobj t) g) Q.
Proof.
  intros B t g k d0 d1 Q [W1 S1] Ht Hg. pose proof W1 as ((D1 & O1 & _) & R & Hk).
  eapply dT_bind with (R := fun a d => (True /\ MJ 0 d1 d) /\ d_t d = t).
  - apply dT_andS; [exact (tput_J t d1 D1 O1)|]. unfold tput, DslPrimD.modify. apply dT_modify. intros d ->. destruct d1; reflexivity.
  - intros []. apply dT_at. intros d2 [[_ M2] E]. apply Hg. split; [| rewrite E; exact Ht].
    pose proof (MJ_trans k 0 d0 d1 d2 (proj1 W1) M2 Hk ltac:(lia)) as M3. rewrite Z.add_0_r in M3.
    split; [exact M3| split; [exact R| exact Hk]].
Qed.

Lemma retSW : forall {A} (a : A) k (d0 d1 : DS), SW k d0 d1 -> dT (fun d => d = d1) (retD a : MDP A) (fun _ d => SysState.sys_wf (zt_sys (d_t d))).
Proof. intros A a k d0 d1 [_ S1]. apply dT_ret. intros d ->. exact S1. Qed.

 
Lemma hput_lastS : forall {B} kind p n (g : N -> MDP B) (d1 : DS) (Q : B -> DS -> Prop),
  GzCloseRunS.gzclose_run_stmt -> dinv d1 -> OKG d1 -> SysState.sys_wf (zt_sys (d_t d1)) ->
  (forall slot d2, SysState.sys_wf (zt_sys (d_t d2)) -> dT (fun d => d = d2) (g slot) Q) ->
  dT (fun d => d = d1) (bindD (dsl_hput (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz KILLP kind p n) g) Q.
Proof.
  intros B kind p n g d1 Q RUN D1 O1 SW Hg.
  eapply dT_bind; [exact (hput_swS RUN kind p n d1 D1 O1 SW)|]. intros slot. apply dT_at. intros d2 S2. exact (Hg slot d2 S2).
Qed.

 
Lemma keep_capSW : forall kind cap p k (d0 d1 : DS), GzCloseRunS.gzclose_run_stmt -> SW k d0 d1 ->
  dT (fun d => d = d1) (@ZArmsD.keep_capD PState bptr raw_malloc raw_free kind cap p)
     (fun _ d => SysState.sys_wf (zt_sys (d_t d))).
Proof.
  intros kind cap p k d0 d1 RUN S1. unfold ZArmsD.keep_capD, DslPrimD.ret.
  destruct p as [|x p']; [apply dT_ret; intros d ->; exact (proj2 S1)|]. cbv zeta.
  eapply (stepSW _ _ 0 k d0 d1 _ _ S1 ltac:(lia) (dup_J _ _) (TK_dup _ _)). intros q d2 _ S2.
  destruct q as [bs|]; [| apply dT_ret; intros d ->; exact (proj2 S2)].
  pose proof S2 as (((D2 & O2 & _) & _) & SW2).
  eapply (hput_lastS _ _ _ _ d2 _ RUN D2 O2 SW2). intros slot d3 S3. apply dT_ret. intros d ->. exact S3.
Qed.

 
Lemma keeps_sysw_of_dTS : forall {A} (P : DS -> Prop) (m : MDP A),
  dT P m (fun _ d => SysState.sys_wf (zt_sys (d_t d))) -> SysWfD.keeps_sysw P m.
Proof. intros A P m H. exact H. Qed.

 
 
 
Definition keeps_sysw_31_stmt : Prop :=
  SysWfD.keeps_sysw (fun d => dinv d /\ arm_room d /\ DPRE d) (@SysArmsS.op_file_unlink PState bptr ps_so set_so_ps).

Lemma keeps_sysw_31 : keeps_sysw_31_stmt.
Proof.
  unfold keeps_sysw_31_stmt. apply keeps_sysw_of_dTS. apply dT_at. intros d0 (D & R & P).
  pose proof (SW_start d0 D R P) as S0. pose proof (DPRE_okg d0 P) as O. pose proof (DPRE_sys d0 P) as SW0.
  unfold SysArmsS.op_file_unlink.
  eapply (stepSW_at _ _ 0 0 d0 d0 (fun t => t = d_t d0) _ S0 ltac:(lia) (tget_J d0 D O) TK_tget).
  intros t d1 Et S1. subst t. cbv beta.
  destruct (SysState.sysm_unlink (zt_sys (d_t d0))) as [r s'] eqn:EU.
  eapply (putSW _ _ _ d0 d1 _ S1); [apply sw_set_sysS; exact (sysm_unlink_wfS _ _ _ EU SW0)|]. intros d2 S2.
  unfold DslZlibDS.znote. eapply (noteSW _ _ _ d0 d2 _ S2); [unfold ARM_TICKS_MAX; lia|].
  intros d3 S3. exact (retSW _ _ d0 d3 S3).
Qed.

 
 
 
Definition keeps_sysw_32_stmt : Prop :=
  SysWfD.keeps_sysw (fun d => dinv d /\ arm_room d /\ DPRE d) (@SysArmsS.op_sys_stat PState bptr ps_so set_so_ps).

Lemma keeps_sysw_32 : keeps_sysw_32_stmt.
Proof.
  unfold keeps_sysw_32_stmt. apply keeps_sysw_of_dTS. apply dT_at. intros d0 (D & R & P).
  pose proof (SW_start d0 D R P) as S0. pose proof (DPRE_okg d0 P) as O.
  unfold SysArmsS.op_sys_stat.
  eapply (stepSW_at _ _ 0 0 d0 d0 (fun t => t = d_t d0) _ S0 ltac:(lia) (tget_J d0 D O) TK_tget).
  intros t d1 Et S1. subst t. cbv beta zeta.
  unfold DslZlibDS.znote. eapply (noteSW _ _ _ d0 d1 _ S1); [unfold ARM_TICKS_MAX; lia|].
  intros d2 S2. exact (retSW _ _ d0 d2 S2).
Qed.

 
 
 
Definition keeps_sysw_28_stmt : Prop :=
  SysWfD.keeps_sysw (fun d => dinv d /\ arm_room d /\ DPRE d) (@SysArmsS.op_sys_plan PState bptr ps_so set_so_ps).

Lemma keeps_sysw_28 : keeps_sysw_28_stmt.
Proof.
  unfold keeps_sysw_28_stmt. apply keeps_sysw_of_dTS. apply dT_at. intros d0 (D & R & P).
  pose proof (SW_start d0 D R P) as S0.
  unfold SysArmsS.op_sys_plan.
  eapply (stepSW _ _ 0 _ d0 d0 _ _ S0 ltac:(lia) (choice_J 7) (TK_choice 7)). intros k d1 _ S1.
  eapply (stepSW _ _ 0 _ d0 d1 _ _ S1 ltac:(lia) (take_J _) (TK_take _)). intros e d2 [He _] S2.
  pose proof S2 as (((D2 & O2 & _) & _) & SW2).
  eapply (stepSW_at _ _ 0 _ d0 d2 (fun t => t = d_t d2) _ S2 ltac:(lia) (tget_J d2 D2 O2) TK_tget).
  intros t d3 Et S3. subst t. cbv beta.
  eapply (putSW _ _ _ d0 d3 _ S3); [apply sw_set_sysS; apply sysm_plan_wfS; [exact SW2| lia| lia| exact He]|].
  intros d4 S4.
  unfold DslZlibDS.zreport, dsl_report. eapply (noteSW _ _ _ d0 d4 _ S4); [unfold ARM_TICKS_MAX; lia|].
  intros d5 S5. exact (retSW _ _ d0 d5 S5).
Qed.

 
 
 
Definition keeps_sysw_29_stmt : Prop :=
  SysWfD.keeps_sysw (fun d => dinv d /\ arm_room d /\ DPRE d) (@SysArmsS.op_file_set PState bptr ps_so set_so_ps).

Lemma keeps_sysw_29 : keeps_sysw_29_stmt.
Proof.
  unfold keeps_sysw_29_stmt. apply keeps_sysw_of_dTS. apply dT_at. intros d0 (D & R & P).
  pose proof (SW_start d0 D R P) as S0.
  unfold SysArmsS.op_file_set.
  eapply (stepSW _ _ 0 _ d0 d0 _ _ S0 ltac:(lia) (choice_J 4) (TK_choice 4)). intros src d1 _ S1.
  eapply (dT_bind _ _ _ (fun po d2 => SW 0 d0 d2 /\ forall p, po = Some p -> Forall (fun b => 0 <= b < 256) p)).
  - destruct (src =? 0)%N; [| destruct (src =? 1)%N].
    + eapply (stepSW _ _ 0 _ d0 d1 _ _ S1 ltac:(lia) (take_J _) (TK_take _)). intros e d2 [He _] S2.
      apply dT_ret. intros d ->. split; [exact S2| intros p E; injection E as <-; exact He].
    + eapply (stepSW _ _ 0 _ d0 d1 _ _ S1 ltac:(lia) (bounded_J _) (TK_bounded _)). intros n d2 _ S2.
      destruct (n =? 0)%N.
      * apply dT_ret. intros d ->. split; [exact S2| intros p E; injection E as <-; constructor].
      * eapply (stepSW _ _ 0 _ d0 d2 _ _ S2 ltac:(lia) (fill_J _) (TK_fill _)). intros bs d3 [Hb _] S3.
        apply dT_ret. intros d ->. split; [exact S3| intros p E; injection E as <-; exact Hb].
    + eapply (stepSW _ _ 0 _ d0 d1 _ _ S1 ltac:(lia) (hget_J _) (TK_hget _)). intros w d2 Hw S2.
      apply dT_ret. intros d ->. split; [exact S2|]. intros p E.
      destruct w as [[slot e]|]; [| discriminate E].
      destruct (h_p e) as [o|] eqn:Eo; [| discriminate E]. injection E as <-.
      apply bytes_ok_ltakeN. exact (proj2 (Hw slot e eq_refl) o Eo).
  - intros po. apply dT_at. intros d2 [S2 Hpo]. destruct po as [p|]; [| exact (retSW _ _ d0 d2 S2)].
    pose proof S2 as (((D2 & O2 & _) & _) & SW2).
    eapply (stepSW_at _ _ 0 _ d0 d2 (fun t => t = d_t d2) _ S2 ltac:(lia) (tget_J d2 D2 O2) TK_tget).
    intros t d3 Et S3. subst t. cbv beta.
    destruct (SysState.sysm_file_set (zt_sys (d_t d2)) p (Z.of_nat (length p)) false) as [r s'] eqn:EF.
    eapply (putSW _ _ _ d0 d3 _ S3); [apply sw_set_sysS; exact (sysm_file_set_wfS _ _ _ _ _ _ EF SW2 ltac:(lia) (Hpo p eq_refl))|].
    intros d4 S4.
    destruct (negb (r =? 0)); [exact (retSW _ _ d0 d4 S4)|].
    unfold DslZlibDS.znote. eapply (noteSW _ _ _ d0 d4 _ S4); [unfold ARM_TICKS_MAX; lia|].
    intros d5 S5. exact (retSW _ _ d0 d5 S5).
Qed.

 
 
 
Definition keeps_sysw_34_stmt : Prop :=
  SysWfD.keeps_sysw (fun d => dinv d /\ arm_room d /\ DPRE d) (@SysArmsS.op_fd_close PState bptr ps_so set_so_ps).

Lemma keeps_sysw_34 : keeps_sysw_34_stmt.
Proof.
  unfold keeps_sysw_34_stmt. apply keeps_sysw_of_dTS. apply dT_at. intros d0 (D & R & P).
  pose proof (SW_start d0 D R P) as S0.
  unfold SysArmsS.op_fd_close.
  eapply (stepSW _ _ 0 _ d0 d0 _ _ S0 ltac:(lia) (hget_J _) (TK_hget _)). intros w d1 _ S1.
  destruct w as [[slot e]|]; [destruct (h_p e) as [o|]|]; cbv zeta; [| exact (retSW _ _ d0 d1 S1)| exact (retSW _ _ d0 d1 S1)].
  pose proof S1 as (((D1 & O1 & _) & _) & SW1).
  eapply (stepSW_at _ _ 0 _ d0 d1 (fun t => t = d_t d1) _ S1 ltac:(lia) (tget_J d1 D1 O1) TK_tget).
  intros t d2 Et S2. subst t. cbv beta.
  destruct (SysState.sysm_close (zt_sys (d_t d1)) 0 (h_n e)) as [[r e'] s'] eqn:EC.
  eapply (putSW _ _ _ d0 d2 _ S2); [apply sw_set_errnoS; apply sw_set_sysS; exact (sysm_close_wfS _ _ _ _ _ _ EC SW1)|].
  intros d3 S3. cbv zeta.
  apply dT_modify_bind. cbv beta.
  assert (S4 : SW (0 + 0) d0 (sd_h d3 (DslZlibS.forget_fd (match o with ZO_fd x => x | _ => h_n e end) (d_h d3)))).
  { split; [exact (DinvSysS.forget_fdW _ d0 d3 _ (proj1 S3))| destruct d3; exact (proj2 S3)]. }
  unfold DslZlibDS.znote. eapply (noteSW _ _ _ d0 _ _ S4); [unfold ARM_TICKS_MAX; lia|].
  intros d5 S5. exact (retSW _ _ d0 d5 S5).
Qed.

 
 
 
Definition keeps_sysw_30_stmt : Prop :=
  GzCloseRunS.gzclose_run_stmt ->
  SysWfD.keeps_sysw (fun d => dinv d /\ arm_room d /\ DPRE d) (@SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps).

Lemma keeps_sysw_30 : keeps_sysw_30_stmt.
Proof.
  unfold keeps_sysw_30_stmt. intros RUN.
  apply keeps_sysw_of_dTS. apply dT_at. intros d0 (D & R & P).
  pose proof (SW_start d0 D R P) as S0.
  unfold SysArmsS.op_file_get.
  eapply (stepSW _ _ 0 _ d0 d0 _ _ S0 ltac:(lia) (choice_J 2) (TK_choice 2)). intros c d1 _ S1. cbv zeta.
  pose proof S1 as (((D1 & O1 & _) & _) & _).
  eapply (stepSW_at _ _ 0 _ d0 d1 (fun t => t = d_t d1) _ S1 ltac:(lia) (tget_J d1 D1 O1) TK_tget).
  intros t d2 Et S2. subst t. cbv beta zeta.
  match goal with |- context [SysState.sysm_file_get ?s ?n ?b] => destruct (SysState.sysm_file_get s n b) as [r bs] end.
  unfold DslZlibDS.znote. eapply (noteSW _ _ _ d0 d2 _ S2); [unfold ARM_TICKS_MAX; lia|]. intros d3 S3.
  unfold DslZlibDS.zreport, dsl_report. eapply (noteSW _ _ _ d0 d3 _ S3); [unfold ARM_TICKS_MAX; lia|]. intros d4 S4.
  eapply dT_bind; [exact (keep_capSW _ _ _ _ d0 d4 RUN S4)|].
  intros u. apply dT_ret. intros d H. exact H.
Qed.

 
 
 
Definition keeps_sysw_33_stmt : Prop :=
  GzCloseRunS.gzclose_run_stmt ->
  SysWfD.keeps_sysw (fun d => dinv d /\ arm_room d /\ DPRE d) (@SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps).

Lemma keeps_sysw_33 : keeps_sysw_33_stmt.
Proof.
  unfold keeps_sysw_33_stmt. intros RUN.
  apply keeps_sysw_of_dTS. apply dT_at. intros d0 (D & R & P).
  pose proof (SW_start d0 D R P) as S0.
  unfold SysArmsS.op_fd_open.
  eapply (stepSW _ _ 0 _ d0 d0 _ _ S0 ltac:(lia) (choice_J 3) (TK_choice 3)). intros acc d1 _ S1.
  eapply (stepSW _ _ 0 _ d0 d1 _ _ S1 ltac:(lia) u8_J TK_u8). intros b d2 _ S2. cbv zeta.
  pose proof S2 as (((D2 & O2 & _) & _) & SW2).
  eapply (stepSW_at _ _ 0 _ d0 d2 (fun t => t = d_t d2) _ S2 ltac:(lia) (tget_J d2 D2 O2) TK_tget).
  intros t d3 Et S3. subst t. cbv beta.
  match goal with |- context [SysState.sysm_open ?s ?e ?f] => destruct (SysState.sysm_open s e f) as [[r e'] s'] eqn:EO end.
  eapply (putSW _ _ _ d0 d3 _ S3); [apply sw_set_errnoS; apply sw_set_sysS; exact (sysm_open_wfS _ _ _ _ _ _ EO SW2)|].
  intros d4 S4. cbv zeta.
  unfold DslZlibDS.znote. eapply (noteSW _ _ _ d0 d4 _ S4); [unfold ARM_TICKS_MAX; lia|]. intros d5 S5.
  destruct (r <? 0); [exact (retSW _ _ d0 d5 S5)|].
  pose proof S5 as (((D5 & O5 & _) & _) & SW5).
  eapply (hput_lastS _ _ _ _ d5 _ RUN D5 O5 SW5). intros slot d6 S6. apply dT_ret. intros d ->. exact S6.
Qed.
