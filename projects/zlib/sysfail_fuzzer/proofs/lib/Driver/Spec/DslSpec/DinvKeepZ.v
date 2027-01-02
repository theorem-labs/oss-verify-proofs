(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS GzRunFacts GzRunNoWf SysState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
 
 
 
Definition gzlogD (n : Z) {A} (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) : Prop :=
  forall gh a gh', ZHooksS.gs_log gh = [] -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    0 <= ZHooksS.gs_tick gh -> ZHooksS.gs_tick gh + n < 2^31 ->
    m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
    ZHooksS.gs_tick gh <= ZHooksS.gs_tick gh' <= ZHooksS.gs_tick gh + n /\
    (logIdsOK (ZHooksS.gs_tick gh) (ZHooksS.gs_tick gh') (rev (ZHooksS.gs_log gh')) \/ balanced (ZHooksS.gs_log gh')).

 
Definition gzrunE (n : Z) {A} (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) (own gr : list N) : Prop :=
  forall gh, ZHooksS.gs_log gh = [] -> SysState.sys_wf (ZHooksS.gs_sys gh) -> exists a gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh')
    /\ GzRunS.gz_events_ok (ZHooksS.gs_tick gh) own gr (rev (ZHooksS.gs_log gh'))
    /\ ZHooksS.gs_tick gh' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gh')) (ZHooksS.gs_tick gh)
    /\ Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh')) <= n.

Lemma gzlogD_of_events : forall {A} n garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) own gr,
  0 <= n -> gzrunE n garb m own gr -> gzlogD n garb m.
Proof.
  intros A n garb m own gr Hn H gh a gh' Hlog Hwf Ht0 Hr E.
  destruct (H gh Hlog Hwf) as (a0 & g0 & E0 & Ev & Tk & Nt). rewrite E in E0. injection E0 as -> ->.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Tk by lia.
  pose proof (DinvKeepGz.events_ids _ _ _ _ Ev Ht0 ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as [F ND].
  rewrite DinvKeepGz.gz_ntick_rev in F.
  split; [lia| left; split; [rewrite Tk; exact F| exact ND]].
Qed.

 
Lemma gzrunE_of_runS : forall {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) own R,
  GzRunS.gz_runS n j garb m own R -> gzrunE n garb m own [].
Proof.
  intros A n j garb m own R H gh Hlog Hwf. destruct (H gh Hlog Hwf) as (a & gh' & E & _ & _ & Ev & Tk & Nt & _).
  exists a, gh'. auto.
Qed.

 
Lemma gzlogD_of_runL : forall {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) own R,
  0 <= n -> GzRunFacts.gz_runL n j garb m own R -> gzlogD n garb m.
Proof.
  intros A n j garb m own R Hn H gh a gh' Hlog Hwf Ht0 Hr E.
  destruct (H gh Hwf) as (a0 & g0 & es & E0 & Hl & _ & _ & Ev & Tk & Nt & _). rewrite E in E0. injection E0 as -> ->.
  rewrite Hlog, app_nil_r in Hl. unfold GzRunFacts.gz_tick_end in Tk.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Tk by lia.
  pose proof (DinvKeepGz.events_ids _ _ _ _ Ev Ht0 ltac:(lia)) as [F ND].
  rewrite Hl, rev_involutive. split; [lia| left; split; [rewrite Tk; exact F| exact ND]].
Qed.

 
Lemma gzlogD_of_runL_nowf : forall {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) own R,
  0 <= n -> GzRunNoWf.gz_runL_nowf n j garb m own R -> gzlogD n garb m.
Proof.
  intros A n j garb m own R Hn H gh a gh' Hlog _ Ht0 Hr E.
  destruct (H gh) as (a0 & g0 & es & E0 & Hl & _ & _ & Ev & Tk & Nt & _). rewrite E in E0. injection E0 as -> ->.
  rewrite Hlog, app_nil_r in Hl. unfold GzRunFacts.gz_tick_end in Tk.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Tk by lia.
  pose proof (DinvKeepGz.events_ids _ _ _ _ Ev Ht0 ltac:(lia)) as [F ND].
  rewrite Hl, rev_involutive. split; [lia| left; split; [rewrite Tk; exact F| exact ND]].
Qed.

 
Lemma zliftS_J : forall {A} n garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) (d0 : DS), 0 <= n -> gzlogD n garb m ->
  dinv d0 -> OKG d0 -> SysState.sys_wf (zt_sys (d_t d0)) -> d_alloc_n d0 + n < 2^31 ->
  dT (fun d => d = d0) (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m) (fun _ d => MJ n d0 d).
Proof.
  intros A n garb m d0 Hn LOG Hd Ho Hwf Hroom. unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind. cbv beta.
  pose proof (vw_alloc_n _ (di_wf _ Hd)) as Ha. pose proof (dinv_pc d0 Hd) as Hpc.
  destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d0)) as [[a g]|bs k|code|k] eqn:Em; try apply dT_unr.
  destruct (LOG (ZHooksS.gs0 d0) a g eq_refl Hwf ltac:(cbn; lia) ltac:(cbn; lia) Em) as [Ht Hids]. cbn [ZHooksS.gs0 ZHooksS.gs_tick] in Ht, Hids.
  eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & Hl & ->). apply dT_modify_bind. apply dT_ret. intros d ->.
  pose proof (dinv_lift d0 (ZHooksS.gs_log g) ps (ZHooksS.gs_tick g) Hd ltac:(lia) Hl Hids) as D'.
  split; [destruct D' as [W L A' H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn in *; assumption|].
  split; [eapply OKG_eqh; [exact Ho| destruct d0; reflexivity]|].
  destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
Lemma zliftSW : forall {A B} n garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) (g : A -> MDP B) k (d0 d1 : DS) (Q : B -> DS -> Prop),
  W k d0 d1 -> SysState.sys_wf (zt_sys (d_t d1)) -> 0 <= n -> k + n <= ARM_TICKS_MAX -> gzlogD n garb m ->
  (forall a d2, W (k + n) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m) g) Q.
Proof.
  intros A B n garb m g k d0 d1 Q W1 Hwf Hn Hk LOG Hg. pose proof W1 as ((D1 & O1 & F1) & (_ & Han & _) & Hk0).
  eapply (stepW_at _ g n k d0 d1 (fun _ => True) Q W1 Hn).
  - eapply dT_conseq; [apply zliftS_J; [exact Hn| exact LOG| exact D1| exact O1| exact Hwf|]| intros d E; exact E| intros a d M; split; [exact I| exact M]].
    destruct F1. unfold ARM_TICKS_MAX in *. lia.
  - intros a d2 _ W2. exact (Hg a d2 W2).
Qed.

 
 
 
Lemma KB_u32 : KB (@dsl_u32 PState bptr zt zobj).
Proof. unfold dsl_u32, DslPrimD.ret. repeat first [apply KB_u16 | kb_step]. Qed.
Lemma KB_bounded : forall cap, KB (@dsl_bounded PState bptr zt zobj Lz cap).
Proof. intros cap. unfold dsl_bounded, DslPrimD.ret. repeat first [apply KB_u16 | kb_step]. Qed.
Lemma KB_take : forall cap, KB (@dsl_take PState bptr zt zobj Lz cap).
Proof. intros cap. unfold dsl_take. apply KB_bind; [apply KB_bounded| intros want]. apply KB_pure. intros d. reflexivity. Qed.
Lemma KB_cstr : forall cap, KB (dsl_cstr (T:=zt) (H:=zobj) raw_malloc Lz cap).
Proof. intros cap. unfold dsl_cstr. apply KB_bind; [apply KB_take| intros p; apply KB_dup]. Qed.
Lemma KB_buf : forall cap, KB (dsl_buf (T:=zt) (H:=zobj) raw_malloc Lz cap).
Proof. intros cap. unfold dsl_buf, DslPrimD.ret. repeat first [apply KB_bounded | apply KB_zalloc | apply KB_fill | kb_step]. Qed.
Lemma KB_tget : KB (@tget PState bptr zt zobj).
Proof. unfold tget. kb_step. Qed.
Lemma KB_handle_at : forall slot, KB (@handle_at PState bptr zt zobj slot).
Proof. intros slot. unfold handle_at. kb_step. Qed.
Lemma KB_stage : forall cap kind, KB (@stageD PState bptr cap kind).
Proof.
  intros cap kind. unfold stageD, DslPrimD.ret.
  apply KB_bind; [apply KB_choice| intros pick].
  apply KB_bind.
  - destruct (_ && _)%bool; [| apply KB_ret].
    apply KB_bind; [apply KB_hget| intros g]. destruct g as [[s e]|]; [| apply KB_ret].
    destruct (h_p e); cbv zeta; apply KB_ret.
  - intros r. destruct r as [bs|]; [apply KB_ret|].
    destruct (pick =? 1)%N; [apply KB_take|].
    apply KB_bind; [apply KB_bounded| intros n]. destruct (n =? 0)%N; [apply KB_ret| apply KB_fill].
Qed.

 
Lemma stage_J : forall cap kind, JAt 0 (@stageD PState bptr cap kind) (fun bs => Forall (fun b => 0 <= b < 256) bs).
Proof.
  intros cap kind. unfold stageD, DslPrimD.ret. eapply JAt_bind0; [exact (choice_J 3)|]. intros pick _.
  eapply JAt_bind0 with (V := fun r => forall bs, r = Some bs -> Forall (fun b => 0 <= b < 256) bs).
  - destruct (_ && _)%bool.
    + eapply JAt_bind0; [exact (hget_J kind)|]. intros g Hg. destruct g as [[s e]|]; [| apply JAt_ret; discriminate].
      destruct (h_p e) as [o|] eqn:Ep; [| apply JAt_ret; discriminate]. cbv zeta. apply JAt_ret.
      intros bs E. injection E as <-. unfold zfirstn. apply bytes_ok_firstn. exact (proj2 (Hg s e eq_refl) o Ep).
    + apply JAt_ret. discriminate.
  - intros r Hr. destruct r as [bs|]; [apply JAt_ret; exact (Hr bs eq_refl)|].
    destruct (pick =? 1)%N; [eapply JAt_conseq; [exact (take_J cap)| lia| intros a [Ha _]; exact Ha]|].
    eapply JAt_bind0; [exact (bounded_J cap)|]. intros n _. destruct (n =? 0)%N; [apply JAt_ret; constructor|].
    eapply JAt_conseq; [exact (fill_J n)| lia| intros a [Ha _]; exact Ha].
Qed.

 
Definition WK (k : Z) (d0 d : DS) : Prop := W k d0 d /\ (d_blocks d, d_t d) = (d_blocks d0, d_t d0).

Lemma WK_start : forall (d0 : DS), dinv d0 -> OKG d0 -> arm_room d0 -> WK 0 d0 d0.
Proof. intros d0 D O R. split; [exact (W_start d0 D O R)| reflexivity]. Qed.

Lemma WK_sys : forall k (d0 d : DS), WK k d0 d -> SysState.sys_wf (zt_sys (d_t d0)) -> SysState.sys_wf (zt_sys (d_t d)).
Proof. intros k d0 d (_ & E) H. injection E as _ Et. rewrite Et. exact H. Qed.

Lemma stepWK : forall {A B} (m : MDP A) (g : A -> MDP B) j k (d0 d1 : DS) (V : A -> Prop) (Q : B -> DS -> Prop),
  WK k d0 d1 -> 0 <= j -> JAt j m V -> KB m ->
  (forall a d2, V a -> WK (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q (W1 & E1) Hj Hm HB Hg. pose proof W1 as ((D1 & O1 & F1) & R & Hk).
  eapply dT_bind; [apply dT_and; [exact (Hm d1 D1 O1)| eapply dT_conseq; [exact (HB (d_blocks d1, d_t d1))| intros d ->; reflexivity| intros a d E; exact E]]|].
  intros a. apply dT_at. intros d [[Va M2] E2].
  apply Hg; [exact Va|]. split; [split; [exact (MJ_trans k j d0 d1 d (proj1 W1) M2 Hk Hj)| split; [exact R| lia]]| congruence].
Qed.

 
 
 
Lemma hstore_J : forall slot kind p n, 1 <= kind <= 64 -> 0 <= n < 2^64 ->
  hbytes_ok {| h_kind := kind; h_p := Some p; h_n := n |} -> (forall g, p = ZO_gz g -> GzCloseRunS.gzclose_ok g) ->
  JAt 0 (@hstore PState bptr slot kind p n) (fun _ => True).
Proof.
  intros slot kind p n Hk Hn Hb Hg d0 D O. unfold hstore, DslPrimD.modify. apply dT_modify. intros d ->. split; [exact I|].
  split; [| split].
  - apply dinv_set_h; [exact D| rewrite length_set_nthN; exact (vw_h_len _ (di_wf _ D))| | |].
    + rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
    + rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
    + rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| exact Hb].
  - apply OKG_set; [exact O|]. cbn. intros g E. injection E as E. exact (Hg g E).
  - apply mf_set_h; [apply mf_refl; [lia| exact (dinv_pc d0 D)]| lia].
Qed.

 
 
 
Definition TJ (k : Z) (d0 d : DS) : Prop := dinv d /\ mf k d0 d /\ arm_room d0 /\ 0 <= k.

Lemma TJ_of_W : forall k (d0 d : DS), W k d0 d -> TJ k d0 d.
Proof. intros k d0 d ((D & _ & F) & R & Hk). split; [exact D| split; [exact F| split; [exact R| exact Hk]]]. Qed.

Lemma note_upd_T : forall line (d0 : DS), dinv d0 -> d_out_bytes d0 + 239 < 2^63 ->
  dinv (vnote_upd Lz true line d0) /\ mf 1 d0 (vnote_upd Lz true line d0).
Proof.
  intros line d0 Hd Hob. pose proof (zlength_note_clip Lz line) as Hn. pose proof Lz_line_239 as H239.
  assert (Hn0 : 0 <= zlength (note_clip Lz line)) by (unfold zlength; lia).
  pose proof (fnv_fold_range (note_clip Lz line) (d_digest d0) (vw_digest _ (di_wf _ Hd))) as HF.
  pose proof (dinv_pc d0 Hd) as Hpc.
  split.
  - unfold vnote_upd. destruct Hd as [W L A H00 HBY HID]. destruct W.
    destruct (d_terse d0); [| destruct (Z.ltb_spec (Z.of_N (DSL_OUT_MAX Lz)) (d_out_written d0 + zlength (note_clip Lz line)))].
    all: (constructor; [constructor| | | | |]); cbn in *; try assumption; try lia. all: cbv [DSL_OUT_MAX Lz] in *; lia.
  - unfold vnote_upd. destruct d0; cbn -[note_clip Z.ltb Z.add Z.of_N fnv_fold] in *.
    destruct d_terse; [| destruct (Z.ltb_spec (Z.of_N 262144) (d_out_written + zlength (note_clip Lz line)))];
      constructor; cbn -[note_clip Z.add Z.of_N fnv_fold]; try reflexivity; try lia; try (exists []; reflexivity). eexists [_]; reflexivity.
Qed.

Lemma noteT : forall {B} line (g : unit -> MDP B) k (d0 d1 : DS) (Q : B -> DS -> Prop),
  TJ k d0 d1 -> k + 1 <= ARM_TICKS_MAX ->
  (forall d2, TJ (k + 1) d0 d2 -> dT (fun d => d = d2) (g tt) Q) ->
  dT (fun d => d = d1) (bindD (dsl_note ps_so set_so_ps Lz line) g) Q.
Proof.
  intros B line g k d0 d1 Q (D1 & F1 & R & Hk0) Hk Hg. destruct R as (Hpc0 & Han & Hob).
  assert (Hob1 : d_out_bytes d1 + 239 < 2^63) by (destruct F1; unfold ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX in *; lia).
  pose proof (note_upd_T line d1 D1 Hob1) as [D2 F2]. unfold vnote_upd in D2, F2. cbv zeta in D2, F2.
  assert (T2 : forall d2, dinv d2 -> mf 1 d1 d2 -> TJ (k + 1) d0 d2).
  { intros d2 Dd Fd. split; [exact Dd| split; [eapply mf_trans; [exact F1| exact Fd| lia| lia]| split; [split; [exact Hpc0| split; [exact Han| exact Hob]]| lia]]]. }
  unfold dsl_note, dsl_vnote_v, emitD, DslPrimD.ret, DslPrimD.modify. cbv zeta.
  eapply dT_bind with (R := fun _ d => TJ (k + 1) d0 d).
  - apply dT_get_bind. apply dT_modify_bind.
    destruct (d_terse d1) eqn:Et.
    + apply dT_ret. intros d ->. exact (T2 _ D2 F2).
    + destruct (Z.of_N (DSL_OUT_MAX Lz) <? d_out_written d1 + zlength (note_clip Lz line)) eqn:Ec.
      * apply dT_ret. intros d ->. exact (T2 _ D2 F2).
      * apply dT_modify_bind. apply dT_liftP. intros [] d ->. exact (T2 _ D2 F2).
  - intros []. apply dT_at. intros d2 T2'. exact (Hg d2 T2').
Qed.

Lemma retT : forall {A} (a : A) k (d0 d1 : DS), TJ k d0 d1 -> dT (fun d => d = d1) (retD a : MDP A) (fun _ d => dinv d).
Proof. intros A a k d0 d1 (D & _). apply dT_ret. intros d ->. exact D. Qed.

 
Lemma hstoreT : forall {B} slot kind p n (g : unit -> MDP B) k (d0 d1 : DS) (Q : B -> DS -> Prop),
  TJ k d0 d1 -> 1 <= kind <= 64 -> 0 <= n < 2^64 -> hbytes_ok {| h_kind := kind; h_p := Some p; h_n := n |} ->
  (forall d2, TJ k d0 d2 -> dT (fun d => d = d2) (g tt) Q) ->
  dT (fun d => d = d1) (bindD (@hstore PState bptr slot kind p n) g) Q.
Proof.
  intros B slot kind p n g k d0 d1 Q (D & F & R & Hk) Hkind Hn Hb Hg. unfold hstore. apply dT_modify_bind. apply Hg.
  split; [| split; [apply mf_set_h; [exact F| lia]| split; [exact R| exact Hk]]].
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact (vw_h_len _ (di_wf _ D))| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| exact Hb].
Qed.
