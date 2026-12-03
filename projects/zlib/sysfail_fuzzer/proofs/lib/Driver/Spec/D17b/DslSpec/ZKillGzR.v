(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14 DeflInitLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzErrorS StrError GzWrite_m GzCloseM GzRunFacts GzRunBigPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFacts12 ZArmsFactsR MallocPairN.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
 
 
#[local] Abbreviation GHk := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMk A := (ZIface.SM ZHooksS.zgS A).

 
Definition gz_req_nn (e : ZHooksD.zev) : Prop := match e with ZHooksD.ZA _ r => 0 <= r | _ => True end.

 
Definition kgz_nn {A : Type} (m : GHk -> SMk A) : Prop :=
  forall garb gh a gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
    exists es, ZHooksS.gs_log gh' = es ++ ZHooksS.gs_log gh /\ Forall gz_req_nn es.

Ltac kgz_if := match goal with |- context [if ?c then _ else _] => destruct c end.

Lemma kgz_nn_ret : forall {A} (a : A), kgz_nn (fun _ => ZIface.sret a).
Proof.
  intros A a garb gh a' gh' E. unfold ZIface.sret in E. inversion E; subst.
  exists []. split; [reflexivity| constructor].
Qed.

Lemma kgz_nn_bind : forall {A B} (m : GHk -> SMk A) (k : A -> GHk -> SMk B),
  kgz_nn m -> (forall a, kgz_nn (k a)) -> kgz_nn (fun hk => ZIface.sbind (m hk) (fun a => k a hk)).
Proof.
  intros A B m k H1 H2 garb gh b gh2 E. unfold ZIface.sbind in E.
  destruct (GzRunBigPf.mbind_ret_inv _ _ _ E) as ([a gh1] & E1 & E2). cbn [fst snd] in E2.
  destruct (H1 garb gh a gh1 E1) as (es1 & L1 & F1).
  destruct (H2 a garb gh1 b gh2 E2) as (es2 & L2 & F2).
  exists (es2 ++ es1). split; [rewrite L2, L1, app_assoc; reflexivity| apply Forall_app; split; assumption].
Qed.

Lemma kgz_tramp_alloc : forall req garb (gh : ZHooksS.zgS) r gh', 0 <= req ->
  ZHooksS.tramp_alloc req garb gh = Prog.MRet (r, gh') ->
  exists es, ZHooksS.gs_log gh' = es ++ ZHooksS.gs_log gh /\ Forall gz_req_nn es.
Proof.
  intros req garb gh r gh' Hr E. unfold ZHooksS.tramp_alloc in E. cbv beta zeta in E.
  match type of E with context [if ?c then _ else _] => destruct c end; inversion E; subst; clear E;
    cbn [ZHooksS.gs_log ZHooksS.gs_with].
  - exists [ZHooksD.ZD (ZHooksS.gs_tick gh)]. split; [reflexivity| repeat constructor].
  - exists [ZHooksD.ZA (Z.to_N (ZHooksS.gs_tick gh)) req]. split; [reflexivity| constructor; [exact Hr| constructor]].
Qed.

Lemma kgz_land_nn : forall a b, 0 <= b -> 0 <= Z.land a b.
Proof. intros a b Hb. apply Z.land_nonneg. right. exact Hb. Qed.

Lemma kgz_req_zc_nn : forall items size, 0 <= ZHooksD.req_zc items size.
Proof. intros items size. unfold ZHooksD.req_zc, ZIface.mul32, ZIface.wrap32. apply kgz_land_nn. lia. Qed.

Lemma kgz_nn_malloc : forall size, 0 <= size -> kgz_nn (fun hk => ZHooksS.gh_malloc hk size).
Proof.
  intros size Hs garb gh a gh' E. rewrite GzRunFacts.hooksS_malloc_eq in E. exact (kgz_tramp_alloc _ _ _ _ _ Hs E).
Qed.

Lemma kgz_nn_zalloc : forall items size, kgz_nn (fun hk => ZIface.zalloc (ZHooksS.gh_z hk) items size).
Proof.
  intros items size garb gh a gh' E. rewrite GzRunFacts.hooksS_zalloc_eq in E.
  exact (kgz_tramp_alloc _ _ _ _ _ (kgz_req_zc_nn items size) E).
Qed.

Lemma kgz_nn_free : forall b, kgz_nn (fun hk => ZHooksS.gh_free hk b).
Proof.
  intros b garb gh a gh' E. rewrite GzRunFacts.hooksS_free_eq in E. unfold ZHooksS.tramp_free in E.
  inversion E; subst. exists [ZHooksD.ZF b]. split; [reflexivity| repeat constructor].
Qed.

Lemma kgz_nn_zfree : forall b, kgz_nn (fun hk => ZIface.zfree (ZHooksS.gh_z hk) b).
Proof.
  intros b garb gh a gh' E. rewrite GzRunFacts.hooksS_zfree_eq in E. unfold ZHooksS.tramp_free in E.
  inversion E; subst. exists [ZHooksD.ZF b]. split; [reflexivity| repeat constructor].
Qed.

Lemma kgz_nn_errno : kgz_nn (fun hk => ZHooksS.gh_errno hk).
Proof.
  intros garb gh a gh' E. rewrite GzRunFacts.hooksS_errno_eq in E. inversion E; subst.
  exists []. split; [reflexivity| constructor].
Qed.

Lemma kgz_nn_set_errno : forall v, kgz_nn (fun hk => ZHooksS.gh_set_errno hk v).
Proof.
  intros v garb gh a gh' E. rewrite GzRunFacts.hooksS_set_errno_eq in E. inversion E; subst.
  exists []. split; [reflexivity| constructor].
Qed.

Lemma kgz_nn_write : forall fd bs, kgz_nn (fun hk => ZHooksS.gh_write hk fd bs).
Proof.
  intros fd bs garb gh a gh' E. rewrite GzRunFacts.hooksS_write_eq in E. unfold ZHooksS.sys_step in E.
  cbv beta zeta in E. destruct (_ : _ * _ * _) as [[? ?] ?] in E; inversion E; subst; cbn [ZHooksS.gs_log ZHooksS.gs_with].
  exists []. split; [reflexivity| constructor].
Qed.

Lemma kgz_nn_close : forall fd, kgz_nn (fun hk => ZHooksS.gh_close hk fd).
Proof.
  intros fd garb gh a gh' E. rewrite GzRunFacts.hooksS_close_eq in E. unfold ZHooksS.sys_step in E.
  cbv beta zeta in E. destruct (_ : _ * _ * _) as [[? ?] ?] in E; inversion E; subst; cbn [ZHooksS.gs_log ZHooksS.gs_with].
  exists []. split; [reflexivity| constructor].
Qed.

 
Lemma kgz_nn_msg_free : forall g, kgz_nn (fun hk => GzErrorS.gz_msg_free_h hk g).
Proof. intros g. unfold GzErrorS.gz_msg_free_h. destruct (GzStateS.gz_msg_freed g); [apply kgz_nn_free| apply kgz_nn_ret]. Qed.

Lemma kgz_nn_gzerr : forall g err msg, kgz_nn (fun hk => GzErrorS.gz_error_h hk g err msg).
Proof.
  intros g err msg. unfold GzErrorS.gz_error_h.
  apply kgz_nn_bind; [apply kgz_nn_msg_free| intros _].
  destruct msg as [s|].
  - kgz_if; [apply kgz_nn_ret|].
    apply kgz_nn_bind; [apply kgz_nn_malloc; unfold GzStateS.gz_msg_size; lia| intros r; apply kgz_nn_ret].
  - apply kgz_nn_ret.
Qed.

 
Lemma kgz_nn_try_free : forall o, kgz_nn (fun hk => Deflate.try_free (ZHooksS.gh_z hk) o).
Proof. intros o. unfold Deflate.try_free. destruct o; [apply kgz_nn_zfree| apply kgz_nn_ret]. Qed.

Lemma kgz_nn_end_core : forall s, kgz_nn (fun hk => Deflate.deflateEnd_core (ZHooksS.gh_z hk) s).
Proof.
  intros s. unfold Deflate.deflateEnd_core.
  do 4 (apply kgz_nn_bind; [apply kgz_nn_try_free| intros _]).
  apply kgz_nn_bind; [apply kgz_nn_zfree| intros _]. apply kgz_nn_ret.
Qed.

Lemma kgz_nn_dinit14 : forall zc level strategy,
  kgz_nn (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk) zc level 8 31 8 strategy).
Proof.
  intros zc level strategy. unfold Api14.deflateInit2_14_m.
  kgz_if; [apply kgz_nn_ret|].
  unfold Api14.dinit14_body.
  apply kgz_nn_bind; [apply kgz_nn_zalloc| intros r0]. destruct r0 as [[b0 f0]|]; [| apply kgz_nn_ret].
  unfold Api14.dinit14_k1.
  apply kgz_nn_bind; [apply kgz_nn_zalloc| intros rw]. unfold Api14.dinit14_k2.
  apply kgz_nn_bind; [apply kgz_nn_zalloc| intros rp]. unfold Api14.dinit14_k3.
  apply kgz_nn_bind; [apply kgz_nn_zalloc| intros rh]. unfold Api14.dinit14_k4.
  apply kgz_nn_bind; [apply kgz_nn_zalloc| intros rb]. unfold Api14.dinit14_k5.
  repeat match goal with
         | |- context [DeflateState.ds_window_blk ?s] => destruct (DeflateState.ds_window_blk s)
         | |- context [DeflateState.ds_prev_blk ?s] => destruct (DeflateState.ds_prev_blk s)
         | |- context [DeflateState.ds_head_blk ?s] => destruct (DeflateState.ds_head_blk s)
         | |- context [DeflateState.ds_pending_buf_blk ?s] => destruct (DeflateState.ds_pending_buf_blk s)
         end;
    try (destruct (Api14.deflateReset14 _); apply kgz_nn_ret);
    (apply kgz_nn_bind; [apply kgz_nn_end_core| intros _; apply kgz_nn_ret]).
Qed.

 
Lemma kgz_nn_write0 : forall g bs, kgz_nn (fun hk => GzWrite_m.write0 hk g bs).
Proof.
  intros g bs. unfold GzWrite_m.write0.
  apply kgz_nn_bind; [apply kgz_nn_set_errno| intros _].
  apply kgz_nn_bind; [apply kgz_nn_write| intros r]. apply kgz_nn_ret.
Qed.

Lemma kgz_nn_wr_direct : forall fuel g ext, kgz_nn (fun hk => GzWrite_m.wr_direct hk fuel g ext).
Proof.
  induction fuel as [|f IH]; intros g ext; cbn [GzWrite_m.wr_direct]; [apply kgz_nn_ret|].
  kgz_if; [apply kgz_nn_ret|].
  apply kgz_nn_bind; [apply kgz_nn_write0| intros [r g1]].
  kgz_if; [apply kgz_nn_ret|].
  destruct (GzWrite_m.in_adv g1 ext r) as [g2 e2]. apply IH.
Qed.

Lemma kgz_nn_wr_out : forall fuel g, kgz_nn (fun hk => GzWrite_m.wr_out hk fuel g).
Proof.
  induction fuel as [|f IH]; intros g; cbn [GzWrite_m.wr_out]; [apply kgz_nn_ret|].
  kgz_if; [| apply kgz_nn_ret].
  apply kgz_nn_bind; [apply kgz_nn_write0| intros [r g1]].
  kgz_if; [apply kgz_nn_ret| apply IH].
Qed.

Lemma kgz_nn_dloop : forall fuel g ext flush ret, kgz_nn (fun hk => GzWrite_m.dloop hk fuel g ext flush ret).
Proof.
  induction fuel as [|f IH]; intros g ext flush ret; cbn [GzWrite_m.dloop]; [apply kgz_nn_ret|].
  apply kgz_nn_bind.
  { kgz_if; [apply kgz_nn_wr_out| apply kgz_nn_ret]. }
  intros [ok g1]. kgz_if; [apply kgz_nn_ret|].
  match goal with |- context [GzWrite_m.defl_step ?gg ext flush] => destruct (GzWrite_m.defl_step gg ext flush) as [[[g3 e3] rc] made] end.
  kgz_if; [apply kgz_nn_ret|].
  kgz_if; [apply kgz_nn_ret| apply IH].
Qed.

Lemma kgz_nn_werr : forall g, kgz_nn (fun hk => GzWrite_m.werr hk (GzErrorS.gz_error_h hk) StrError.strerror_m g).
Proof.
  intros g. unfold GzWrite_m.werr.
  apply kgz_nn_bind; [apply kgz_nn_errno| intros e]. apply kgz_nn_gzerr.
Qed.

Lemma kgz_nn_err_ret : forall g0 err msg,
  kgz_nn (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g0 err msg) (fun g1 => ZIface.sret (-1, g1))).
Proof. intros g0 err msg. apply kgz_nn_bind; [apply kgz_nn_gzerr| intros g1; apply kgz_nn_ret]. Qed.

Lemma kgz_nn_init : forall g, kgz_nn (fun hk => GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g).
Proof.
  intros g. unfold GzWrite_m.gz_init_m. cbv zeta.
  apply kgz_nn_bind; [apply kgz_nn_malloc; apply kgz_land_nn; vm_compute; discriminate| intros ri].
  destruct ri as [[bi fi]|]; [| apply kgz_nn_err_ret].
  kgz_if; [apply kgz_nn_ret|].
  apply kgz_nn_bind; [apply kgz_nn_malloc; apply kgz_land_nn; vm_compute; discriminate| intros ro].
  destruct ro as [[bo fo]|].
  2:{ apply kgz_nn_bind; [apply kgz_nn_free| intros _]. apply kgz_nn_err_ret. }
  apply kgz_nn_bind; [apply kgz_nn_dinit14| intros [od zr]]. destruct od as [ds|].
  - kgz_if; [apply kgz_nn_ret|].
    apply kgz_nn_bind; [apply kgz_nn_free| intros _]. apply kgz_nn_bind; [apply kgz_nn_free| intros _]. apply kgz_nn_err_ret.
  - apply kgz_nn_bind; [apply kgz_nn_free| intros _]. apply kgz_nn_bind; [apply kgz_nn_free| intros _]. apply kgz_nn_err_ret.
Qed.

Lemma kgz_nn_comp_tail : forall g ext flush,
  kgz_nn (fun hk => GzWrite_m.gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush).
Proof.
  intros g ext flush. unfold GzWrite_m.gz_comp_tail.
  kgz_if; [apply kgz_nn_ret|].
  apply kgz_nn_bind; [apply kgz_nn_dloop| intros [[co g2] e2]].
  destruct co as [|ret|].
  - apply kgz_nn_ret.
  - apply kgz_nn_bind; [apply kgz_nn_errno| intros e]. apply kgz_nn_bind; [apply kgz_nn_gzerr| intros g4; apply kgz_nn_ret].
  - apply kgz_nn_bind; [apply kgz_nn_gzerr| intros g4; apply kgz_nn_ret].
Qed.

Lemma kgz_nn_comp_x : forall g ext flush,
  kgz_nn (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush).
Proof.
  intros g ext flush. unfold GzWrite_m.gz_comp_x.
  apply kgz_nn_bind.
  { kgz_if; [apply kgz_nn_init| apply kgz_nn_ret]. }
  intros [r0 g1]. cbv zeta.
  kgz_if; [apply kgz_nn_ret|].
  kgz_if.
  - apply kgz_nn_bind; [apply kgz_nn_wr_direct| intros [[ok g2] e2]]. destruct ok.
    + apply kgz_nn_ret.
    + apply kgz_nn_bind; [apply kgz_nn_werr| intros g3; apply kgz_nn_ret].
  - kgz_if.
    + apply kgz_nn_comp_tail.
    + kgz_if.
      * apply kgz_nn_comp_tail.
      * apply kgz_nn_bind; [apply kgz_nn_comp_tail| intros [[r1 g3] e3]].
        kgz_if; [apply kgz_nn_ret| apply kgz_nn_comp_tail].
Qed.

Lemma kgz_nn_comp_m : forall g flush,
  kgz_nn (fun hk => GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush).
Proof.
  intros g flush. unfold GzWrite_m.gz_comp_m.
  apply kgz_nn_bind; [apply kgz_nn_comp_x| intros [[r g1] e]; apply kgz_nn_ret].
Qed.

Lemma kgz_nn_zero_loop : forall fuel first g,
  kgz_nn (fun hk => GzWrite_m.zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel first g).
Proof.
  induction fuel as [|f IH]; intros first g; cbn [GzWrite_m.zero_loop]; [apply kgz_nn_ret|]. cbv zeta.
  apply kgz_nn_bind; [apply kgz_nn_comp_m| intros [r g2]].
  kgz_if; [apply kgz_nn_ret|].
  kgz_if; [apply kgz_nn_ret| apply IH].
Qed.

Lemma kgz_nn_zero : forall g, kgz_nn (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g).
Proof.
  intros g. unfold GzWrite_m.gz_zero_m.
  apply kgz_nn_bind.
  { kgz_if; [apply kgz_nn_init| apply kgz_nn_ret]. }
  intros [r0 g1]. kgz_if; [apply kgz_nn_ret|].
  apply kgz_nn_bind.
  { kgz_if; [apply kgz_nn_ret| apply kgz_nn_comp_m]. }
  intros [r1 g2]. kgz_if; [apply kgz_nn_ret| apply kgz_nn_zero_loop].
Qed.

 
Lemma kgz_nn_free_buf : forall o, kgz_nn (fun hk => GzCloseM.gzc_free_buf hk o).
Proof. intros [[b x]|]; unfold GzCloseM.gzc_free_buf; [apply kgz_nn_free| apply kgz_nn_ret]. Qed.

Lemma kgz_nn_strm_end : forall s, kgz_nn (fun hk => GzCloseM.gzc_strm_end hk s).
Proof.
  intros s. unfold GzCloseM.gzc_strm_end. destruct s as [|z ds|z st].
  - apply kgz_nn_ret.
  - apply kgz_nn_bind; [| intros _; apply kgz_nn_ret].
    unfold Deflate.deflateEnd_m. kgz_if; [apply kgz_nn_ret|].
    apply kgz_nn_bind; [apply kgz_nn_end_core| intros rc; apply kgz_nn_ret].
  - apply kgz_nn_bind; [| intros _; apply kgz_nn_ret].
    unfold Inflate.inflateEnd_m. kgz_if; [apply kgz_nn_ret|].
    apply kgz_nn_bind.
    { match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end;
        [apply kgz_nn_zfree| apply kgz_nn_ret]. }
    intros _. apply kgz_nn_bind; [apply kgz_nn_zfree| intros _; apply kgz_nn_ret].
Qed.

Lemma kgz_nn_close_r : forall g, kgz_nn (fun hk => GzCloseM.gzclose_r_m hk g).
Proof.
  intros g. unfold GzCloseM.gzclose_r_m.
  apply kgz_nn_bind.
  { kgz_if; [apply kgz_nn_ret|].
    apply kgz_nn_bind; [apply kgz_nn_strm_end| intros _].
    apply kgz_nn_bind; [apply kgz_nn_free_buf| intros _]. apply kgz_nn_free_buf. }
  intros _. apply kgz_nn_bind; [apply kgz_nn_msg_free| intros _].
  apply kgz_nn_bind; [apply kgz_nn_free| intros _].
  apply kgz_nn_bind; [apply kgz_nn_close| intros r].
  apply kgz_nn_bind; [apply kgz_nn_free| intros _]. apply kgz_nn_ret.
Qed.

Lemma kgz_nn_close_w : forall g, kgz_nn (fun hk => GzCloseM.gzclose_w_m hk g).
Proof.
  intros g. unfold GzCloseM.gzclose_w_m, GzCloseM.gzc_zero, GzCloseM.gzc_comp.
  apply kgz_nn_bind.
  { kgz_if; [apply kgz_nn_ret|]. apply kgz_nn_bind; [apply kgz_nn_zero| intros rz; apply kgz_nn_ret]. }
  intros [ret0 g1]. cbv beta iota zeta.
  apply kgz_nn_bind; [apply kgz_nn_comp_m| intros [c g2]]. cbv beta iota zeta.
  apply kgz_nn_bind.
  { kgz_if; [apply kgz_nn_ret|].
    apply kgz_nn_bind; [| intros _; apply kgz_nn_free_buf].
    kgz_if; [| apply kgz_nn_ret].
    apply kgz_nn_bind; [apply kgz_nn_strm_end| intros _; apply kgz_nn_free_buf]. }
  intros _. apply kgz_nn_bind; [apply kgz_nn_msg_free| intros _].
  apply kgz_nn_bind; [apply kgz_nn_free| intros _].
  apply kgz_nn_bind; [apply kgz_nn_close| intros r].
  apply kgz_nn_bind; [apply kgz_nn_free| intros _]. apply kgz_nn_ret.
Qed.

Lemma kgz_nn_gzclose : forall g, kgz_nn (fun hk => GzCloseM.gzclose_m hk g).
Proof.
  intros g. unfold GzCloseM.gzclose_m.
  kgz_if; [apply kgz_nn_close_r|]. kgz_if; [apply kgz_nn_close_w| apply kgz_nn_ret].
Qed.

 
Theorem gzclose_log_req_nn : forall garb g gh a gh',
  GzCloseM.gzclose_m (ZHooksS.hooksS garb) g gh = Prog.MRet (a, gh') ->
  Forall gz_req_nn (ZHooksS.gs_log gh) -> Forall gz_req_nn (ZHooksS.gs_log gh').
Proof.
  intros garb g gh a gh' E F. destruct (kgz_nn_gzclose g garb gh a gh' E) as (es & L & Fe).
  rewrite L. apply Forall_app. split; assumption.
Qed.

 
 
 
Section LiftRB.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

 
Definition QMo (X : list (P1 * P2 * Z)) (n : Z) (r1 : option P1) (r2 : option P2) : rel S1 S2 :=
  match r1, r2 with
  | Some p, Some q => RX ((p, q, n) :: X)
  | None, None => fun _ _ _ _ => True
  | _, _ => fun _ _ _ _ => False
  end.
Hypothesis HMall : forall X n, 0 <= n -> rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QMo X n).
Hypothesis HCAPT : forall live A B E, CAP live A B E.

#[local] Abbreviation T := zt.
#[local] Abbreviation H := zobj.
#[local] Abbreviation W := (dstate (P1 * P2) zt zobj).
#[local] Abbreviation RSD := (RSimD.RSD (CAP:=CAP) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDat := (RSimD.RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RW := (RSimD.RW (CAP:=CAP) RX).
#[local] Abbreviation rsim := (RSim.rsim step1 step2 nexit nexit Phi1 Phi2).



Lemma replayD_RA : forall (l : list ZHooksD.zev), Forall gz_req_nn l -> forall E (w : W),
  RSDat E w (ZHooksD.replayD malloc1 free1 (T:=T) (H:=H) l) (ZHooksD.replayD malloc2 free2 l)
        (fun (_ : W) (a1 a2 : unit) => a1 = a2).
Proof.
  induction l as [|e l IH]; intros Hok E w; cbn [ZHooksD.replayD].
  - apply RSDat_retg. reflexivity.
  - apply Forall_cons_iff in Hok as [He Hl]. destruct e as [b req| tick| b]; cbn [gz_req_nn] in He.
    + unfold RSimD.RSDat. unfold bindD at 1. unfold bindD at 2. unfold liftP.
      eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 =>
          snd r1 = dmap fst w /\ snd r2 = dmap snd w /\
          match fst r1, fst r2 with
          | Some p, Some q => RW E (ZArmsFactsR.wpushb b p q req w) s1 mo1 s2 mo2
          | None, None => True
          | _, _ => False
          end).
      * eapply rsim_pre; [| intros s1 mo1 s2 mo2 [HX HC]; exact (conj HC HX)].
        apply rsim_pure. intros HC.
        eapply rsim_bind.
        { apply (HMall (wblocks w ++ E) req He). }
        intros r1 r2. apply rsim_ret. intros s1 mo1 s2 mo2 HQ. cbn [Datatypes.fst Datatypes.snd].
        split; [reflexivity|]. split; [reflexivity|].
        destruct r1 as [p|], r2 as [q|]; cbn [QMo] in HQ; [| destruct HQ| destruct HQ| exact I].
        cbv beta iota. unfold RSimD.RW. split.
        -- unfold wblocks, ZArmsFactsR.wpushb. cbn [d_arena d_blocks sd_blocks map Datatypes.snd].
           eapply HXperm; [| exact HQ]. rewrite <- !app_assoc. cbn. apply Permutation_middle.
        -- apply HCAPT.
      * intros [r1 d1] [r2 d2]. cbn [Datatypes.fst Datatypes.snd]. apply rsim_pure. intros ->. apply rsim_pure. intros ->.
        destruct r1 as [p|], r2 as [q|]; [| apply rsim_false| apply rsim_false| apply rsim_munr].
        apply (rsim_extm _ _ _ _ _ _ (ZHooksD.replayD malloc1 free1 l (dmap fst (ZArmsFactsR.wpushb b p q req w))) _
                 (ZHooksD.replayD malloc2 free2 l (dmap snd (ZArmsFactsR.wpushb b p q req w))));
          [intros s; reflexivity| intros s; reflexivity|].
        eapply rsim_pre; [apply (IH Hl E (ZArmsFactsR.wpushb b p q req w))| intros s1 mo1 s2 mo2 HR; exact HR].
    + exact (IH Hl E w).
    + apply RSDat_getD_bind. rewrite !d_blocks_dmap, !ZArmsFactsR.blk_lookup_map.
      destruct (ZHooksD.blk_lookup b (d_blocks w)) as [[[p q] n]|] eqn:HL; cbn [Datatypes.fst Datatypes.snd];
        [| exact (IH Hl E w)].
      unfold RSimD.RSDat. unfold bindD at 1. unfold bindD at 2. unfold liftP.
      eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 =>
          snd r1 = dmap fst w /\ snd r2 = dmap snd w /\ RW E (ZArmsFactsR.wremb b w) s1 mo1 s2 mo2).
      * eapply rsim_bind;
          [exact (ZArmsFactsR.free_pair_R step1 step2 Phi1 Phi2 free1 free2 RX HXperm CL HF b p q n E w HL)|].
        intros [] []. apply rsim_ret. intros s1 mo1 s2 mo2 HR. cbn [Datatypes.fst Datatypes.snd]. auto.
      * intros [[] d1] [[] d2]. cbn [Datatypes.fst Datatypes.snd]. apply rsim_pure. intros ->. apply rsim_pure. intros ->.
        apply (rsim_extm _ _ _ _ _ _ (ZHooksD.replayD malloc1 free1 l (dmap fst (ZArmsFactsR.wremb b w))) _
                 (ZHooksD.replayD malloc2 free2 l (dmap snd (ZArmsFactsR.wremb b w)))).
        -- intros s. unfold bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, modifyD.
           rewrite Monad.mbind_mret. cbn [Datatypes.fst Datatypes.snd].
           unfold ZArmsFactsR.wremb. rewrite d_blocks_dmap, ZArmsFactsR.blk_remove_map, ZArmsFactsR.sd_blocks_dmap'. reflexivity.
        -- intros s. unfold bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, modifyD.
           rewrite Monad.mbind_mret. cbn [Datatypes.fst Datatypes.snd].
           unfold ZArmsFactsR.wremb. rewrite d_blocks_dmap, ZArmsFactsR.blk_remove_map, ZArmsFactsR.sd_blocks_dmap'. reflexivity.
        -- eapply rsim_pre; [apply (IH Hl E (ZArmsFactsR.wremb b w))| intros s1 mo1 s2 mo2 HR; exact HR].
Qed.



Theorem zliftS_RA {A} (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) :
  (forall t sc cf sy er a g', m (ZHooksS.hooksS garb) (ZHooksS.mkGS t sc cf sy er []) = Prog.MRet (a, g') ->
     Forall gz_req_nn (ZHooksS.gs_log g')) ->
  forall E (w : W), RSDat E w (@ZHooksS.zliftS S1 P1 malloc1 free1 A garb m) (@ZHooksS.zliftS S2 P2 malloc2 free2 A garb m)
                          (fun (_ : W) (a1 a2 : A) => a1 = a2).
Proof.
  intros Hreq E w. unfold ZHooksS.zliftS. apply RSDat_getD_bind. unfold ZHooksS.gs0. autorewrite with rdmap.
  destruct (m (ZHooksS.hooksS garb) (ZHooksS.mkGS (d_alloc_n w) (d_sched32 w) (d_cfg w) (zt_sys (d_t w)) (zt_errno (d_t w)) []))
    as [[a g]| | |] eqn:Hm; try apply RSDat_unr.
  pose proof (Hreq _ _ _ _ _ _ _ Hm) as Hok.
  eapply RSDat_bind.
  { apply (replayD_RA (rev (ZHooksS.gs_log g)) ltac:(apply Forall_rev; exact Hok) E w). }
  intros w' a1 a2 _.
  unfold RSimD.RSDat.
  set (f := fun d : W => sd_alloc_n (sd_t d (zt_set_errno (zt_set_sys (d_t d) (ZHooksS.gs_sys g)) (ZHooksS.gs_errno g)))
                                    (ZHooksS.gs_tick g)).
  apply (rsim_extm _ _ _ _ _ _ (mret (a, dmap fst (f w'))) _ (mret (a, dmap snd (f w'))));
    [intros s; reflexivity| intros s; reflexivity|].
  apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists (f w'). cbn [Datatypes.fst Datatypes.snd].
  splits; [reflexivity| reflexivity| reflexivity| exact HR].
Qed.

 
Theorem zkillD_gz_RB (g : GzStateS.gzst) : RSD (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).
Proof.
  assert (HQ : forall t sc cf sy er a g', GzCloseM.gzclose_m (ZHooksS.hooksS ZHooksD.G0) g (ZHooksS.mkGS t sc cf sy er []) =
                 Prog.MRet (a, g') -> Forall gz_req_nn (ZHooksS.gs_log g')).
  { intros t sc cf sy er a g' E. exact (gzclose_log_req_nn ZHooksD.G0 g _ a g' E (Forall_nil _)). }
  unfold zkillD_gz. intros E w.
  eapply RSDat_bind_eq; [exact (zliftS_RA ZHooksD.G0 (fun hk => GzCloseM.gzclose_m hk g) HQ E w)| intros; apply RSDat_ret].
Qed.
End LiftRB.

 
 
 
 
Lemma malloc_allP : forall X n, 0 <= n ->
  RSim.rsim nstep nstep nexit nexit PhiP PhiP (RXP X) (raw_malloc n) (raw_malloc n) (QMo RXP X n).
Proof.
  intros X n Hn. destruct (Malloc.size_overflows n) eqn:Ov.
  - eapply rsim_post; [exact (MallocPairN.malloc_pairO X n Ov)|]. intros r1 r2 s1 mo1 s2 mo2 [-> ->]. exact I.
  - eapply rsim_post; [exact (MallocPairN.malloc_pairN X n Hn Ov)|]. intros r1 r2 s1 mo1 s2 mo2 HQ.
    destruct r1, r2; cbn in HQ |- *; first [exact HQ| destruct HQ].
Qed.

 
Theorem zkillD_gz_RP (g : GzStateS.gzst) : RSDP (zkillD_gzP g) (zkillD_gzP g).
Proof.
  exact (zkillD_gz_RB nstep nstep PhiP PhiP raw_malloc raw_malloc raw_free raw_free RXP RXP_perm CL_P free_pair
           malloc_allP (fun _ _ _ _ => I) g).
Qed.

 
Theorem zkillD_gz_RPr : forall k, 0 <= k -> forall g : GzStateS.gzst,
  RSimD.RSD (CAP := RSimD.CAPr (CAP:=CAPP) (LROOM:=LROOMP) k) nstep nstep PhiP PhiP RXP (zkillD_gzP g) (zkillD_gzP g).
Proof.
  intros k Hk g.
  exact (zkillD_gz_RB nstep nstep PhiP PhiP raw_malloc raw_malloc raw_free raw_free RXP RXP_perm (RSimD.CL_r CL_P k Hk)
           free_pair malloc_allP (fun _ _ _ _ => conj I I) g).
Qed.
