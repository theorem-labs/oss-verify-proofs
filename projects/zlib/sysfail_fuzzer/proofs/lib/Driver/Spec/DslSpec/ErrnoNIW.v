(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface Api14 Deflate Inflate DeflateGz GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzErrorRun StrError GzWrite_m GzPut_m GzFlushM
  GzCloseM GzPrintf_m ZHookAgreeS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzWriteArmS GzPutArmsS GzPrintfArmS ArmsGz4951S GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNIKit ErrnoNIPrim ZArmsD ZArmsGen ZArmsGenS
  ZArmsGenS48 ZArmsModelS.
Import ListNotations.
Open Scope Z_scope.

Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ErrnoNIKit.
Module PR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ErrnoNIPrim.
Module AG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHookAgreeS.
Module WM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.

#[local] Abbreviation HS := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation gnst := PR.gnst.
#[local] Abbreviation sm_rel2_same := PR.sm_rel2_same.

 
 
Lemma sm_rel2_absurd : forall {A : Type} (P : Prop) (Q : A -> Prop) (m : ZIface.SM ZHooksS.zgS A),
  (P -> False) -> K.sm_rel2 P Q m m.
Proof. intros A P Q m HF. apply (K.sm_rel2_mono False P Q Q m m (sm_rel2_same Q m)); [exact HF | intros a H; exact H]. Qed.

Lemma gnst_errm : forall g e m al, gnst g -> gnst (gz_error_m g e m al).
Proof. intros g e m al H. destruct (GzErrorRun.gz_error_m_errmsg g e m al) as (e' & m' & -> & _). exact H. Qed.

Lemma gnst_reset_strm : forall g, gnst g -> gnst (WM.reset_strm g).
Proof.
  intros g H. unfold WM.reset_strm. destruct (gz_strm g) as [| z ds | z st]; [exact H | | exact H].
  match goal with |- context [Api14.deflateReset14_m ?a ?b] => destruct (Api14.deflateReset14_m a b) end. exact H.
Qed.

Lemma gnst_defl_step : forall g ext fl g' e rc m, WM.defl_step g ext fl = (g', e, rc, m) -> gnst g -> gnst g'.
Proof.
  intros g ext fl g' e rc m H HG. unfold WM.defl_step in H.
  destruct (gz_strm g) as [| z ds | z st]; [injection H as <- _ _ _; exact HG | | injection H as <- _ _ _; exact HG].
  match type of H with context [DeflateGz.deflate_gm ?a ?b ?c ?d] => destruct (DeflateGz.deflate_gm a b c d) as [ds' zr] end.
  cbv zeta in H. unfold WM.in_adv in H. cbv beta iota in H. injection H as <- _ _ _. exact HG.
Qed.

Ltac dif := match goal with |- K.sm_rel2 _ _ (if ?c then _ else _) _ => destruct c end.

 
 
Ltac fs_go HF :=
  repeat first
    [ apply AG.sm_fsim_ret
    | (apply AG.sm_fsim_zalloc; exact HF)
    | (apply AG.sm_fsim_zfree; exact HF)
    | (apply AG.sm_fsim_bind; [| intros ?])
    | match goal with |- AG.sm_fsim _ (if ?c then _ else _) _ => destruct c end
    | match goal with |- AG.sm_fsim _ (match ?c with _ => _ end) _ => destruct c end
    | progress cbv beta iota zeta ].

Lemma ew_deflinit_uniform : forall zc level method wb ml strat,
  AG.zh_uniform (fun (G : Type) (h : ZIface.zhooks G) => Api14.deflateInit2_14_m h zc level method wb ml strat).
Proof.
  intros zc level method wb ml strat G1 G2 R h1 h2 HF.
  change (AG.sm_fsim R (Api14.deflateInit2_14_m h1 zc level method wb ml strat) (Api14.deflateInit2_14_m h2 zc level method wb ml strat)).
  unfold Api14.deflateInit2_14_m, Api14.dinit14_body, Api14.dinit14_k1, Api14.dinit14_k2, Api14.dinit14_k3,
    Api14.dinit14_k4, Api14.dinit14_k5, Deflate.deflateEnd_core, Deflate.try_free.
  fs_go HF.
Qed.

Lemma ew_deflend_uniform : forall ds zc,
  AG.zh_uniform (fun (G : Type) (h : ZIface.zhooks G) => Deflate.deflateEnd_m h ds zc).
Proof.
  intros ds zc G1 G2 R h1 h2 HF.
  change (AG.sm_fsim R (Deflate.deflateEnd_m h1 ds zc) (Deflate.deflateEnd_m h2 ds zc)).
  unfold Deflate.deflateEnd_m, Deflate.deflateEnd_core, Deflate.try_free. fs_go HF.
Qed.

Lemma ew_inflend_uniform : forall st zc,
  AG.zh_uniform (fun (G : Type) (h : ZIface.zhooks G) => Inflate.inflateEnd_m h st zc).
Proof.
  intros st zc G1 G2 R h1 h2 HF.
  change (AG.sm_fsim R (Inflate.inflateEnd_m h1 st zc) (Inflate.inflateEnd_m h2 st zc)).
  unfold Inflate.inflateEnd_m. fs_go HF.
Qed.

 
 
Lemma ew_errh : forall (P : Prop) g e m, (P -> gnst g) ->
  K.sm_rel2 P (fun g1 => gnst g1) (GzErrorS.gz_error_h HS g e m) (GzErrorS.gz_error_h HS g e m).
Proof.
  intros P g e m HP. unfold GzErrorS.gz_error_h.
  apply (K.sm_rel2_bind P (fun _ => P)).
  - unfold GzErrorS.gz_msg_free_h. destruct (gz_msg_freed g) as [b |].
    + apply K.sm_rel2_tramp_free.
    + apply K.sm_rel2_ret. intros H; exact H.
  - intros _. destruct m as [s |].
    + destruct (e =? Z_MEM_ERROR).
      * apply K.sm_rel2_ret. intros H. apply gnst_errm. exact (HP H).
      * apply (K.sm_rel2_bind P (fun _ => P)); [apply K.sm_rel2_tramp_alloc |].
        intros r. apply K.sm_rel2_ret. intros H. apply gnst_errm. exact (HP H).
    + apply K.sm_rel2_ret. intros H. apply gnst_errm. exact (HP H).
Qed.

Lemma ew_write0 : forall (P : Prop) g bs,
  K.sm_rel2 P (fun _ => False) (WM.write0 HS g bs) (WM.write0 HS g bs).
Proof.
  intros P g bs. unfold WM.write0.
  apply (K.sm_rel2_bind P (fun _ => False)); [apply K.sm_rel2_gh_set_errno |].
  intros _. apply sm_rel2_same.
Qed.

Lemma ew_wr_direct : forall fuel (P : Prop) g ext, (P -> gnst g) ->
  K.sm_rel2 P (fun r => fst (fst r) = true /\ gnst (snd (fst r)))
    (WM.wr_direct HS fuel g ext) (WM.wr_direct HS fuel g ext).
Proof.
  induction fuel as [| f IH]; intros P g ext HP; cbn [WM.wr_direct].
  - apply K.sm_rel2_ret. intros H. split; [reflexivity | exact (HP H)].
  - destruct (gz_avail_in g =? 0).
    + apply K.sm_rel2_ret. intros H. split; [reflexivity | exact (HP H)].
    + apply (K.sm_rel2_bind P (fun _ => False)); [apply ew_write0 |]. intros ?. apply sm_rel2_same.
Qed.

Lemma ew_wr_out : forall fuel (P : Prop) g, (P -> gnst g) ->
  K.sm_rel2 P (fun r => fst r = true /\ gnst (snd r)) (WM.wr_out HS fuel g) (WM.wr_out HS fuel g).
Proof.
  induction fuel as [| f IH]; intros P g HP; cbn [WM.wr_out].
  - apply K.sm_rel2_ret. intros H. split; [reflexivity | exact (HP H)].
  - cbv zeta. dif.
    + apply (K.sm_rel2_bind P (fun _ => False)); [apply ew_write0 |]. intros ?. apply sm_rel2_same.
    + apply K.sm_rel2_ret. intros H. split; [reflexivity | exact (HP H)].
Qed.

Definition dl_ok (r : WM.cout * gzst * list Z) : Prop :=
  match fst (fst r) with WM.CoWrite _ => False | _ => True end /\ gnst (snd (fst r)).

Lemma ew_dloop : forall fuel (P : Prop) g ext flush ret, (P -> gnst g) ->
  K.sm_rel2 P dl_ok (WM.dloop HS fuel g ext flush ret) (WM.dloop HS fuel g ext flush ret).
Proof.
  induction fuel as [| f IH]; intros P g ext flush ret HP; cbn [WM.dloop].
  - apply K.sm_rel2_ret. intros H. split; [exact I | exact (HP H)].
  - cbv zeta. apply (K.sm_rel2_bind P (fun og => fst og = true /\ gnst (snd og))).
    + dif; [apply ew_wr_out; exact HP |]. apply K.sm_rel2_ret. intros H. split; [reflexivity | exact (HP H)].
    + intros [ok g1]. cbn [fst snd negb]. destruct ok; cbn [negb].
      * assert (H1 : (true = true /\ gnst g1) -> gnst (if gz_avail_out g1 =? 0
            then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g1) g1)) else g1)).
        { intros [_ H]. destruct (gz_avail_out g1 =? 0); exact H. }
        revert H1. generalize (if gz_avail_out g1 =? 0
            then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g1) g1)) else g1).
        intros g2 H1.
        destruct (WM.defl_step g2 ext flush) as [[[g3 ext3] rc] made] eqn:DS. cbv beta iota.
        assert (H3 : (true = true /\ gnst g1) -> gnst g3) by (intros H; exact (gnst_defl_step _ _ _ _ _ _ _ DS (H1 H))).
        dif; [apply K.sm_rel2_ret; intros H; split; [exact I | exact (H3 H)] |].
        dif; [apply K.sm_rel2_ret; intros H; split; [exact I | exact (H3 H)] |].
        apply IH. exact H3.
      * apply K.sm_rel2_ret. intros [H _]. discriminate H.
Qed.

 
 
Lemma ew_tail : forall (P : Prop) g ext flush, (P -> gnst g) ->
  K.sm_rel2 P (fun r => gnst (snd (fst r)))
    (WM.gz_comp_tail HS (GzErrorS.gz_error_h HS) StrError.strerror_m g ext flush)
    (WM.gz_comp_tail HS (GzErrorS.gz_error_h HS) StrError.strerror_m g ext flush).
Proof.
  intros P g ext flush HP. unfold WM.gz_comp_tail.
  dif; [apply K.sm_rel2_ret; exact HP |].
  cbv zeta.
  assert (HP' : P -> gnst (if gz_reset g =? 0 then g else gz_set_reset 0 (WM.reset_strm g))).
  { intros H. destruct (gz_reset g =? 0); [exact (HP H) | exact (gnst_reset_strm g (HP H))]. }
  apply (K.sm_rel2_bind P dl_ok); [apply ew_dloop; exact HP' |].
  intros [[co g1] ext1]. unfold dl_ok; cbn [fst snd]. destruct co as [| rt |].
  - apply K.sm_rel2_ret. intros [_ H]. destruct (flush =? WM.ZW_FINISH); exact H.
  - apply sm_rel2_absurd. intros [[] _].
  - apply (K.sm_rel2_bind _ (fun g2 => gnst g2)); [apply ew_errh; intros [_ H]; exact H |].
    intros g2. apply K.sm_rel2_ret. intros H; exact H.
Qed.

Lemma ew_init : forall (P : Prop) g, (P -> gnst g) ->
  K.sm_rel2 P (fun r => gnst (snd r))
    (WM.gz_init_m HS (GzErrorS.gz_error_h HS) g) (WM.gz_init_m HS (GzErrorS.gz_error_h HS) g).
Proof.
  intros P g HP. unfold WM.gz_init_m. cbv zeta.
  apply (K.sm_rel2_bind P (fun _ => P)); [apply K.sm_rel2_tramp_alloc |].
  intros [[bi fi] |]; cbv beta iota zeta.
  2: { apply (K.sm_rel2_bind P (fun g1 => gnst g1)); [apply ew_errh; exact HP |].
       intros g1. apply K.sm_rel2_ret. intros H; exact H. }
  dif; [apply K.sm_rel2_ret; exact HP |].
  apply (K.sm_rel2_bind P (fun _ => P)); [apply K.sm_rel2_tramp_alloc |].
  intros [[bo fo] |]; cbv beta iota zeta.
  2: { apply (K.sm_rel2_bind P (fun _ => P)); [apply K.sm_rel2_tramp_free |]. intros _.
       apply (K.sm_rel2_bind P (fun g1 => gnst g1)); [apply ew_errh; exact HP |].
       intros g1. apply K.sm_rel2_ret. intros H; exact H. }
  apply (K.sm_rel2_bind P (fun _ => P)).
  { apply (K.sm_rel2_uniform (fun (G : Type) (h : ZIface.zhooks G) => Api14.deflateInit2_14_m h _ _ _ _ _ _)).
    apply ew_deflinit_uniform. }
  intros [od zr]. cbv beta iota. destruct od as [ds |].
  - dif; [apply K.sm_rel2_ret; exact HP |].
    apply (K.sm_rel2_bind P (fun _ => P)); [apply K.sm_rel2_tramp_free |]. intros _.
    apply (K.sm_rel2_bind P (fun _ => P)); [apply K.sm_rel2_tramp_free |]. intros _.
    apply (K.sm_rel2_bind P (fun g1 => gnst g1)); [apply ew_errh; exact HP |].
    intros g1. apply K.sm_rel2_ret. intros H; exact H.
  - apply (K.sm_rel2_bind P (fun _ => P)); [apply K.sm_rel2_tramp_free |]. intros _.
    apply (K.sm_rel2_bind P (fun _ => P)); [apply K.sm_rel2_tramp_free |]. intros _.
    apply (K.sm_rel2_bind P (fun g1 => gnst g1)); [apply ew_errh; exact HP |].
    intros g1. apply K.sm_rel2_ret. intros H; exact H.
Qed.

Lemma ew_comp_x : forall (P : Prop) g ext flush, (P -> gnst g) ->
  K.sm_rel2 P (fun r => gnst (snd (fst r)))
    (WM.gz_comp_x HS (GzErrorS.gz_error_h HS) StrError.strerror_m g ext flush)
    (WM.gz_comp_x HS (GzErrorS.gz_error_h HS) StrError.strerror_m g ext flush).
Proof.
  intros P g ext flush HP. unfold WM.gz_comp_x.
  apply (K.sm_rel2_bind P (fun rg => gnst (snd rg))).
  { dif; [apply ew_init; exact HP | apply K.sm_rel2_ret; exact HP]. }
  intros [r0 g1]. cbn [fst snd]. dif; [apply K.sm_rel2_ret; intros H; exact H |].
  dif.
  - apply (K.sm_rel2_bind _ (fun r => fst (fst r) = true /\ gnst (snd (fst r)))); [apply ew_wr_direct; intros H; exact H |].
    intros [[ok g2] ext2]. cbn [fst snd]. destruct ok.
    + apply K.sm_rel2_ret. intros [_ H]; exact H.
    + apply sm_rel2_absurd. intros [H _]; discriminate H.
  - dif; [apply ew_tail; intros H; exact H |].
    cbv zeta. dif; [apply ew_tail; intros H; exact H |].
    apply (K.sm_rel2_bind _ (fun r => gnst (snd (fst r)))); [apply ew_tail; intros H; exact H |].
    intros [[r1 g3] e3]. cbn [fst snd]. cbv zeta.
    dif; [apply K.sm_rel2_ret; intros H; exact H |].
    apply ew_tail. intros H; exact H.
Qed.

Lemma ew_comp_m : forall (P : Prop) g flush, (P -> gnst g) ->
  K.sm_rel2 P (fun r => gnst (snd r))
    (WM.gz_comp_m HS (GzErrorS.gz_error_h HS) StrError.strerror_m g flush)
    (WM.gz_comp_m HS (GzErrorS.gz_error_h HS) StrError.strerror_m g flush).
Proof.
  intros P g flush HP. unfold WM.gz_comp_m.
  apply (K.sm_rel2_bind P (fun r => gnst (snd (fst r)))); [apply ew_comp_x; exact HP |].
  intros [[r g1] e1]. cbn [fst snd]. apply K.sm_rel2_ret. intros H; exact H.
Qed.

 
 
Lemma ew_zero_loop : forall fuel first (P : Prop) g, (P -> gnst g) ->
  K.sm_rel2 P (fun r => gnst (snd r))
    (WM.zero_loop HS (GzErrorS.gz_error_h HS) StrError.strerror_m fuel first g)
    (WM.zero_loop HS (GzErrorS.gz_error_h HS) StrError.strerror_m fuel first g).
Proof.
  induction fuel as [| f IH]; intros first P g HP; cbn [WM.zero_loop].
  - apply K.sm_rel2_ret. exact HP.
  - cbv zeta.
    apply (K.sm_rel2_bind P (fun r => gnst (snd r))).
    { apply ew_comp_m. intros H. destruct first; exact (HP H). }
    intros [r g1]. cbn [fst snd]. cbv zeta.
    dif; [apply K.sm_rel2_ret; intros H; exact H |].
    dif; [apply K.sm_rel2_ret; intros H; exact H |].
    apply IH. intros H; exact H.
Qed.

Lemma ew_zero : forall (P : Prop) g, (P -> gnst g) ->
  K.sm_rel2 P (fun r => gnst (snd r))
    (WM.gz_zero_m HS (GzErrorS.gz_error_h HS) StrError.strerror_m g)
    (WM.gz_zero_m HS (GzErrorS.gz_error_h HS) StrError.strerror_m g).
Proof.
  intros P g HP. unfold WM.gz_zero_m.
  apply (K.sm_rel2_bind P (fun r => gnst (snd r))).
  { dif; [apply ew_init; exact HP | apply K.sm_rel2_ret; exact HP]. }
  intros [r0 g1]. cbn [fst snd]. dif; [apply K.sm_rel2_ret; intros H; exact H |].
  apply (K.sm_rel2_bind _ (fun r => gnst (snd r))).
  { dif; [apply K.sm_rel2_ret; intros H; exact H | apply ew_comp_m; intros H; exact H]. }
  intros [r1 g2]. cbn [fst snd]. dif; [apply K.sm_rel2_ret; intros H; exact H |].
  apply ew_zero_loop. intros H; exact H.
Qed.

Lemma ew_wbuf : forall fuel (P : Prop) g src len put, (P -> gnst g) ->
  K.sm_rel2 P (fun r => gnst (snd r))
    (WM.wbuf_loop HS (GzErrorS.gz_error_h HS) StrError.strerror_m fuel g src len put)
    (WM.wbuf_loop HS (GzErrorS.gz_error_h HS) StrError.strerror_m fuel g src len put).
Proof.
  induction fuel as [| f IH]; intros P g src len put HP; cbn [WM.wbuf_loop].
  - apply K.sm_rel2_ret. exact HP.
  - cbv zeta.
    assert (H0 : P -> gnst (if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g)).
    { intros H. destruct (gz_avail_in g =? 0); exact (HP H). }
    revert H0. generalize (if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g). intros g0 H0.
    dif; [apply K.sm_rel2_ret; exact H0 |].
    apply (K.sm_rel2_bind P (fun r => gnst (snd r))); [apply ew_comp_m; exact H0 |].
    intros [r g1]. cbn [fst snd]. dif; [apply K.sm_rel2_ret; intros H; exact H |].
    apply IH. intros H; exact H.
Qed.

Lemma ew_wdir : forall fuel (P : Prop) g src len put, (P -> gnst g) ->
  K.sm_rel2 P (fun r => gnst (snd r))
    (WM.wdir_loop HS (GzErrorS.gz_error_h HS) StrError.strerror_m fuel g src len put)
    (WM.wdir_loop HS (GzErrorS.gz_error_h HS) StrError.strerror_m fuel g src len put).
Proof.
  induction fuel as [| f IH]; intros P g src len put HP; cbn [WM.wdir_loop].
  - apply K.sm_rel2_ret. exact HP.
  - cbv zeta.
    apply (K.sm_rel2_bind P (fun r => gnst (snd (fst r)))); [apply ew_comp_x; exact HP |].
    intros [[r g1] src1]. cbn [fst snd]. cbv zeta.
    dif; [apply K.sm_rel2_ret; intros H; exact H |].
    dif; [apply K.sm_rel2_ret; intros H; exact H |].
    apply IH. intros H; exact H.
Qed.

Lemma ew_write : forall (P : Prop) g a src len, (P -> gnst g) ->
  K.sm_rel2 P (fun r => gnst (snd r))
    (WM.gz_write_m HS (GzErrorS.gz_error_h HS) StrError.strerror_m g a src len)
    (WM.gz_write_m HS (GzErrorS.gz_error_h HS) StrError.strerror_m g a src len).
Proof.
  intros P g a src len HP. unfold WM.gz_write_m.
  dif; [apply K.sm_rel2_ret; exact HP |].
  apply (K.sm_rel2_bind P (fun r => gnst (snd r))).
  { dif; [apply ew_init; exact HP | apply K.sm_rel2_ret; exact HP]. }
  intros [r0 g1]. cbn [fst snd]. dif; [apply K.sm_rel2_ret; intros H; exact H |].
  apply (K.sm_rel2_bind _ (fun r => gnst (snd r))).
  { dif; [apply K.sm_rel2_ret; intros H; exact H | apply ew_zero; intros H; exact H]. }
  intros [r1 g2]. cbn [fst snd]. dif; [apply K.sm_rel2_ret; intros H; exact H |].
  dif; [apply ew_wbuf; intros H; exact H |].
  apply (K.sm_rel2_bind _ (fun r => gnst (snd r))).
  { dif; [apply K.sm_rel2_ret; intros H; exact H | apply ew_comp_m; intros H; exact H]. }
  intros [r2 g3]. cbn [fst snd]. dif; [apply K.sm_rel2_ret; intros H; exact H |].
  apply ew_wdir. intros H; exact H.
Qed.

Lemma ew_gzwrite : forall g a src len,
  K.sm_rel2 (gnst g) (fun r => gnst (snd r))
    (WM.gzwrite_m HS (GzErrorS.gz_error_h HS) StrError.strerror_m g a src len)
    (WM.gzwrite_m HS (GzErrorS.gz_error_h HS) StrError.strerror_m g a src len).
Proof.
  intros g a src len. unfold WM.gzwrite_m.
  dif; [apply K.sm_rel2_ret; intros H; exact H |].
  apply (K.sm_rel2_bind _ (fun g1 => gnst g1)); [apply ew_errh; intros H; exact H |].
  intros g1. cbv beta. dif.
  - apply (K.sm_rel2_bind _ (fun g2 => gnst g2)); [apply ew_errh; intros H; exact H |].
    intros g2. apply K.sm_rel2_ret. intros H; exact H.
  - apply ew_write. intros H; exact H.
Qed.

 
 
Lemma ew_gzfwrite : forall g a src size nitems,
  K.sm_rel2 (gnst g) (fun r => gnst (snd r)) (GzPut_m.gzfwrite_m HS g a src size nitems)
    (GzPut_m.gzfwrite_m HS g a src size nitems).
Proof.
  intros g a src size nitems. unfold GzPut_m.gzfwrite_m.
  dif; [apply K.sm_rel2_ret; intros H; exact H |].
  apply (K.sm_rel2_bind _ (fun g1 => gnst g1)); [apply ew_errh; intros H; exact H |].
  intros g1. cbv beta. dif.
  - apply (K.sm_rel2_bind _ (fun g2 => gnst g2)); [apply ew_errh; intros H; exact H |].
    intros g2. apply K.sm_rel2_ret. intros H; exact H.
  - cbv zeta. dif; [apply K.sm_rel2_ret; intros H; exact H |].
    apply (K.sm_rel2_bind _ (fun r => gnst (snd r))); [apply ew_write; intros H; exact H |].
    intros [put g2]. cbn [fst snd]. apply K.sm_rel2_ret. intros H; exact H.
Qed.

Lemma ew_gzputc : forall g a c,
  K.sm_rel2 (gnst g) (fun r => gnst (snd r)) (GzPut_m.gzputc_m HS g a c) (GzPut_m.gzputc_m HS g a c).
Proof.
  intros g a c. unfold GzPut_m.gzputc_m.
  dif; [apply K.sm_rel2_ret; intros H; exact H |].
  apply (K.sm_rel2_bind _ (fun g1 => gnst g1)); [apply ew_errh; intros H; exact H |].
  intros g1. cbv beta.
  apply (K.sm_rel2_bind _ (fun r => gnst (snd r))).
  { dif; [apply K.sm_rel2_ret; intros H; exact H | apply ew_zero; intros H; exact H]. }
  intros [z g2]. cbn [fst snd]. dif; [apply K.sm_rel2_ret; intros H; exact H |].
  apply (K.sm_rel2_bind _ (fun r => gnst (snd r))); [apply ew_write; intros H; exact H |].
  intros [put g3]. cbn [fst snd]. apply K.sm_rel2_ret. intros H; exact H.
Qed.

Lemma ew_gzputs : forall g a str,
  K.sm_rel2 (gnst g) (fun r => gnst (snd r)) (GzPut_m.gzputs_m HS g a str) (GzPut_m.gzputs_m HS g a str).
Proof.
  intros g a str. unfold GzPut_m.gzputs_m.
  dif; [apply K.sm_rel2_ret; intros H; exact H |].
  apply (K.sm_rel2_bind _ (fun g1 => gnst g1)); [apply ew_errh; intros H; exact H |].
  intros g1. cbv beta zeta. dif.
  - apply (K.sm_rel2_bind _ (fun g2 => gnst g2)); [apply ew_errh; intros H; exact H |].
    intros g2. apply K.sm_rel2_ret. intros H; exact H.
  - apply (K.sm_rel2_bind _ (fun r => gnst (snd r))); [apply ew_write; intros H; exact H |].
    intros [put g3]. cbn [fst snd]. apply K.sm_rel2_ret. intros H; exact H.
Qed.

Lemma ew_gzflush : forall g fl,
  K.sm_rel2 (gnst g) (fun r => gnst (snd r)) (GzFlushM.gzflush_m HS g fl) (GzFlushM.gzflush_m HS g fl).
Proof.
  intros g fl. unfold GzFlushM.gzflush_m.
  dif; [apply K.sm_rel2_ret; intros H; exact H |].
  apply (K.sm_rel2_bind _ (fun g1 => gnst g1)); [apply ew_errh; intros H; exact H |].
  intros g1. cbv beta. dif; [apply K.sm_rel2_ret; intros H; exact H |].
  apply (K.sm_rel2_bind _ (fun r => gnst (snd r))).
  { dif; [apply K.sm_rel2_ret; intros H; exact H | apply ew_zero; intros H; exact H]. }
  intros [r g2]. cbn [fst snd]. dif; [apply K.sm_rel2_ret; intros H; exact H |].
  apply (K.sm_rel2_bind _ (fun r => gnst (snd r))); [apply ew_comp_m; intros H; exact H |].
  intros [r3 g3]. cbn [fst snd]. apply K.sm_rel2_ret. intros H; exact H.
Qed.

 
 
Lemma ew_vacate : forall (P : Prop) g, (P -> gnst g) ->
  K.sm_rel2 P (fun r => gnst (snd r)) (GzPrintf_m.vacate_x HS g) (GzPrintf_m.vacate_x HS g).
Proof.
  intros P g HP. unfold GzPrintf_m.vacate_x.
  destruct (gz_next_in g) as [q | a].
  - dif; [apply K.sm_rel2_ret; exact HP |].
    apply (K.sm_rel2_bind P (fun r => gnst (snd (fst r)))); [apply ew_comp_x; exact HP |].
    intros [[r1 g1] e1]. cbn [fst snd]. cbv zeta.
    dif; [apply K.sm_rel2_ret; intros H; exact H |].
    apply K.sm_rel2_ret. intros H. unfold GzPrintf_m.gzv_set_inb. destruct (gz_in g1) as [[b0 s0] |]; exact H.
  - apply K.sm_rel2_ret. exact HP.
Qed.

Lemma ew_stall : forall (P : Prop) g, (P -> gnst g) ->
  K.sm_rel2 P (fun r => gnst (snd r)) (GzPrintf_m.gzv_stall HS g) (GzPrintf_m.gzv_stall HS g).
Proof.
  intros P g HP. unfold GzPrintf_m.gzv_stall.
  apply (K.sm_rel2_bind P (fun g1 => gnst g1)); [apply ew_errh; exact HP |].
  intros g1. apply K.sm_rel2_ret. intros H; exact H.
Qed.

Lemma ew_gzv_tail : forall (P : Prop) g r, (P -> gnst g) ->
  K.sm_rel2 P (fun x => gnst (snd x)) (GzPrintf_m.gzv_tail HS g r) (GzPrintf_m.gzv_tail HS g r).
Proof.
  intros P g r HP. unfold GzPrintf_m.gzv_tail. cbv zeta.
  apply (K.sm_rel2_bind P (fun x => gnst (snd x))); [apply ew_vacate; exact HP |].
  intros [v g2]. cbn [fst snd]. cbv zeta.
  dif.
  - dif; [apply ew_stall; intros H; exact H | apply K.sm_rel2_ret; intros H; exact H].
  - dif; apply K.sm_rel2_ret; intros H; exact H.
Qed.

Lemma ew_gzvprintf : forall g out r,
  K.sm_rel2 (gnst g) (fun x => gnst (snd x)) (GzPrintf_m.gzvprintf_x HS g out r) (GzPrintf_m.gzvprintf_x HS g out r).
Proof.
  intros g out r. unfold GzPrintf_m.gzvprintf_x.
  dif; [apply K.sm_rel2_ret; intros H; exact H |].
  apply (K.sm_rel2_bind _ (fun g1 => gnst g1)); [apply ew_errh; intros H; exact H |].
  intros g1. cbv beta.
  apply (K.sm_rel2_bind _ (fun x => gnst (snd x))).
  { dif; [apply ew_init; intros H; exact H | apply K.sm_rel2_ret; intros H; exact H]. }
  intros [ri g2]. cbn [fst snd]. dif; [apply K.sm_rel2_ret; intros H; exact H |].
  apply (K.sm_rel2_bind _ (fun x => gnst (snd x))).
  { dif; [apply ew_zero; intros H; exact H | apply K.sm_rel2_ret; intros H; exact H]. }
  intros [rz g3]. cbn [fst snd]. dif; [apply K.sm_rel2_ret; intros H; exact H |].
  apply (K.sm_rel2_bind _ (fun x => gnst (snd x))); [apply ew_vacate; intros H; exact H |].
  intros [v g4]. cbn [fst snd].
  dif; [apply K.sm_rel2_ret; intros H; exact H |].
  dif; [apply ew_stall; intros H; exact H |].
  cbv zeta.
  assert (H5 : gnst g4 -> gnst (if gz_avail_in g4 =? 0 then gz_set_next_in (GpBuf 0) g4 else g4)).
  { intros H. destruct (gz_avail_in g4 =? 0); exact H. }
  revert H5. generalize (if gz_avail_in g4 =? 0 then gz_set_next_in (GpBuf 0) g4 else g4). intros g5 H5.
  assert (H6 : gnst g4 -> forall bs, gnst (GzPrintf_m.gzv_set_inb bs g5)).
  { intros H bs. unfold GzPrintf_m.gzv_set_inb. destruct (gz_in g5) as [[b0 s0] |]; exact (H5 H). }
  dif; [apply K.sm_rel2_ret; intros H; exact (H6 H _) |].
  apply ew_gzv_tail. intros H; exact (H6 H _).
Qed.

Lemma ew_gzprintf : forall g fmt args,
  K.sm_rel2 (gnst g) (fun x => gnst (snd x)) (GzPrintf_m.gzprintf_x HS g fmt args) (GzPrintf_m.gzprintf_x HS g fmt args).
Proof.
  intros g fmt args. unfold GzPrintf_m.gzprintf_x.
  destruct (Printf_model2.printf_pieces2 fmt args) as [[ps r] |]; apply ew_gzvprintf.
Qed.

 
 
Lemma ew_msg_free : forall (P : Prop) g,
  K.sm_rel2 P (fun _ => P) (GzErrorS.gz_msg_free_h HS g) (GzErrorS.gz_msg_free_h HS g).
Proof.
  intros P g. unfold GzErrorS.gz_msg_free_h. destruct (gz_msg_freed g) as [b |].
  - apply K.sm_rel2_tramp_free.
  - apply K.sm_rel2_ret. intros H; exact H.
Qed.

Lemma ew_free_buf : forall (P : Prop) o,
  K.sm_rel2 P (fun _ => P) (GzCloseM.gzc_free_buf HS o) (GzCloseM.gzc_free_buf HS o).
Proof.
  intros P o. unfold GzCloseM.gzc_free_buf. destruct o as [[b s] |].
  - apply K.sm_rel2_tramp_free.
  - apply K.sm_rel2_ret. intros H; exact H.
Qed.

Lemma ew_strm_end : forall (P : Prop) s,
  K.sm_rel2 P (fun _ => P) (GzCloseM.gzc_strm_end HS s) (GzCloseM.gzc_strm_end HS s).
Proof.
  intros P s. unfold GzCloseM.gzc_strm_end. destruct s as [| z ds | z st].
  - apply K.sm_rel2_ret. intros H; exact H.
  - apply (K.sm_rel2_bind P (fun _ => P)).
    + apply (K.sm_rel2_uniform (fun (G : Type) (h : ZIface.zhooks G) => Deflate.deflateEnd_m h _ _)).
      apply ew_deflend_uniform.
    + intros _. apply K.sm_rel2_ret. intros H; exact H.
  - apply (K.sm_rel2_bind P (fun _ => P)).
    + apply (K.sm_rel2_uniform (fun (G : Type) (h : ZIface.zhooks G) => Inflate.inflateEnd_m h _ _)).
      apply ew_inflend_uniform.
    + intros _. apply K.sm_rel2_ret. intros H; exact H.
Qed.

Lemma ew_close_r : forall (P : Prop) g,
  K.sm_rel2 P (fun _ => True) (GzCloseM.gzclose_r_m HS g) (GzCloseM.gzclose_r_m HS g).
Proof.
  intros P g. unfold GzCloseM.gzclose_r_m.
  apply (K.sm_rel2_bind P (fun _ => P)).
  { dif; [apply K.sm_rel2_ret; intros H; exact H |].
    apply (K.sm_rel2_bind P (fun _ => P)); [apply ew_strm_end | intros _].
    apply (K.sm_rel2_bind P (fun _ => P)); [apply ew_free_buf | intros _]. apply ew_free_buf. }
  intros _. apply (K.sm_rel2_bind P (fun _ => P)); [apply ew_msg_free | intros _].
  apply (K.sm_rel2_bind P (fun _ => P)); [apply K.sm_rel2_tramp_free | intros _].
  apply (K.sm_rel2_bind P (fun _ => P)); [apply K.sm_rel2_sys_step; apply K.sys_blind_close | intros r].
  apply (K.sm_rel2_bind P (fun _ => P)); [apply K.sm_rel2_tramp_free | intros _].
  apply K.sm_rel2_ret. intros _; exact I.
Qed.

Lemma ew_close_w : forall (P : Prop) g, (P -> gnst g) ->
  K.sm_rel2 P (fun _ => True) (GzCloseM.gzclose_w_m HS g) (GzCloseM.gzclose_w_m HS g).
Proof.
  intros P g HP. unfold GzCloseM.gzclose_w_m, GzCloseM.gzc_zero, GzCloseM.gzc_comp.
  apply (K.sm_rel2_bind P (fun x => gnst (snd x))).
  { dif; [apply K.sm_rel2_ret; exact HP |].
    apply (K.sm_rel2_bind P (fun x => gnst (snd x))); [apply ew_zero; exact HP |].
    intros rz. apply K.sm_rel2_ret. intros H; exact H. }
  intros [ret0 g1]. cbn [fst snd]. cbv zeta.
  apply (K.sm_rel2_bind _ (fun x => gnst (snd x))); [apply ew_comp_m; intros H; exact H |].
  intros [c g2]. cbn [fst snd]. cbv zeta.
  apply (K.sm_rel2_bind _ (fun _ => gnst g2)).
  { dif; [apply K.sm_rel2_ret; intros H; exact H |].
    apply (K.sm_rel2_bind _ (fun _ => gnst g2)).
    { dif; [| apply K.sm_rel2_ret; intros H; exact H].
      apply (K.sm_rel2_bind _ (fun _ => gnst g2)); [apply ew_strm_end | intros _]. apply ew_free_buf. }
    intros _. apply ew_free_buf. }
  intros _. apply (K.sm_rel2_bind _ (fun _ => gnst g2)); [apply ew_msg_free | intros _].
  apply (K.sm_rel2_bind _ (fun _ => gnst g2)); [apply K.sm_rel2_tramp_free | intros _].
  apply (K.sm_rel2_bind _ (fun _ => gnst g2)); [apply K.sm_rel2_sys_step; apply K.sys_blind_close | intros r].
  apply (K.sm_rel2_bind _ (fun _ => gnst g2)); [apply K.sm_rel2_tramp_free | intros _].
  apply K.sm_rel2_ret. intros _; exact I.
Qed.

Lemma ew_close : forall g, K.sm_rel2 True (fun _ => True) (GzCloseM.gzclose_m HS g) (GzCloseM.gzclose_m HS g).
Proof.
  intros g. unfold GzCloseM.gzclose_m.
  destruct (gz_mode g =? GZ_READ) eqn:MR; [apply ew_close_r |].
  dif; [| apply K.sm_rel2_ret; intros _; exact I].
  apply ew_close_w. intros _ HR. rewrite HR, Z.eqb_refl in MR. discriminate MR.
Qed.

 
 
Theorem gzwrite_errno_sm : forall g a src len,
  K.sm_errno_ok ZHooksD.G0 (gnst g) (fun r => gnst (snd r))
    (fun hk => WM.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).
Proof. intros. apply K.sm_errno_ok_rel2. apply ew_gzwrite. Qed.

Theorem gzfwrite_errno_sm : forall g a src size nitems,
  K.sm_errno_ok ZHooksD.G0 (gnst g) (fun r => gnst (snd r)) (fun hk => GzPut_m.gzfwrite_m hk g a src size nitems).
Proof. intros. apply K.sm_errno_ok_rel2. apply ew_gzfwrite. Qed.

Theorem gzputc_errno_sm : forall g a c,
  K.sm_errno_ok ZHooksD.G0 (gnst g) (fun r => gnst (snd r)) (fun hk => GzPut_m.gzputc_m hk g a c).
Proof. intros. apply K.sm_errno_ok_rel2. apply ew_gzputc. Qed.

Theorem gzputs_errno_sm : forall g a str,
  K.sm_errno_ok ZHooksD.G0 (gnst g) (fun r => gnst (snd r)) (fun hk => GzPut_m.gzputs_m hk g a str).
Proof. intros. apply K.sm_errno_ok_rel2. apply ew_gzputs. Qed.

Theorem gzprintf_errno_sm : forall g fmt args,
  K.sm_errno_ok ZHooksD.G0 (gnst g) (fun r => gnst (snd r)) (fun hk => GzPrintf_m.gzprintf_x hk g fmt args).
Proof. intros. apply K.sm_errno_ok_rel2. apply ew_gzprintf. Qed.

Theorem gzflush_errno_sm : forall g fl,
  K.sm_errno_ok ZHooksD.G0 (gnst g) (fun r => gnst (snd r)) (fun hk => GzFlushM.gzflush_m hk g fl).
Proof. intros. apply K.sm_errno_ok_rel2. apply ew_gzflush. Qed.

Theorem gzclose_errno_sm : forall g,
  K.sm_errno_ok ZHooksD.G0 True (fun _ => True) (fun hk => GzCloseM.gzclose_m hk g).
Proof. intros. apply K.sm_errno_ok_rel2. apply ew_close. Qed.

Theorem gzclose_r_errno_sm : forall g,
  K.sm_errno_ok ZHooksD.G0 True (fun _ => True) (fun hk => GzCloseM.gzclose_r_m hk g).
Proof. intros. apply K.sm_errno_ok_rel2. apply ew_close_r. Qed.

Theorem gzclose_w_errno_sm : forall g,
  K.sm_errno_ok ZHooksD.G0 (gnst g) (fun _ => True) (fun hk => GzCloseM.gzclose_w_m hk g).
Proof. intros. apply K.sm_errno_ok_rel2. apply ew_close_w. intros H; exact H. Qed.

 
 
Import -(notations) DslBytes DslState DslRun.
Import -(notations) DslZlibS.
Import DState.
#[local] Abbreviation PSt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.PState.PState.
#[local] Abbreviation BP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.bptr.

Lemma slotp_nst_hlink : forall w, K.slotp (fun d => K.nst d /\ PR.hlink w d).
Proof.
  intros w d1 d2 E [N H]. split; [exact (K.nst_slotp d1 d2 E N) |].
  intros slot e Hw. rewrite <- E. exact (H slot e Hw).
Qed.

Lemma ew_stage_blind : forall cap kind, PR.md_blind (@ZArmsD.stageD PSt BP cap kind).
Proof.
  intros cap kind. unfold ZArmsD.stageD.
  apply PR.md_blind_bind; [apply PR.md_blind_choice | intros pick].
  apply PR.md_blind_bind.
  - match goal with |- PR.md_blind (if ?c then _ else _) => destruct c end; [| apply PR.md_blind_ret].
    apply PR.md_blind_bind; [apply PR.md_blind_hget_raw | intros g].
    destruct g as [[s e] |]; [destruct (h_p e) as [o |]; cbv zeta |]; apply PR.md_blind_ret.
  - intros r. destruct r as [bs |]; [apply PR.md_blind_ret |].
    match goal with |- PR.md_blind (if ?c then _ else _) => destruct c end; [apply PR.md_blind_take |].
    apply PR.md_blind_bind; [apply PR.md_blind_bounded | intros n].
    match goal with |- PR.md_blind (if ?c then _ else _) => destruct c end; [apply PR.md_blind_ret | apply PR.md_blind_fill].
Qed.

 
Lemma ew_lift_ok : forall {A : Type} dmalloc dfree (Pre : Prop) (Post : A -> Prop)
  (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A),
  Pre -> K.sm_errno_ok ZHooksD.G0 Pre Post m -> K.md_errno_ok (ZHooksS.zliftS dmalloc dfree ZHooksD.G0 m).
Proof.
  intros A dmalloc dfree Pre Post m HP H. unfold K.md_errno_ok.
  eapply K.md_rel2_mono; [eapply K.zliftS_rel; [exact H | exact K.nst_slotp | intros d _; exact HP] | | |].
  - intros d Hd; exact Hd.
  - intros a b E; exact E.
  - intros a d [Hd _]; exact Hd.
Qed.

Ltac nb_blind := first
  [ apply PR.md_blind_choice | apply PR.md_blind_u8 | apply PR.md_blind_u16 | apply PR.md_blind_u32
  | apply PR.md_blind_flag | apply PR.md_blind_cstr | apply PR.md_blind_znote | apply ew_stage_blind ].
Ltac nb_step := eapply K.md_rel2_bind;
  [ apply PR.md_blind_rel2; [ nb_blind | first [ apply slotp_nst_hlink | exact K.nst_slotp ] ] | intros ? ? <- ].
Ltac nb_ret := apply K.md_rel2_ret; [reflexivity |];
  intros ? ?; first [ assumption | (match goal with H : _ /\ _ |- _ => exact (proj1 H) end) ].
Ltac nb_lift L :=
  eapply K.md_rel2_bind;
  [ eapply K.zliftS_rel;
      [ apply L | apply slotp_nst_hlink
      | intros ? [?N ?H]; eapply PR.nst_hlink; [exact N | exact (H _ _ eq_refl) | eassumption] ]
  | intros [? ?] ? <-; cbn [fst snd] ].
Ltac nb_store :=
  eapply K.md_rel2_bind;
  [ eapply K.md_rel2_mono;
      [ first [ apply PR.md_rel2_seth | apply PR.md_rel2_hstore ]
      | intros ? [[?N _] ?G]; split; [exact N | intros ? E; injection E as E; subst; exact G]
      | intros ? ? E; exact E
      | intros ? ? H; exact H ]
  | intros ? ? <- ].
Ltac nb_tail := nb_store; nb_step; apply K.md_rel2_ret; [reflexivity | intros ? H; exact H].

 
Ltac nb_open :=
  eapply K.md_rel2_bind; [apply PR.md_rel2_hget; exact K.nst_slotp | intros ?w ? <-].

 
 
Theorem ZSTEPS_errno_ok_44 : forall sc, K.md_errno_ok (ZArmsModelS.ZSTEPS sc 44%N).
Proof.
  intros sc. unfold ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP. cbv beta iota.
  unfold K.md_errno_ok, GzWriteArmS.op_gz_write.
  nb_open. nb_step. nb_step. cbv zeta. unfold GzWriteArmS.gzw_of.
  destruct w as [[slot e] |]; [destruct (h_p e) as [o |] eqn:HE; [destruct o |] |]; cbv beta iota; try nb_ret.
  nb_lift gzwrite_errno_sm. unfold GzWriteArmS.gzw_hstore. nb_tail.
Qed.

Theorem ZSTEPS_errno_ok_45 : forall sc, K.md_errno_ok (ZArmsModelS.ZSTEPS sc 45%N).
Proof.
  intros sc. unfold ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP. cbv beta iota.
  unfold K.md_errno_ok, GzPutArmsS.op_gz_fwrite.
  nb_open. nb_step. nb_step. nb_step. cbv zeta. unfold GzPutArmsS.gz_of.
  destruct w as [[slot e] |]; [destruct (h_p e) as [o |] eqn:HE; [destruct o |] |]; cbv beta iota; try nb_ret.
  nb_lift gzfwrite_errno_sm. unfold GzPutArmsS.gz_hstore. nb_tail.
Qed.

Theorem ZSTEPS_errno_ok_46 : forall sc, K.md_errno_ok (ZArmsModelS.ZSTEPS sc 46%N).
Proof.
  intros sc. unfold ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP. cbv beta iota.
  unfold K.md_errno_ok, GzPutArmsS.op_gz_putc.
  nb_open. nb_step. unfold GzPutArmsS.gz_of.
  destruct w as [[slot e] |]; [destruct (h_p e) as [o |] eqn:HE; [destruct o |] |]; cbv beta iota; try nb_ret.
  nb_lift gzputc_errno_sm. unfold GzPutArmsS.gz_hstore. nb_tail.
Qed.

Theorem ZSTEPS_errno_ok_47 : forall sc, K.md_errno_ok (ZArmsModelS.ZSTEPS sc 47%N).
Proof.
  intros sc. unfold ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP. cbv beta iota.
  unfold K.md_errno_ok, GzPutArmsS.op_gz_puts.
  nb_open. nb_step. unfold GzPutArmsS.gz_of.
  destruct w as [[slot e] |]; [destruct (h_p e) as [o |] eqn:HE; [destruct o |] |]; cbv beta iota;
    try (match goal with |- context [match ?so with Some _ => _ | None => _ end] => destruct so end);
    cbv beta iota zeta; try nb_ret.
  nb_lift gzputs_errno_sm. unfold GzPutArmsS.gz_hstore. nb_tail.
Qed.

Theorem ZSTEPS_errno_ok_48 : forall sc, K.md_errno_ok (ZArmsModelS.ZSTEPS sc 48%N).
Proof.
  intros sc. unfold ZArmsModelS.ZSTEPS. rewrite ZArmsGenS48.z_stepS_fin_48.
  unfold K.md_errno_ok, GzPrintfArmS.op_gz_printf.
  nb_open. nb_step. nb_step. nb_step. nb_step. unfold GzPrintfArmS.gz_of.
  destruct w as [[slot e] |]; [destruct (h_p e) as [o |] eqn:HE; [destruct o |] |]; cbv beta iota;
    try (match goal with |- context [match ?so with Some _ => _ | None => _ end] => destruct so end);
    cbv beta iota zeta; try nb_ret.
  nb_lift gzprintf_errno_sm. unfold GzPrintfArmS.gz_hstore. nb_tail.
Qed.

Theorem ZSTEPS_errno_ok_49 : forall sc, K.md_errno_ok (ZArmsModelS.ZSTEPS sc 49%N).
Proof.
  intros sc. unfold ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP. cbv beta iota.
  unfold K.md_errno_ok, ArmsGz4951S.op_gz_flush.
  nb_open. nb_step. cbv zeta.
  destruct w as [[slot e] |]; [destruct (h_p e) as [o |] eqn:HE; [destruct o |] |]; cbv beta iota; try nb_ret.
  nb_lift gzflush_errno_sm. nb_tail.
Qed.

Lemma zkill_gz_errno_ok_gen : forall dmalloc dfree g, K.md_errno_ok (@ZArmsD.zkillD_gz PSt BP dmalloc dfree g).
Proof.
  intros dmalloc dfree g. unfold ZArmsD.zkillD_gz.
  apply K.md_errno_ok_bind; [eapply ew_lift_ok; [exact I | apply gzclose_errno_sm] |].
  intros _. apply PR.md_blind_errno_ok. apply PR.md_blind_ret.
Qed.

Theorem zkill_gz_errno_ok : forall g, K.md_errno_ok (ZArmsD.zkillD_gzP g).
Proof. intros g. exact (zkill_gz_errno_ok_gen _ _ g). Qed.

Theorem ZSTEPS_errno_ok_58 : forall sc, K.md_errno_ok (ZArmsModelS.ZSTEPS sc 58%N).
Proof.
  intros sc. unfold ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP. cbv beta iota.
  unfold GzCloseArmS.op_gz_close.
  apply K.md_errno_ok_bind; [apply PR.md_blind_errno_ok; apply PR.md_blind_hget_raw | intros w].
  apply K.md_errno_ok_bind; [apply PR.md_blind_errno_ok; apply PR.md_blind_choice | intros v].
  destruct w as [[slot e] |]; [destruct (h_p e) as [o |]; [destruct o |] |]; cbv beta iota zeta;
    try (apply PR.md_blind_errno_ok; apply PR.md_blind_ret).
  apply K.md_errno_ok_bind.
  { unfold GzCloseArmS.gzc_call.
    destruct (v =? 0)%N; cbv iota; [eapply ew_lift_ok; [exact I | apply gzclose_errno_sm] |].
    destruct (v =? 1)%N; cbv iota.
    - match goal with |- K.md_errno_ok (if ?c then _ else _) => destruct c end;
        [eapply ew_lift_ok; [exact I | apply gzclose_r_errno_sm] | apply PR.md_blind_errno_ok; apply PR.md_blind_ret].
    - match goal with |- K.md_errno_ok (if ?c then _ else _) => destruct c eqn:MW end;
        [| apply PR.md_blind_errno_ok; apply PR.md_blind_ret].
      eapply ew_lift_ok; [| apply gzclose_w_errno_sm].
      intros HR. apply Z.eqb_eq in MW. rewrite MW in HR. unfold GZ_READ, GZ_WRITE in HR. discriminate HR. }
  intros r. apply K.md_errno_ok_bind.
  { match goal with |- K.md_errno_ok (if ?c then _ else _) => destruct c end;
      [apply PR.md_errno_ok_forget | apply PR.md_blind_errno_ok; apply PR.md_blind_ret]. }
  intros _. apply PR.md_blind_errno_ok. apply PR.md_blind_tget; [intros t e0; reflexivity |].
  intros t. apply PR.md_blind_bind; [apply PR.md_blind_znote | intros _; apply PR.md_blind_ret].
Qed.
