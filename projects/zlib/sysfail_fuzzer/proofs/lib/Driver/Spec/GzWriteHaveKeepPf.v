(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunS GzRunFacts GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzPut_m GzFlushM GzPutRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsRunHPf GzWritePf GzPutRunPf GzCompRunPf GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteHaveKeep.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation rets_h := GzSetparamsRunHPf.rets_h.

Section WHave.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.
  Variable gzerr_m : gzst -> Z -> option (list Z) -> SM G gzst.
  Variable strerror_m : Z -> list Z.
  Hypothesis GE : forall g e msg, rets_h (fun g' => gz_have g' = gz_have g) (gzerr_m g e msg).

  Lemma wbuf_loop_h : forall fuel g src len put,
    rets_h (fun r => gz_have (snd r) = gz_have g) (GzWrite_m.wbuf_loop hk gzerr_m strerror_m fuel g src len put).
  Proof using GE.
    induction fuel as [|f IH]; intros g src len put; cbn [GzWrite_m.wbuf_loop].
    - apply GzSetparamsRunHPf.rets_ret_h. reflexivity.
    - cbv zeta. destruct (gz_avail_in g =? 0).
      all: match goal with |- rets_h _ (if ?c then _ else _) => destruct c end;
           [apply GzSetparamsRunHPf.rets_ret_h; reflexivity|].
      all: match goal with |- rets_h _ (sbind (GzWrite_m.gz_comp_m hk gzerr_m strerror_m ?x _) _) =>
             apply (GzSetparamsRunHPf.rets_bind2_h (fun rg => gz_have (snd rg) = gz_have g));
               [apply (GzSetparamsRunHPf.rets_weaken_h _ _ _ (GzSetparamsRunHPf.gz_comp_m_h hk gzerr_m strerror_m GE x _));
                intros a Ha; exact Ha |] end.
      all: intros [r g5] H5; cbn [snd] in H5; cbv beta iota.
      all: destruct (r =? -1); [apply GzSetparamsRunHPf.rets_ret_h; exact H5|].
      all: apply (GzSetparamsRunHPf.rets_weaken_h _ _ _ (IH _ _ _ _)); intros a Ha; exact (eq_trans Ha H5).
  Qed.

  Lemma wdir_loop_h : forall fuel g src len put,
    rets_h (fun r => gz_have (snd r) = gz_have g) (GzWrite_m.wdir_loop hk gzerr_m strerror_m fuel g src len put).
  Proof using GE.
    induction fuel as [|f IH]; intros g src len put; cbn [GzWrite_m.wdir_loop].
    - apply GzSetparamsRunHPf.rets_ret_h. reflexivity.
    - cbv zeta.
      match goal with |- rets_h _ (sbind (GzWrite_m.gz_comp_x hk gzerr_m strerror_m ?x _ _) _) =>
        apply (GzSetparamsRunHPf.rets_bind2_h (fun rg => gz_have (snd (fst rg)) = gz_have g));
          [apply (GzSetparamsRunHPf.rets_weaken_h _ _ _ (GzSetparamsRunHPf.gz_comp_x_h hk gzerr_m strerror_m GE x _ _));
           intros a Ha; exact Ha |] end.
      intros [[r g1] src1] H1. cbn [fst snd] in H1. cbv beta iota zeta.
      destruct (r =? -1); [apply GzSetparamsRunHPf.rets_ret_h; exact H1|].
      match goal with |- rets_h _ (if ?c then _ else _) => destruct c end; [apply GzSetparamsRunHPf.rets_ret_h; exact H1|].
      apply (GzSetparamsRunHPf.rets_weaken_h _ _ _ (IH _ _ _ _)). intros a Ha. exact (eq_trans Ha H1).
  Qed.

  Lemma gz_write_m_h : forall g a src len,
    rets_h (fun r => gz_have (snd r) = gz_have g) (GzWrite_m.gz_write_m hk gzerr_m strerror_m g a src len).
  Proof using GE.
    intros g a src len. unfold GzWrite_m.gz_write_m.
    destruct (len =? 0); [apply GzSetparamsRunHPf.rets_ret_h; reflexivity|].
    apply (GzSetparamsRunHPf.rets_bind2_h (fun rg => gz_have (snd rg) = gz_have g)).
    { apply GzSetparamsRunHPf.rets_if_h;
        [apply (GzSetparamsRunHPf.gz_init_h hk gzerr_m GE) | apply GzSetparamsRunHPf.rets_ret_h; reflexivity]. }
    intros [r0 g1] H1. cbn [snd] in H1. cbv beta iota.
    destruct (r0 =? -1); [apply GzSetparamsRunHPf.rets_ret_h; exact H1|].
    apply (GzSetparamsRunHPf.rets_bind2_h (fun rg => gz_have (snd rg) = gz_have g1)).
    { apply GzSetparamsRunHPf.rets_if_h;
        [apply GzSetparamsRunHPf.rets_ret_h; reflexivity | apply (GzSetparamsRunHPf.gz_zero_m_h hk gzerr_m strerror_m GE)]. }
    intros [r1 g2] H2. cbn [snd] in H2. cbv beta iota.
    destruct (r1 =? -1); [apply GzSetparamsRunHPf.rets_ret_h; exact (eq_trans H2 H1)|].
    destruct (len <? gz_size g2).
    - apply (GzSetparamsRunHPf.rets_weaken_h _ _ _ (wbuf_loop_h _ _ _ _ _)). intros x Hx. exact (eq_trans Hx (eq_trans H2 H1)).
    - apply (GzSetparamsRunHPf.rets_bind2_h (fun rg => gz_have (snd rg) = gz_have g2)).
      { apply GzSetparamsRunHPf.rets_if_h;
          [apply GzSetparamsRunHPf.rets_ret_h; reflexivity | apply (GzSetparamsRunHPf.gz_comp_m_h hk gzerr_m strerror_m GE)]. }
      intros [r2 g3] H3. cbn [snd] in H3. cbv beta iota.
      destruct (r2 =? -1); [apply GzSetparamsRunHPf.rets_ret_h; exact (eq_trans H3 (eq_trans H2 H1))|].
      apply (GzSetparamsRunHPf.rets_weaken_h _ _ _ (wdir_loop_h _ _ _ _ _)).
      intros x Hx. exact (eq_trans Hx (eq_trans H3 (eq_trans H2 H1))).
  Qed.

  Lemma gzwrite_m_h : forall g a src len,
    rets_h (fun r => gz_have (snd r) = gz_have g) (GzWrite_m.gzwrite_m hk gzerr_m strerror_m g a src len).
  Proof using GE.
    intros g a src len. unfold GzWrite_m.gzwrite_m.
    match goal with |- rets_h _ (if ?c then _ else _) => destruct c end; [apply GzSetparamsRunHPf.rets_ret_h; reflexivity|].
    apply (GzSetparamsRunHPf.rets_bind2_h (fun g1 => gz_have g1 = gz_have g)); [apply GE|].
    intros g1 H1.
    destruct (2147483648 <=? len).
    - apply (GzSetparamsRunHPf.rets_bind2_h (fun g2 => gz_have g2 = gz_have g1)); [apply GE|].
      intros g2 H2. apply GzSetparamsRunHPf.rets_ret_h. exact (eq_trans H2 H1).
    - apply (GzSetparamsRunHPf.rets_weaken_h _ _ _ (gz_write_m_h _ _ _ _)). intros x Hx. exact (eq_trans Hx H1).
  Qed.
End WHave.

 
Section WHaveI.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.
  #[local] Abbreviation GEI := (fun g0 e msg => GzSetparamsRunHPf.gz_error_h_have hk g0 e msg).

  Lemma gzfwrite_m_h : forall g a src size nitems,
    rets_h (fun r => gz_have (snd r) = gz_have g) (GzPut_m.gzfwrite_m hk g a src size nitems).
  Proof.
    intros g a src size nitems. unfold GzPut_m.gzfwrite_m.
    match goal with |- rets_h _ (if ?c then _ else _) => destruct c end; [apply GzSetparamsRunHPf.rets_ret_h; reflexivity|].
    apply (GzSetparamsRunHPf.rets_bind2_h (fun g1 => gz_have g1 = gz_have g)); [apply GzSetparamsRunHPf.gz_error_h_have|].
    intros g1 H1.
    match goal with |- rets_h _ (if ?c then _ else _) => destruct c end.
    - apply (GzSetparamsRunHPf.rets_bind2_h (fun g2 => gz_have g2 = gz_have g1)); [apply GzSetparamsRunHPf.gz_error_h_have|].
      intros g2 H2. apply GzSetparamsRunHPf.rets_ret_h. exact (eq_trans H2 H1).
    - cbv zeta. match goal with |- rets_h _ (if ?c then _ else _) => destruct c end;
        [apply GzSetparamsRunHPf.rets_ret_h; exact H1|].
      apply (GzSetparamsRunHPf.rets_bind2_h (fun rg => gz_have (snd rg) = gz_have g1));
        [apply (gz_write_m_h hk _ StrError.strerror_m GEI)|].
      intros [put g2] H2. cbn [snd] in H2. cbv beta iota. apply GzSetparamsRunHPf.rets_ret_h. exact (eq_trans H2 H1).
  Qed.

  Lemma gzputc_m_h : forall g a c, rets_h (fun r => gz_have (snd r) = gz_have g) (GzPut_m.gzputc_m hk g a c).
  Proof.
    intros g a c. unfold GzPut_m.gzputc_m.
    match goal with |- rets_h _ (if ?c then _ else _) => destruct c end; [apply GzSetparamsRunHPf.rets_ret_h; reflexivity|].
    apply (GzSetparamsRunHPf.rets_bind2_h (fun g1 => gz_have g1 = gz_have g)); [apply GzSetparamsRunHPf.gz_error_h_have|].
    intros g1 H1.
    apply (GzSetparamsRunHPf.rets_bind2_h (fun rg => gz_have (snd rg) = gz_have g1)).
    { apply GzSetparamsRunHPf.rets_if_h; [apply GzSetparamsRunHPf.rets_ret_h; reflexivity |
        apply (GzSetparamsRunHPf.gz_zero_m_h hk _ StrError.strerror_m GEI)]. }
    intros [z g2] H2. cbn [snd] in H2. cbv beta iota.
    destruct (z =? -1); [apply GzSetparamsRunHPf.rets_ret_h; exact (eq_trans H2 H1)|].
    apply (GzSetparamsRunHPf.rets_bind2_h (fun rg => gz_have (snd rg) = gz_have g2));
      [apply (gz_write_m_h hk _ StrError.strerror_m GEI)|].
    intros [put g3] H3. cbn [snd] in H3. cbv beta iota. apply GzSetparamsRunHPf.rets_ret_h.
    exact (eq_trans H3 (eq_trans H2 H1)).
  Qed.

  Lemma gzputs_m_h : forall g a str, rets_h (fun r => gz_have (snd r) = gz_have g) (GzPut_m.gzputs_m hk g a str).
  Proof.
    intros g a str. unfold GzPut_m.gzputs_m.
    match goal with |- rets_h _ (if ?c then _ else _) => destruct c end; [apply GzSetparamsRunHPf.rets_ret_h; reflexivity|].
    apply (GzSetparamsRunHPf.rets_bind2_h (fun g1 => gz_have g1 = gz_have g)); [apply GzSetparamsRunHPf.gz_error_h_have|].
    intros g1 H1. cbv zeta.
    match goal with |- rets_h _ (if ?c then _ else _) => destruct c end.
    - apply (GzSetparamsRunHPf.rets_bind2_h (fun g2 => gz_have g2 = gz_have g1)); [apply GzSetparamsRunHPf.gz_error_h_have|].
      intros g2 H2. apply GzSetparamsRunHPf.rets_ret_h. exact (eq_trans H2 H1).
    - apply (GzSetparamsRunHPf.rets_bind2_h (fun rg => gz_have (snd rg) = gz_have g1));
        [apply (gz_write_m_h hk _ StrError.strerror_m GEI)|].
      intros [put g2] H2. cbn [snd] in H2. cbv beta iota. apply GzSetparamsRunHPf.rets_ret_h. exact (eq_trans H2 H1).
  Qed.

  Lemma gzflush_m_h : forall g flush, rets_h (fun r => gz_have (snd r) = gz_have g) (GzFlushM.gzflush_m hk g flush).
  Proof.
    intros g flush. unfold GzFlushM.gzflush_m.
    match goal with |- rets_h _ (if ?c then _ else _) => destruct c end; [apply GzSetparamsRunHPf.rets_ret_h; reflexivity|].
    apply (GzSetparamsRunHPf.rets_bind2_h (fun g1 => gz_have g1 = gz_have g)); [apply GzSetparamsRunHPf.gz_error_h_have|].
    intros g1 H1.
    match goal with |- rets_h _ (if ?c then _ else _) => destruct c end; [apply GzSetparamsRunHPf.rets_ret_h; exact H1|].
    apply (GzSetparamsRunHPf.rets_bind2_h (fun p => gz_have (snd p) = gz_have g1)).
    { apply GzSetparamsRunHPf.rets_if_h; [apply GzSetparamsRunHPf.rets_ret_h; reflexivity |
        apply (GzSetparamsRunHPf.gz_zero_m_h hk _ StrError.strerror_m GEI)]. }
    intros [r g2] H2. cbn [snd] in H2. cbv beta iota.
    match goal with |- rets_h _ (if ?c then _ else _) => destruct c end;
      [apply GzSetparamsRunHPf.rets_ret_h; exact (eq_trans H2 H1)|].
    apply (GzSetparamsRunHPf.rets_bind2_h (fun p => gz_have (snd p) = gz_have g2));
      [apply (GzSetparamsRunHPf.gz_comp_m_h hk _ StrError.strerror_m GEI)|].
    intros [r3 g3] H3. cbn [snd] in H3. cbv beta iota. apply GzSetparamsRunHPf.rets_ret_h.
    exact (eq_trans H3 (eq_trans H2 H1)).
  Qed.
End WHaveI.

 
Lemma runS_rets_h : forall {A} n j garb (m : GH -> SMG A) own R (P : A -> Prop),
  GzRunS.gz_runS n j garb m own R -> rets_h P (m (ZHooksS.hooksS garb)) ->
  GzRunS.gz_runS n j garb m own (fun a _ => P a).
Proof.
  intros A n j garb m own R P H HP gh L SW.
  destruct (H gh L SW) as (a & gh' & E & S & C & EV & T & K & Q & Pk & SW' & _).
  exists a, gh'. split; [exact E|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
  split; [exact T|]. split; [exact K|]. split; [exact Q|]. split; [exact Pk|]. split; [exact SW'|].
  exact (HP gh a gh' E).
Qed.

#[local] Abbreviation H0 := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation GE0 := (fun g0 e msg => GzSetparamsRunHPf.gz_error_h_have H0 g0 e msg).

Theorem gzwrite_run_h : GzWriteHaveKeep.gzwrite_run_h_stmt.
Proof.
  intros g a src len WOK LN LS.
  apply (runS_rets_h _ _ _ _ _ _ _ (GzWritePf.gzwrite_run g a src len WOK LN LS)).
  exact (gzwrite_m_h H0 (GzErrorS.gz_error_h H0) StrError.strerror_m GE0 g a src len).
Qed.

Theorem gzfwrite_run_h : GzWriteHaveKeep.gzfwrite_run_h_stmt.
Proof.
  intros g a src size nitems WOK S N SN SL.
  apply (runS_rets_h _ _ _ _ _ _ _
           (GzPutRunPf.gzfwrite_run GzWritePf.gz_write_run_pb GzWriteRunPf.gz_write_lfr g a src size nitems WOK S N SN SL)).
  exact (gzfwrite_m_h H0 g a src size nitems).
Qed.

Theorem gzputc_run_h : GzWriteHaveKeep.gzputc_run_h_stmt.
Proof.
  intros g a c WOK.
  apply (runS_rets_h _ _ _ _ _ _ _
           (GzPutRunPf.gzputc_run GzCompRunPf.gz_zero_run_fine_pb GzWritePf.gz_write_run_pb GzWriteRunPf.gz_write_lfr g a c WOK)).
  exact (gzputc_m_h H0 g a c).
Qed.

Theorem gzputs_run_h : GzWriteHaveKeep.gzputs_run_h_stmt.
Proof.
  intros g a str WOK BL.
  apply (runS_rets_h _ _ _ _ _ _ _
           (GzPutRunPf.gzputs_run GzWritePf.gz_write_run_pb GzWriteRunPf.gz_write_lfr g a str WOK BL)).
  exact (gzputs_m_h H0 g a str).
Qed.

Theorem gzflush_m_h_thm : GzWriteHaveKeep.gzflush_m_h_stmt.
Proof. intros G hk g flush s r g' s' E. exact (gzflush_m_h hk g flush s (r, g') s' E). Qed.
