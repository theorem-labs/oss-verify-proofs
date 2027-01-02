(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader DeflateGz Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunFacts GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzSetparamsM GzSetparamsRun GzSetparamsRunPf GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsRunH.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
Definition rets_h {G A} (P : A -> Prop) (m : SM G A) : Prop := forall s a s', m s = MRet (a, s') -> P a.

Lemma rets_ret_h : forall {G A} (P : A -> Prop) a, P a -> @rets_h G A P (sret a).
Proof. intros G A P a H s a' s' E. unfold sret in E. injection E as <- _. exact H. Qed.

Lemma rets_bind2_h : forall {G A B} (P1 : A -> Prop) (P : B -> Prop) (m : SM G A) (k : A -> SM G B),
  rets_h P1 m -> (forall a, P1 a -> rets_h P (k a)) -> rets_h P (sbind m k).
Proof.
  intros G A B P1 P m k H1 H s b s' E. unfold sbind in E.
  destruct (m s) as [[a s1]|bs k'|c|k'] eqn:E1; cbn [mbind fst snd] in E; try discriminate.
  exact (H a (H1 s a s1 E1) s1 b s' E).
Qed.

Lemma rets_bind_h : forall {G A B} (P : B -> Prop) (m : SM G A) (k : A -> SM G B),
  (forall a, rets_h P (k a)) -> rets_h P (sbind m k).
Proof.
  intros G A B P m k H. apply (rets_bind2_h (fun _ => True)); [intros s a s' _; exact I | intros a _; exact (H a)].
Qed.

Lemma rets_if_h : forall {G A} (P : A -> Prop) (c : bool) (m1 m2 : SM G A),
  rets_h P m1 -> rets_h P m2 -> rets_h P (if c then m1 else m2).
Proof. intros G A P c m1 m2 H1 H2. destruct c; assumption. Qed.

Lemma rets_weaken_h : forall {G A} (P Q : A -> Prop) (m : SM G A), rets_h P m -> (forall a, P a -> Q a) -> rets_h Q m.
Proof. intros G A P Q m H W s a s' E. exact (W a (H s a s' E)). Qed.

 
Lemma defl_step_h : forall g ext flush, gz_have (fst (fst (fst (GzWrite_m.defl_step g ext flush)))) = gz_have g.
Proof.
  intros g ext flush. unfold GzWrite_m.defl_step.
  destruct (gz_strm g); [reflexivity | | reflexivity].
  match goal with |- context [DeflateGz.deflate_gm ?a ?b ?c ?d] => destruct (DeflateGz.deflate_gm a b c d) end.
  reflexivity.
Qed.

Lemma reset_strm_h : forall g, gz_have (GzWrite_m.reset_strm g) = gz_have g.
Proof.
  intros g. unfold GzWrite_m.reset_strm.
  destruct (gz_strm g); [reflexivity | | reflexivity].
  match goal with |- context [Api14.deflateReset14_m ?a ?b] => destruct (Api14.deflateReset14_m a b) end.
  reflexivity.
Qed.

Lemma params_step_have : forall g lv st, gz_have (GzSetparamsM.params_step g lv st) = gz_have g.
Proof.
  intros g lv st. unfold GzSetparamsM.params_step.
  destruct (gz_strm g); [reflexivity | | reflexivity].
  match goal with |- context [DeflateGz.deflateParams_pm ?a ?b ?c ?d ?e] => destruct (DeflateGz.deflateParams_pm a b c d e) end.
  reflexivity.
Qed.

 
Lemma gz_error_h_have : forall {G} (hk : ZHooksS.gzhooks G) g e msg,
  rets_h (fun g' => gz_have g' = gz_have g) (GzErrorS.gz_error_h hk g e msg).
Proof.
  intros G hk g e msg. unfold GzErrorS.gz_error_h.
  apply rets_bind_h; intros _.
  destruct msg as [s|].
  - destruct (e =? Z_MEM_ERROR).
    + apply rets_ret_h. destruct (GzErrorRun.gz_error_m_errmsg g e (Some s) None) as (e' & m' & E & _). rewrite E. reflexivity.
    + apply rets_bind_h; intros r. apply rets_ret_h.
      destruct (GzErrorRun.gz_error_m_errmsg g e (Some s) (option_map fst r)) as (e' & m' & E & _). rewrite E. reflexivity.
  - apply rets_ret_h. destruct (GzErrorRun.gz_error_m_errmsg g e None None) as (e' & m' & E & _). rewrite E. reflexivity.
Qed.

Section HaveKeep.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.
  Variable gzerr_m : gzst -> Z -> option (list Z) -> SM G gzst.
  Variable strerror_m : Z -> list Z.
  Hypothesis GE : forall g e msg, rets_h (fun g' => gz_have g' = gz_have g) (gzerr_m g e msg).

  Lemma gzerr_then_h : forall {B} (x : gzst) (e : Z) (msg : option (list Z)) (H : Z) (f : gzst -> B) (Q : B -> Prop),
    gz_have x = H -> (forall g1, gz_have g1 = H -> Q (f g1)) ->
    rets_h Q (sbind (gzerr_m x e msg) (fun g1 => sret (f g1))).
  Proof using GE.
    intros B x e msg H f Q Hx HQ. apply (rets_bind2_h (fun g1 => gz_have g1 = gz_have x)); [apply GE|].
    intros g1 H1. apply rets_ret_h. apply HQ. rewrite H1. exact Hx.
  Qed.

  Lemma write0_h : forall g bs, rets_h (fun rg => gz_have (snd rg) = gz_have g) (GzWrite_m.write0 hk g bs).
  Proof using.
    intros g bs. unfold GzWrite_m.write0.
    apply rets_bind_h; intros _. apply rets_bind_h; intros r. apply rets_ret_h. reflexivity.
  Qed.

  Lemma wr_direct_h : forall fuel g ext,
    rets_h (fun r => gz_have (snd (fst r)) = gz_have g) (GzWrite_m.wr_direct hk fuel g ext).
  Proof using.
    induction fuel as [|f IH]; intros g ext; cbn [GzWrite_m.wr_direct].
    - apply rets_ret_h. reflexivity.
    - destruct (gz_avail_in g =? 0); [apply rets_ret_h; reflexivity|].
      apply (rets_bind2_h (fun rg => gz_have (snd rg) = gz_have g)); [apply write0_h|].
      intros [r g1] H1. cbn [snd] in H1. cbv beta iota.
      destruct (r <? 0); [apply rets_ret_h; exact H1|].
      unfold GzWrite_m.in_adv. cbv beta iota zeta.
      apply (rets_weaken_h _ _ _ (IH _ _)). intros a Ha. rewrite Ha. exact H1.
  Qed.

  Lemma wr_out_h : forall fuel g, rets_h (fun r => gz_have (snd r) = gz_have g) (GzWrite_m.wr_out hk fuel g).
  Proof using.
    induction fuel as [|f IH]; intros g; cbn [GzWrite_m.wr_out].
    - apply rets_ret_h. reflexivity.
    - cbv zeta. destruct (gz_next g <? GzWrite_m.ptr_off (gz_next_out g)); [|apply rets_ret_h; reflexivity].
      apply (rets_bind2_h (fun rg => gz_have (snd rg) = gz_have g)); [apply write0_h|].
      intros [r g1] H1. cbn [snd] in H1. cbv beta iota.
      destruct (r <? 0); [apply rets_ret_h; exact H1|].
      apply (rets_weaken_h _ _ _ (IH _)). intros a Ha. rewrite Ha. exact H1.
  Qed.

  Lemma dloop_h : forall fuel g ext flush ret,
    rets_h (fun r => gz_have (snd (fst r)) = gz_have g) (GzWrite_m.dloop hk fuel g ext flush ret).
  Proof using.
    induction fuel as [|f IH]; intros g ext flush ret; cbn [GzWrite_m.dloop].
    - apply rets_ret_h. reflexivity.
    - cbv zeta.
      apply (rets_bind2_h (fun og => gz_have (snd og) = gz_have g)).
      { apply rets_if_h; [apply wr_out_h | apply rets_ret_h; reflexivity]. }
      intros [ok g1] H1. cbn [snd] in H1. cbv beta iota.
      destruct (negb ok); [apply rets_ret_h; exact H1|].
      match goal with |- context [GzWrite_m.defl_step ?x ext flush] =>
        assert (H2 : gz_have x = gz_have g) by (destruct (gz_avail_out g1 =? 0); exact H1);
        pose proof (defl_step_h x ext flush) as H3;
        destruct (GzWrite_m.defl_step x ext flush) as [[[g3 ext3] rc] made] end.
      cbn [fst] in H3. cbv beta iota.
      destruct (rc =? GzWrite_m.ZW_STREAM_ERROR); [apply rets_ret_h; exact (eq_trans H3 H2)|].
      destruct (made =? 0); [apply rets_ret_h; exact (eq_trans H3 H2)|].
      apply (rets_weaken_h _ _ _ (IH _ _ _ _)). intros a Ha. rewrite Ha. exact (eq_trans H3 H2).
  Qed.

  Lemma gz_init_h : forall g, rets_h (fun rg => gz_have (snd rg) = gz_have g) (GzWrite_m.gz_init_m hk gzerr_m g).
  Proof using GE.
    intros g. unfold GzWrite_m.gz_init_m. cbv zeta.
    apply rets_bind_h; intros ri. cbv beta. destruct ri as [[bi fi]|].
    2: { apply (gzerr_then_h g _ _ (gz_have g) (fun g1 => (-1, g1))); [reflexivity | intros g1 H1; exact H1]. }
    destruct (negb (gz_direct g =? 0)); [apply rets_ret_h; reflexivity|].
    apply rets_bind_h; intros ro. cbv beta. destruct ro as [[bo fo]|].
    2: { apply rets_bind_h; intros _.
         apply (gzerr_then_h g _ _ (gz_have g) (fun g1 => (-1, g1))); [reflexivity | intros g1 H1; exact H1]. }
    apply rets_bind_h; intros [od zr]. cbv beta iota. destruct od as [ds|].
    - destruct (zr_rc zr =? Z_OK); [apply rets_ret_h; reflexivity|].
      apply rets_bind_h; intros _. apply rets_bind_h; intros _.
      apply (gzerr_then_h g _ _ (gz_have g) (fun g1 => (-1, g1))); [reflexivity | intros g1 H1; exact H1].
    - apply rets_bind_h; intros _. apply rets_bind_h; intros _.
      apply (gzerr_then_h g _ _ (gz_have g) (fun g1 => (-1, g1))); [reflexivity | intros g1 H1; exact H1].
  Qed.

  Lemma gz_comp_tail_h : forall g ext flush,
    rets_h (fun r => gz_have (snd (fst r)) = gz_have g) (GzWrite_m.gz_comp_tail hk gzerr_m strerror_m g ext flush).
  Proof using GE.
    intros g ext flush. unfold GzWrite_m.gz_comp_tail.
    destruct (negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (flush =? GzWrite_m.ZW_NO_FLUSH)); [apply rets_ret_h; reflexivity|].
    cbv zeta.
    match goal with |- rets_h _ (sbind (GzWrite_m.dloop hk _ ?x ext flush Z_OK) _) =>
      assert (H0 : gz_have x = gz_have g) by (destruct (gz_reset g =? 0); [reflexivity | exact (reset_strm_h g)]);
      apply (rets_bind2_h (fun cg => gz_have (snd (fst cg)) = gz_have x)); [apply dloop_h|] end.
    intros [[co g1] ext1] H1. cbn [fst snd] in H1. cbv beta iota.
    destruct co as [|ret|].
    - apply rets_ret_h. cbn [fst snd]. destruct (flush =? GzWrite_m.ZW_FINISH); exact (eq_trans H1 H0).
    - apply rets_bind_h; intros e. cbv beta.
      match goal with |- rets_h _ (sbind (gzerr_m ?x _ _) _) =>
        apply (gzerr_then_h x _ _ (gz_have g) (fun g4 => (-1, g4, ext1)));
          [destruct (e =? GzWrite_m.EAGAIN_W); destruct (flush =? GzWrite_m.ZW_FINISH); try destruct (ret =? GzWrite_m.ZW_STREAM_END);
           exact (eq_trans H1 H0) | intros g4 H4; exact H4] end.
    - apply (gzerr_then_h g1 _ _ (gz_have g) (fun g4 => (-1, g4, ext1))); [exact (eq_trans H1 H0) | intros g4 H4; exact H4].
  Qed.

  Lemma gz_comp_x_h : forall g ext flush,
    rets_h (fun r => gz_have (snd (fst r)) = gz_have g) (GzWrite_m.gz_comp_x hk gzerr_m strerror_m g ext flush).
  Proof using GE.
    intros g ext flush. unfold GzWrite_m.gz_comp_x.
    apply (rets_bind2_h (fun rg => gz_have (snd rg) = gz_have g)).
    { apply rets_if_h; [apply gz_init_h | apply rets_ret_h; reflexivity]. }
    intros [r0 g1] H1. cbn [snd] in H1. cbv beta iota.
    destruct (r0 =? -1); [apply rets_ret_h; exact H1|].
    destruct (negb (gz_direct g1 =? 0)).
    - apply (rets_bind2_h (fun og => gz_have (snd (fst og)) = gz_have g1)); [apply wr_direct_h|].
      intros [[ok g2] ext2] H2. cbn [fst snd] in H2. cbv beta iota.
      destruct ok; [apply rets_ret_h; exact (eq_trans H2 H1)|].
      unfold GzWrite_m.werr.
      apply (rets_bind2_h (fun g3 => gz_have g3 = gz_have g)).
      + apply rets_bind_h; intros e.
        apply (rets_weaken_h _ _ _ (GE _ _ _)). intros g3 H3. rewrite H3.
        destruct (e =? GzWrite_m.EAGAIN_W); exact (eq_trans H2 H1).
      + intros g3 H3. apply rets_ret_h. exact H3.
    - destruct (gz_finish g1 =? 0).
      + apply (rets_weaken_h _ _ _ (gz_comp_tail_h _ _ _)). intros a Ha. exact (eq_trans Ha H1).
      + cbv zeta.
        match goal with |- rets_h _ (if ?c then _ else _) => destruct c end.
        * apply (rets_weaken_h _ _ _ (gz_comp_tail_h _ _ _)). intros a Ha. exact (eq_trans Ha H1).
        * match goal with |- rets_h _ (sbind (GzWrite_m.gz_comp_tail hk gzerr_m strerror_m ?x _ _) _) =>
            apply (rets_bind2_h (fun rf => gz_have (snd (fst rf)) = gz_have x)); [apply gz_comp_tail_h|] end.
          intros [[r1 g2] e2] H2. cbn [fst snd] in H2. cbv beta iota.
          destruct (r1 =? -1).
          -- apply rets_ret_h. exact (eq_trans H2 H1).
          -- apply (rets_weaken_h _ _ _ (gz_comp_tail_h _ _ _)). intros a Ha. exact (eq_trans Ha (eq_trans H2 H1)).
  Qed.

  Lemma gz_comp_m_h : forall g flush,
    rets_h (fun r => gz_have (snd r) = gz_have g) (GzWrite_m.gz_comp_m hk gzerr_m strerror_m g flush).
  Proof using GE.
    intros g flush. unfold GzWrite_m.gz_comp_m.
    apply (rets_bind2_h (fun r => gz_have (snd (fst r)) = gz_have g)); [apply gz_comp_x_h|].
    intros [[r g1] e1] H1. apply rets_ret_h. exact H1.
  Qed.

  Lemma zero_loop_h : forall fuel first g,
    rets_h (fun r => gz_have (snd r) = gz_have g) (GzWrite_m.zero_loop hk gzerr_m strerror_m fuel first g).
  Proof using GE.
    induction fuel as [|f IH]; intros first g; cbn [GzWrite_m.zero_loop].
    - apply rets_ret_h. reflexivity.
    - cbv zeta.
      apply (rets_bind2_h (fun rg => gz_have (snd rg) = gz_have g)).
      { apply (rets_weaken_h _ _ _ (gz_comp_m_h _ _)). intros a Ha. rewrite Ha. destruct first; reflexivity. }
      intros [r g1] H1. cbn [snd] in H1. cbv beta iota.
      destruct (r =? -1); [apply rets_ret_h; exact H1|].
      match goal with |- rets_h _ (if ?c then _ else _) => destruct c end; [apply rets_ret_h; exact H1|].
      apply (rets_weaken_h _ _ _ (IH _ _)). intros a Ha. exact (eq_trans Ha H1).
  Qed.

  Lemma gz_zero_m_h : forall g,
    rets_h (fun r => gz_have (snd r) = gz_have g) (GzWrite_m.gz_zero_m hk gzerr_m strerror_m g).
  Proof using GE.
    intros g. unfold GzWrite_m.gz_zero_m.
    apply (rets_bind2_h (fun rg => gz_have (snd rg) = gz_have g)).
    { apply rets_if_h; [apply gz_init_h | apply rets_ret_h; reflexivity]. }
    intros [r0 g1] H1. cbn [snd] in H1. cbv beta iota.
    destruct (r0 =? -1); [apply rets_ret_h; exact H1|].
    apply (rets_bind2_h (fun rg => gz_have (snd rg) = gz_have g1)).
    { apply rets_if_h; [apply rets_ret_h; reflexivity | apply gz_comp_m_h]. }
    intros [r1 g2] H2. cbn [snd] in H2. cbv beta iota.
    destruct (r1 =? -1); [apply rets_ret_h; exact (eq_trans H2 H1)|].
    apply (rets_weaken_h _ _ _ (zero_loop_h _ _ _)). intros a Ha. exact (eq_trans Ha (eq_trans H2 H1)).
  Qed.

  Lemma gzsetparams_m_h : forall g lv st,
    rets_h (fun r => gz_have (snd r) = gz_have g) (GzSetparamsM.gzsetparams_m hk gzerr_m strerror_m g lv st).
  Proof using GE.
    intros g lv st. unfold GzSetparamsM.gzsetparams_m.
    match goal with |- rets_h _ (if ?c then _ else _) => destruct c end; [apply rets_ret_h; reflexivity|].
    apply (rets_bind2_h (fun g1 => gz_have g1 = gz_have g)); [apply GE|].
    intros g1 H1.
    destruct ((lv =? gz_level g1) && (st =? gz_strategy g1)); [apply rets_ret_h; exact H1|].
    apply (rets_bind2_h (fun rz => gz_have (snd rz) = gz_have g1)).
    { apply rets_if_h; [apply rets_ret_h; reflexivity | apply gz_zero_m_h]. }
    intros [r1 g2] H2. cbn [snd] in H2. cbv beta iota.
    destruct (r1 =? -1); [apply rets_ret_h; exact (eq_trans H2 H1)|].
    apply (rets_bind2_h (fun rc => gz_have (snd rc) = gz_have g2)).
    { apply rets_if_h; [apply rets_ret_h; reflexivity|].
      apply rets_if_h; [apply rets_ret_h; exact (params_step_have g2 lv st)|].
      apply (rets_bind2_h (fun rc => gz_have (snd rc) = gz_have g2)); [apply gz_comp_m_h|].
      intros [r2 g3] H3. cbn [snd] in H3. cbv beta iota. apply rets_ret_h. cbn [snd].
      destruct (r2 =? -1); [exact H3 | exact (eq_trans (params_step_have g3 lv st) H3)]. }
    intros [r2 g4] H4. cbn [snd] in H4. cbv beta iota.
    destruct (r2 =? -1); apply rets_ret_h; exact (eq_trans H4 (eq_trans H2 H1)).
  Qed.
End HaveKeep.

 
Lemma runL_rets_h : forall {A} n j garb (m : GH -> SMG A) own R (P : A -> Prop),
  GzRunFacts.gz_runL n j garb m own R -> rets_h P (m (ZHooksS.hooksS garb)) ->
  GzRunFacts.gz_runL n j garb m own (fun a _ => P a).
Proof.
  intros A n j garb m own R P H HP gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & Pk & SW' & _).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
  split; [exact T|]. split; [exact K|]. split; [exact Q|]. split; [exact Pk|]. split; [exact SW'|].
  exact (HP gh a gh' E).
Qed.

 
Theorem gzsetparams_run_h : GzSetparamsRunH.gzsetparams_run_h_stmt.
Proof.
  intros g lv st WOK.
  apply (runL_rets_h _ _ _ _ _ _ _
           (GzSetparamsRunPf.gzsetparams_run_mode GzCompRunPf.gz_zero_run_fine GzCompRunPf.gz_comp_run_bufs g lv st WOK)).
  exact (gzsetparams_m_h (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0)) StrError.strerror_m
           (fun g0 e msg => gz_error_h_have _ g0 e msg) g lv st).
Qed.
