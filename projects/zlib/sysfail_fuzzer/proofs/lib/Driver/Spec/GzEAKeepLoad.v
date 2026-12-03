(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzGetsM GzRdOpsM StrError GzReadFuel GzReadCP0.
Import ListNotations.
Open Scope Z_scope.

 
Definition gz_ea (g : gzst) : Prop := gz_how g <> COPY -> gz_eof g <> 0 -> gz_again g = 0 \/ gz_avail_in g = 0.
 
Definition gz_ea0 (g : gzst) : Prop := gz_how g <> COPY -> gz_eof g <> 0 -> gz_again g = 0.
Lemma ea_of_ea0 : forall g, gz_ea0 g -> gz_ea g.
Proof. intros g H N E. left. exact (H N E). Qed.

 
Definition ear (m0 : Z) (g : gzst) : Prop := gz_mode g = m0 -> gz_ea g.

 
Lemma ear_error_m : forall m0 g e m a, ear m0 g -> ear m0 (gz_error_m g e m a).
Proof. intros m0 g e m a H. unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; exact H. Qed.

Lemma ea0_error_m : forall g e m a, gz_ea0 g -> gz_ea0 (gz_error_m g e m a).
Proof. intros g e m a H. unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; exact H. Qed.

 
Lemma ear_error_h : forall m0 {G} (hk : ZHooksS.gzhooks G) g e m s g' s',
  ear m0 g -> GzErrorS.gz_error_h hk g e m s = MRet (g', s') -> ear m0 g'.
Proof.
  intros m0 G hk g e m s g' s' E H. unfold GzErrorS.gz_error_h in H.
  apply GzReadCP0.sbind_mret in H as (u & s1 & _ & H).
  destruct m as [str|].
  - destruct (e =? Z_MEM_ERROR).
    + apply GzReadCP0.sret_mret in H as (-> & _). apply ear_error_m. exact E.
    + apply GzReadCP0.sbind_mret in H as (r & s2 & _ & H). apply GzReadCP0.sret_mret in H as (-> & _).
      apply ear_error_m. exact E.
  - apply GzReadCP0.sret_mret in H as (-> & _). apply ear_error_m. exact E.
Qed.

Lemma ea0_error_h : forall {G} (hk : ZHooksS.gzhooks G) g e m s g' s',
  gz_ea0 g -> GzErrorS.gz_error_h hk g e m s = MRet (g', s') -> gz_ea0 g'.
Proof.
  intros G hk g e m s g' s' E H. unfold GzErrorS.gz_error_h in H.
  apply GzReadCP0.sbind_mret in H as (u & s1 & _ & H).
  destruct m as [str|].
  - destruct (e =? Z_MEM_ERROR).
    + apply GzReadCP0.sret_mret in H as (-> & _). apply ea0_error_m. exact E.
    + apply GzReadCP0.sbind_mret in H as (r & s2 & _ & H). apply GzReadCP0.sret_mret in H as (-> & _).
      apply ea0_error_m. exact E.
  - apply GzReadCP0.sret_mret in H as (-> & _). apply ea0_error_m. exact E.
Qed.

Section Keep.
  Variable strerror_m : Z -> list Z.
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

   
  Lemma ea0_load : forall {G} (hk : ZHooksS.gzhooks G) g len s r s',
    gz_load_m strerror_m err hk g len s = MRet (r, s') -> (gz_how g = COPY \/ gz_eof g = 0) -> gz_ea0 (snd r).
  Proof.
    intros G hk g len s r s' H P. unfold gz_load_m in H.
    assert (P1 : gz_ea0 (gz_set_again 1 (gz_set_again 0 g))).
    { intros N F. destruct P as [C|E0]; [exact (False_ind _ (N C)) | exact (False_ind _ (F E0))]. }
    assert (P0 : forall X, gz_again X = 0 -> gz_ea0 X) by (intros X A _ _; exact A).
    apply GzReadCP0.sbind_mret in H as (u & s1 & _ & H).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & s2 & _ & H).
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & s3 & _ & H).
      destruct (e =? EAGAIN).
      + destruct (negb (length bytes =? 0)%nat).
        * apply GzReadCP0.sret_mret in H as (-> & _). exact P1.
        * apply GzReadCP0.sbind_mret in H as (g2 & s4 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          exact (ea0_error_h hk _ _ _ s3 g2 s4 P1 E2).
      + apply GzReadCP0.sbind_mret in H as (g2 & s4 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        refine (ea0_error_h hk _ _ _ s3 g2 s4 _ E2). apply P0. reflexivity.
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & _); apply P0; reflexivity.
  Qed.

  Section Mode.
    Variable m0 : Z.

     
    Lemma ear_avail : forall {G} (hk : ZHooksS.gzhooks G) g s r s',
      ear m0 g -> gz_avail_m strerror_m err hk g s = MRet (r, s') -> ear m0 (snd r).
    Proof.
      intros G hk g s r s' E H. unfold gz_avail_m in H.
      destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))).
      { apply GzReadCP0.sret_mret in H as (-> & _). exact E. }
      destruct (negb (gz_eof g =? 0)) eqn:EE.
      { apply GzReadCP0.sret_mret in H as (-> & _). exact E. }
      apply negb_false_iff, Z.eqb_eq in EE.
      destruct (gz_in g) as [[bi ii]|].
      2: { apply GzReadCP0.sret_mret in H as (-> & _). exact E. }
      apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H).
      pose proof (ea0_load hk _ _ s _ s1 E1 (or_intror EE)) as A1. cbn [snd] in A1.
      destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); intros _; apply ea_of_ea0; exact A1.
    Qed.

     
    Lemma ear_inf_reset : forall {G} (hk : ZHooksS.gzhooks G) g s g' s',
      ear m0 g -> gz_inf_reset hk g s = MRet (g', s') -> ear m0 g'.
    Proof.
      intros G hk g s g' s' E H. unfold gz_inf_reset in H.
      destruct (gz_strm g) as [| |z st].
      - apply GzReadCP0.sret_mret in H as (-> & _). exact E.
      - apply GzReadCP0.sret_mret in H as (-> & _). exact E.
      - apply GzReadCP0.sbind_mret in H as ([[st' z'] x] & s1 & _ & H). apply GzReadCP0.sret_mret in H as (-> & _).
        exact E.
    Qed.

     
    Lemma ear_look_alloc : forall {G} (hk : ZHooksS.gzhooks G) g s r s',
      ear m0 g -> gz_look_alloc err hk g s = MRet (r, s') -> ear m0 (snd r).
    Proof.
      intros G hk g s r s' E H. unfold gz_look_alloc in H.
      destruct (negb (gz_size g =? 0)).
      { apply GzReadCP0.sret_mret in H as (-> & _). exact E. }
      apply GzReadCP0.sbind_mret in H as (ri & s1 & _ & H).
      apply GzReadCP0.sbind_mret in H as (ro & s2 & _ & H).
      destruct ri as [[bi fi]|], ro as [[bo fo]|].
      - apply GzReadCP0.sbind_mret in H as ([ost zr] & s3 & _ & H).
        destruct ost as [st|].
        + apply GzReadCP0.sret_mret in H as (-> & _). intros _ _ _. right. reflexivity.
        + apply GzReadCP0.sbind_mret in H as (u1 & s4 & _ & H). apply GzReadCP0.sbind_mret in H as (u2 & s5 & _ & H).
          apply GzReadCP0.sbind_mret in H as (g2 & s6 & E6 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          refine (ear_error_h m0 hk _ _ _ s5 g2 s6 _ E6). intros _ _ _. right. reflexivity.
      - apply GzReadCP0.sbind_mret in H as (u1 & s4 & _ & H). apply GzReadCP0.sbind_mret in H as (u2 & s5 & _ & H).
        apply GzReadCP0.sbind_mret in H as (g2 & s6 & E6 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        refine (ear_error_h m0 hk _ _ _ s5 g2 s6 _ E6). exact E.
      - apply GzReadCP0.sbind_mret in H as (u1 & s4 & _ & H). apply GzReadCP0.sbind_mret in H as (u2 & s5 & _ & H).
        apply GzReadCP0.sbind_mret in H as (g2 & s6 & E6 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        refine (ear_error_h m0 hk _ _ _ s5 g2 s6 _ E6). exact E.
      - apply GzReadCP0.sbind_mret in H as (u1 & s4 & _ & H). apply GzReadCP0.sbind_mret in H as (u2 & s5 & _ & H).
        apply GzReadCP0.sbind_mret in H as (g2 & s6 & E6 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        refine (ear_error_h m0 hk _ _ _ s5 g2 s6 _ E6). exact E.
    Qed.

     
    Lemma ear_commit : forall {G} (hk : ZHooksS.gzhooks G) g2 s g3 s' j d,
      gz_how g2 <> COPY -> ear m0 g2 -> gz_inf_reset hk g2 s = MRet (g3, s') ->
      ear m0 (gz_set_direct d (gz_set_junk j (gz_set_how GZIP g3))).
    Proof.
      intros G hk g2 s g3 s' j d N E H.
      pose proof H as H'. apply GzReadCP0.gz_inf_reset_frame in H' as (Hh & _).
      pose proof (ear_inf_reset hk g2 s g3 s' E H) as A3.
      intros M _ F. apply (A3 M); [rewrite Hh; exact N | exact F].
    Qed.

     
    Lemma ear_look : forall {G} (hk : ZHooksS.gzhooks G) g s r s',
      gz_how g <> COPY -> ear m0 g -> gz_look_m strerror_m err hk g s = MRet (r, s') -> ear m0 (snd r).
    Proof.
      intros G hk g s r s' N E H. unfold gz_look_m in H.
      apply GzReadCP0.sbind_mret in H as ([ok g1] & s1 & E1 & H).
      pose proof (ear_look_alloc hk g s (ok, g1) s1 E E1) as A1. cbn [snd] in A1.
      apply GzReadCP0.gz_look_alloc_frame in E1 as (H1 & _). cbn [snd] in H1.
      assert (N1 : gz_how g1 <> COPY) by (rewrite H1; exact N). clear H1.
      destruct (negb ok).
      { apply GzReadCP0.sret_mret in H as (-> & _). exact A1. }
      cbv beta zeta in H.
      destruct ((gz_direct g1 =? -1) || (gz_junk g1 =? 0)).
      - destruct ((gz_junk g1 =? 0) && (gz_avail_in g1 =? 0)).
        + apply GzReadCP0.sbind_mret in H as ([rc g2] & s2 & E2 & H).
          pose proof (ear_avail hk g1 s1 (rc, g2) s2 A1 E2) as A2. cbn [snd] in A2.
          pose proof (GzReadCP0.gz_avail_cp0 strerror_m hk g1 s1 (rc, g2) s2 N1 E2) as N2. cbn [snd] in N2.
          destruct (rc =? -1).
          { apply GzReadCP0.sret_mret in H as (-> & _). exact A2. }
          destruct (gz_avail_in g2 =? 0).
          { apply GzReadCP0.sret_mret in H as (-> & _). exact A2. }
          apply GzReadCP0.sbind_mret in H as (g3 & s3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          exact (ear_commit hk g2 s2 g3 s3 _ _ N2 A2 E3).
        + apply GzReadCP0.sbind_mret in H as (g3 & s3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          exact (ear_commit hk g1 s1 g3 s3 _ _ N1 A1 E3).
      - apply GzReadCP0.sbind_mret in H as ([rc g2] & s2 & E2 & H).
        pose proof (ear_avail hk g1 s1 (rc, g2) s2 A1 E2) as A2. cbn [snd] in A2.
        pose proof (GzReadCP0.gz_avail_cp0 strerror_m hk g1 s1 (rc, g2) s2 N1 E2) as N2. cbn [snd] in N2.
        destruct (rc =? -1).
        { apply GzReadCP0.sret_mret in H as (-> & _). exact A2. }
        destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4))).
        { apply GzReadCP0.sret_mret in H as (-> & _). exact A2. }
        destruct ((3 <? gz_avail_in g2) && gz_magic4 (gz_in_bytes g2)).
        + apply GzReadCP0.sbind_mret in H as (g3 & s3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          exact (ear_commit hk g2 s2 g3 s3 _ _ N2 A2 E3).
        + apply GzReadCP0.sret_mret in H as (-> & _). intros _ NC. exfalso. exact (NC eq_refl).
    Qed.

    

    Lemma ear_decomp_loop : forall {G} (hk : ZHooksS.gzhooks G) fuel had ret acc g s r s',
      ear m0 g -> gz_decomp_loop strerror_m err hk fuel had ret acc g s = MRet (r, s') -> ear m0 (snd r).
    Proof.
      intros G hk fuel. induction fuel as [|f IH]; intros had ret acc g s r s' E H; cbn [gz_decomp_loop] in H.
      { apply GzReadCP0.sret_mret in H as (-> & _). exact E. }
      apply GzReadCP0.sbind_mret in H as ([rc g1] & s1 & E1 & H).
      assert (A1 : ear m0 g1).
      { destruct (gz_avail_in g =? 0).
        - exact (ear_avail hk g s (rc, g1) s1 E E1).
        - apply GzReadCP0.sret_mret in E1 as (E1 & _). injection E1 as _ ->. exact E. }
      destruct (rc =? -1).
      { apply GzReadCP0.sret_mret in H as (-> & _). exact A1. }
      destruct (gz_avail_in g1 =? 0) eqn:EZ.
      { apply GzReadCP0.sbind_mret in H as (g2 & s2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        destruct (gz_again g1 =? 0).
        - exact (ear_error_h m0 hk g1 _ _ s1 g2 s2 A1 E2).
        - apply GzReadCP0.sret_mret in E2 as (-> & _). exact A1. }
      apply Z.eqb_neq in EZ.
       
      assert (AX : forall X, gz_mode X = gz_mode g1 -> gz_how X = gz_how g1 -> gz_eof X = gz_eof g1 ->
                     gz_again X = gz_again g1 -> ear m0 X).
      { intros X Hm Hh He Ha M NC F. left. rewrite Ha.
        rewrite Hm in M. rewrite Hh in NC. rewrite He in F.
        destruct (A1 M NC F) as [A|A]; [exact A | contradiction (EZ A)]. }
      destruct (gz_strm g1) as [| |z st].
      1, 2: apply GzReadCP0.sret_mret in H as (-> & _); exact A1.
      apply GzReadCP0.sbind_mret in H as ([[[st' zr] hd'] ] & s2 & _ & H).
      cbv zeta in H.
      repeat match goal with
      | H : context [if ?c then _ else _] |- _ => destruct c
      end.
      all: first
        [ apply GzReadCP0.sbind_mret in H as (g3 & s3 & E3 & H); apply GzReadCP0.sret_mret in H as (-> & _);
          refine (ear_error_h m0 hk _ _ _ _ g3 s3 _ E3); apply AX; reflexivity
        | apply GzReadCP0.sret_mret in H as (-> & _);
          first [ intros _ _ _; right; reflexivity | apply AX; reflexivity ]
        | eapply IH; [| exact H]; apply AX; reflexivity ].
    Qed.

     
    Lemma ear_decomp : forall {G} (hk : ZHooksS.gzhooks G) fuel g tgt n s r s',
      gz_how g <> COPY -> ear m0 g -> gz_decomp_m strerror_m err hk fuel g tgt n s = MRet (r, s') -> ear m0 (snd r).
    Proof.
      intros G hk fuel g tgt n s r s' N E H. unfold gz_decomp_m in H.
      apply GzReadCP0.sbind_mret in H as ([[ret bytes] g1] & s1 & E1 & H).
      pose proof (ear_decomp_loop hk fuel n Z_OK [] g s _ s1 E E1) as A1. cbn [snd] in A1.
      assert (N1 : gz_how g1 <> COPY).
      { destruct (GzReadCP0.gz_decomp_loop_how strerror_m hk fuel n Z_OK [] g s _ s1 E1) as [Q|Q]; cbn in Q; rewrite Q;
          [exact N | exact (fun C => GzReadCP0.copy_not_look (eq_sym C))]. }
      cbv zeta in H.
      destruct (ret =? ZIface.Z_STREAM_END); apply GzReadCP0.sret_mret in H as (-> & _); cbn [snd];
        destruct tgt; try destruct (gz_out g1) as [[bo oo]|]; intros M _ F; exact (A1 M N1 F).
    Qed.

     
    Section KeepLoops.
      Variable look : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> ZIface.SM G (Z * gzst).
      Variable dec : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> gz_target -> Z -> ZIface.SM G (Z * list Z * gzst).
      Hypothesis look_keep : forall {G} (hk : ZHooksS.gzhooks G) g s r s',
        gz_how g <> COPY -> ear m0 g -> look hk g s = MRet (r, s') -> ear m0 (snd r).
      Hypothesis dec_keep : forall {G} (hk : ZHooksS.gzhooks G) g tgt n s r s',
        gz_how g <> COPY -> ear m0 g -> dec hk g tgt n s = MRet (r, s') -> ear m0 (snd r).

      Lemma gz_fetch_loop_ear : forall {G} (hk : ZHooksS.gzhooks G) fuel g s r s',
        ear m0 g -> gz_fetch_loop strerror_m err (@look) (@dec) hk fuel g s = MRet (r, s') -> ear m0 (snd r).
      Proof.
        intros G hk fuel. induction fuel as [|f IH]; intros g s r s' E H; cbn [gz_fetch_loop] in H.
        { apply GzReadCP0.sret_mret in H as (-> & _). exact E. }
        destruct (gz_how g =? LOOK) eqn:EL.
        - apply Z.eqb_eq in EL.
          apply GzReadCP0.sbind_mret in H as ([rc g1] & s1 & E1 & H).
          assert (A1 : ear m0 g1).
          { refine (look_keep hk g s (rc, g1) s1 _ E E1). rewrite EL. exact (fun X => GzReadCP0.copy_not_look (eq_sym X)). }
          destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact A1|].
          destruct (gz_how g1 =? LOOK); [apply GzReadCP0.sret_mret in H as (-> & _); exact A1|].
          destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))).
          + exact (IH g1 s1 r s' A1 H).
          + apply GzReadCP0.sret_mret in H as (-> & _); exact A1.
        - destruct (gz_how g =? COPY) eqn:EC.
          + destruct (gz_out g) as [[bo oo]|].
            * apply Z.eqb_eq in EC.
              apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H).
              pose proof (ea0_load hk _ _ s _ s1 E1 (or_introl EC)) as A1. cbn [snd] in A1.
              destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); intros _; apply ea_of_ea0; exact A1.
            * apply GzReadCP0.sret_mret in H as (-> & _). exact E.
          + destruct (gz_how g =? GZIP) eqn:EG.
            * apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H).
              assert (A1 : ear m0 g1).
              { refine (dec_keep hk g GzToOut (2 * gz_size g) s _ s1 _ E E1). apply Z.eqb_neq in EC. exact EC. }
              destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact A1|].
              destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))).
              -- exact (IH g1 s1 r s' A1 H).
              -- apply GzReadCP0.sret_mret in H as (-> & _); exact A1.
            * apply GzReadCP0.sbind_mret in H as (g1 & s1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
              exact (ear_error_h m0 hk g _ _ s g1 s1 E E1).
      Qed.

      Lemma gz_fetch_m_ear : forall {G} (hk : ZHooksS.gzhooks G) fuel g s r s',
        ear m0 g -> gz_fetch_m strerror_m err (@look) (@dec) hk fuel g s = MRet (r, s') -> ear m0 (snd r).
      Proof.
        intros G hk fuel g s r s' E H. unfold gz_fetch_m in H.
        destruct (gz_serious g && (gz_again g =? 0)).
        - apply GzReadCP0.sret_mret in H as (-> & _). exact E.
        - exact (gz_fetch_loop_ear hk fuel g s r s' E H).
      Qed.

      Lemma gz_skip_loop_ear : forall {G} (hk : ZHooksS.gzhooks G) fuel ffuel g s r s',
        ear m0 g -> gz_skip_loop strerror_m err (@look) (@dec) hk fuel ffuel g s = MRet (r, s') -> ear m0 (snd r).
      Proof.
        intros G hk fuel ffuel. induction fuel as [|f IH]; intros g s r s' E H; cbn [gz_skip_loop] in H.
        { apply GzReadCP0.sret_mret in H as (-> & _). exact E. }
        destruct (negb (gz_have g =? 0)).
        - assert (A1 : ear m0 (gz_skip_have_m g)) by exact E.
          destruct (gz_skip (gz_skip_have_m g) =? 0).
          + apply GzReadCP0.sret_mret in H as (-> & _). exact A1.
          + exact (IH _ s r s' A1 H).
        - destruct (negb (gz_eof g =? 0) && (gz_avail_in g =? 0)).
          + apply GzReadCP0.sbind_mret in H as (g1 & s1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
            assert (A1 : ear m0 g1).
            { destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)).
              - exact (ear_error_h m0 hk g _ _ s g1 s1 E E1).
              - apply GzReadCP0.sret_mret in E1 as (-> & _). exact E. }
            exact A1.
          + apply GzReadCP0.sbind_mret in H as ([rc g1] & s1 & E1 & H).
            pose proof (gz_fetch_m_ear hk ffuel g s (rc, g1) s1 E E1) as A1. cbn [snd] in A1.
            destruct ((rc =? -1) && (gz_have g1 =? 0)).
            * apply GzReadCP0.sret_mret in H as (-> & _). exact A1.
            * destruct (gz_skip g1 =? 0).
              -- apply GzReadCP0.sret_mret in H as (-> & _). exact A1.
              -- exact (IH g1 s1 r s' A1 H).
      Qed.

      Lemma gz_skip_m_ear : forall {G} (hk : ZHooksS.gzhooks G) fuel ffuel g s r s',
        ear m0 g -> gz_skip_m strerror_m err (@look) (@dec) hk fuel ffuel g s = MRet (r, s') -> ear m0 (snd r).
      Proof. intros G hk fuel ffuel g s r s' E H. exact (gz_skip_loop_ear hk fuel ffuel g s r s' E H). Qed.

      Lemma gz_read_loop_ear : forall {G} (hk : ZHooksS.gzhooks G) fuel ffuel len acc g s r s',
        ear m0 g -> gz_read_loop strerror_m err (@look) (@dec) hk fuel ffuel len acc g s = MRet (r, s') ->
        ear m0 (snd r).
      Proof.
        intros G hk fuel ffuel. induction fuel as [|f IH]; intros len acc g s r s' E H; cbn [gz_read_loop] in H.
        { apply GzReadCP0.sret_mret in H as (-> & _). exact E. }
         
        assert (P : forall n bytes (e : bool) g1 s1, ear m0 g1 ->
                  (let g2 := gz_set_xfer (gz_have g1) (gz_next g1) (SysState.s64 (gz_pos g1 + n)) (gz_skip g1) g1 in
                   if (len - n =? 0) || e then ZIface.sret (acc ++ bytes, g2)
                   else gz_read_loop strerror_m err (@look) (@dec) hk f ffuel (len - n) (acc ++ bytes) g2) s1
                  = MRet (r, s') -> ear m0 (snd r)).
        { intros n bytes e g1 s1 A1 H1. cbn zeta in H1.
          destruct ((len - n =? 0) || e).
          - apply GzReadCP0.sret_mret in H1 as (-> & _). exact A1.
          - refine (IH _ _ _ s1 r s' _ H1). exact A1. }
        destruct (negb (gz_have g =? 0)).
        { refine (P _ _ _ _ s _ H). exact E. }
        destruct (negb (gz_eof g =? 0) && (gz_avail_in g =? 0)).
        { apply GzReadCP0.sbind_mret in H as (g1 & s1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)).
          - exact (ear_error_h m0 hk g _ _ s g1 s1 E E1).
          - apply GzReadCP0.sret_mret in E1 as (-> & _). exact E. }
        destruct ((gz_how g =? LOOK) || (Z.min len 4294967295 <? 2 * gz_size g)).
        { apply GzReadCP0.sbind_mret in H as ([rc g1] & s1 & E1 & H).
          pose proof (gz_fetch_m_ear hk ffuel g s (rc, g1) s1 E E1) as A1. cbn [snd] in A1.
          destruct ((len =? 0) || ((rc =? -1) && (gz_have g1 =? 0))).
          - apply GzReadCP0.sret_mret in H as (-> & _). exact A1.
          - exact (IH _ _ g1 s1 r s' A1 H). }
        destruct (gz_how g =? COPY) eqn:EC.
        { apply Z.eqb_eq in EC.
          apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H).
          pose proof (ea0_load hk _ _ s _ s1 E1 (or_introl EC)) as A1. cbn [snd] in A1.
          refine (P _ _ _ g1 s1 _ H). intros _. apply ea_of_ea0. exact A1. }
        apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H).
        assert (A1 : ear m0 g1).
        { refine (dec_keep hk g GzToUser _ s _ s1 _ E E1). apply Z.eqb_neq in EC. exact EC. }
        refine (P _ _ _ _ s1 _ H). exact A1.
      Qed.

      Lemma gz_read_m_ear : forall {G} (hk : ZHooksS.gzhooks G) fuel sfuel ffuel len g s r s',
        ear m0 g -> gz_read_m strerror_m err (@look) (@dec) hk fuel sfuel ffuel len g s = MRet (r, s') ->
        ear m0 (snd r).
      Proof.
        intros G hk fuel sfuel ffuel len g s r s' E H. unfold gz_read_m in H.
        destruct (len =? 0); [apply GzReadCP0.sret_mret in H as (-> & _); exact E|].
        apply GzReadCP0.sbind_mret in H as ([rc0 g0] & s0 & E0 & H).
        assert (A0 : ear m0 g0).
        { destruct (gz_skip g =? 0).
          - apply GzReadCP0.sret_mret in E0 as (E0 & _). injection E0 as _ ->. exact E.
          - exact (gz_skip_m_ear hk sfuel ffuel g s (rc0, g0) s0 E E0). }
        destruct (rc0 =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact A0|].
        apply GzReadCP0.sbind_mret in H as ([bytes g1] & s1 & E1 & H).
        pose proof (gz_read_loop_ear hk fuel ffuel len [] g0 s0 (bytes, g1) s1 A0 E1) as A1. cbn [snd] in A1.
        apply GzReadCP0.sret_mret in H as (-> & _). cbn [snd].
        destruct (negb (len - Z.of_nat (length bytes) =? 0) && negb (gz_eof g1 =? 0)); exact A1.
      Qed.

       
      Lemma gzgets_loop_ear : forall {G} (hk : ZHooksS.gzhooks G) fuel ffuel left acc g s r s',
        ear m0 g -> GzGetsM.gzgets_loop strerror_m err (@look) (@dec) hk fuel ffuel left acc g s = MRet (r, s') ->
        ear m0 (snd r).
      Proof.
        intros G hk fuel ffuel. induction fuel as [|f IH]; intros left acc g s r s' E H; cbn [GzGetsM.gzgets_loop] in H.
        { apply GzReadCP0.sret_mret in H as (-> & _). exact E. }
        apply GzReadCP0.sbind_mret in H as ([rc g1] & s1 & E1 & H).
        assert (A1 : ear m0 g1).
        { destruct (gz_have g =? 0).
          - exact (gz_fetch_m_ear hk ffuel g s (rc, g1) s1 E E1).
          - apply GzReadCP0.sret_mret in E1 as (E1 & _). injection E1 as _ ->. exact E. }
        cbn beta iota in H.
        destruct ((gz_have g =? 0) && (rc =? -1) && (gz_have g1 =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); exact A1|].
        destruct (gz_have g1 =? 0); [apply GzReadCP0.sret_mret in H as (-> & _); exact A1|].
        destruct (GzGetsM.eol_index _ 0) as [i|]; cbn zeta in H;
          (destruct (_ || _); [apply GzReadCP0.sret_mret in H as (-> & _); exact A1|]);
          (refine (IH _ _ _ s1 r s' _ H); exact A1).
      Qed.
    End KeepLoops.
  End Mode.
End Keep.

 
Lemma rd_look_ear : forall m0 (strerror_m : Z -> list Z) {G} (hk : ZHooksS.gzhooks G) g s r s',
  gz_how g <> COPY -> ear m0 g -> @GzReadFuel.rd_look strerror_m G hk g s = MRet (r, s') -> ear m0 (snd r).
Proof. intros m0 strerror_m G hk g s r s' N E H. exact (ear_look strerror_m m0 hk g s r s' N E H). Qed.

Lemma rd_decomp_ear : forall m0 (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) g tgt n s r s',
  gz_how g <> COPY -> ear m0 g -> @GzReadFuel.rd_decomp strerror_m f G hk g tgt n s = MRet (r, s') -> ear m0 (snd r).
Proof. intros m0 strerror_m f G hk g tgt n s r s' N E H. exact (ear_decomp strerror_m m0 hk f g tgt n s r s' N E H). Qed.

 
Lemma fetch_loop_ear : forall m0 (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel g s r s',
  ear m0 g ->
  gz_fetch_loop strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m) (@GzReadFuel.rd_decomp strerror_m f)
    hk fuel g s = MRet (r, s') -> ear m0 (snd r).
Proof.
  intros m0 strerror_m f.
  exact (@gz_fetch_loop_ear strerror_m m0 _ _ (@rd_look_ear m0 strerror_m) (@rd_decomp_ear m0 strerror_m f)).
Qed.

Lemma fetch_m_ear : forall m0 (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel g s r s',
  ear m0 g ->
  gz_fetch_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m) (@GzReadFuel.rd_decomp strerror_m f)
    hk fuel g s = MRet (r, s') -> ear m0 (snd r).
Proof.
  intros m0 strerror_m f.
  exact (@gz_fetch_m_ear strerror_m m0 _ _ (@rd_look_ear m0 strerror_m) (@rd_decomp_ear m0 strerror_m f)).
Qed.

Lemma skip_loop_ear : forall m0 (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel ffuel g s r s',
  ear m0 g ->
  gz_skip_loop strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m) (@GzReadFuel.rd_decomp strerror_m f)
    hk fuel ffuel g s = MRet (r, s') -> ear m0 (snd r).
Proof.
  intros m0 strerror_m f.
  exact (@gz_skip_loop_ear strerror_m m0 _ _ (@rd_look_ear m0 strerror_m) (@rd_decomp_ear m0 strerror_m f)).
Qed.

Lemma skip_m_ear : forall m0 (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel ffuel g s r s',
  ear m0 g ->
  gz_skip_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m) (@GzReadFuel.rd_decomp strerror_m f)
    hk fuel ffuel g s = MRet (r, s') -> ear m0 (snd r).
Proof.
  intros m0 strerror_m f.
  exact (@gz_skip_m_ear strerror_m m0 _ _ (@rd_look_ear m0 strerror_m) (@rd_decomp_ear m0 strerror_m f)).
Qed.

Lemma read_loop_ear : forall m0 (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel ffuel len acc g s
  r s', ear m0 g ->
  gz_read_loop strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m) (@GzReadFuel.rd_decomp strerror_m f)
    hk fuel ffuel len acc g s = MRet (r, s') -> ear m0 (snd r).
Proof.
  intros m0 strerror_m f.
  exact (@gz_read_loop_ear strerror_m m0 _ _ (@rd_look_ear m0 strerror_m) (@rd_decomp_ear m0 strerror_m f)).
Qed.

Lemma read_m_ear : forall m0 (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel sfuel ffuel len g s
  r s', ear m0 g ->
  gz_read_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m) (@GzReadFuel.rd_decomp strerror_m f)
    hk fuel sfuel ffuel len g s = MRet (r, s') -> ear m0 (snd r).
Proof.
  intros m0 strerror_m f.
  exact (@gz_read_m_ear strerror_m m0 _ _ (@rd_look_ear m0 strerror_m) (@rd_decomp_ear m0 strerror_m f)).
Qed.

Lemma gets_loop_ear : forall m0 (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel ffuel left acc g
  s r s', ear m0 g ->
  GzGetsM.gzgets_loop strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
    (@GzReadFuel.rd_decomp strerror_m f) hk fuel ffuel left acc g s = MRet (r, s') -> ear m0 (snd r).
Proof.
  intros m0 strerror_m f.
  exact (@gzgets_loop_ear strerror_m m0 _ _ (@rd_look_ear m0 strerror_m) (@rd_decomp_ear m0 strerror_m f)).
Qed.

 
Lemma gz_load_ea : forall (strerror_m : Z -> list Z) {G} (hk : ZHooksS.gzhooks G) g len s r s',
  (gz_how g = COPY \/ gz_eof g = 0) -> gz_load_m strerror_m (@GzErrorS.gz_error_h) hk g len s = MRet (r, s') ->
  gz_ea (snd r).
Proof. intros strerror_m G hk g len s r s' P H. exact (ea_of_ea0 _ (ea0_load strerror_m hk g len s r s' H P)). Qed.

Lemma gz_avail_ea : forall (strerror_m : Z -> list Z) {G} (hk : ZHooksS.gzhooks G) g s r s',
  gz_ea g -> gz_avail_m strerror_m (@GzErrorS.gz_error_h) hk g s = MRet (r, s') -> gz_ea (snd r).
Proof.
  intros strerror_m G hk g s r s' E H. exact (ear_avail strerror_m (gz_mode (snd r)) hk g s r s' (fun _ => E) H eq_refl).
Qed.

Lemma gz_look_ea : forall (strerror_m : Z -> list Z) {G} (hk : ZHooksS.gzhooks G) g s r s',
  gz_how g <> COPY -> gz_ea g -> @GzReadFuel.rd_look strerror_m G hk g s = MRet (r, s') -> gz_ea (snd r).
Proof.
  intros strerror_m G hk g s r s' N E H.
  exact (rd_look_ear (gz_mode (snd r)) strerror_m hk g s r s' N (fun _ => E) H eq_refl).
Qed.

Lemma gz_decomp_ea : forall (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) g tgt n s r s',
  gz_how g <> COPY -> gz_ea g -> @GzReadFuel.rd_decomp strerror_m f G hk g tgt n s = MRet (r, s') -> gz_ea (snd r).
Proof.
  intros strerror_m f G hk g tgt n s r s' N E H.
  exact (rd_decomp_ear (gz_mode (snd r)) strerror_m f hk g tgt n s r s' N (fun _ => E) H eq_refl).
Qed.

Lemma gz_fetch_loop_ea : forall (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel g s r s',
  gz_ea g ->
  gz_fetch_loop strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m) (@GzReadFuel.rd_decomp strerror_m f)
    hk fuel g s = MRet (r, s') -> gz_ea (snd r).
Proof.
  intros strerror_m f G hk fuel g s r s' E H.
  exact (fetch_loop_ear (gz_mode (snd r)) strerror_m f hk fuel g s r s' (fun _ => E) H eq_refl).
Qed.

Lemma gz_fetch_m_ea : forall (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel g s r s',
  gz_ea g ->
  gz_fetch_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m) (@GzReadFuel.rd_decomp strerror_m f)
    hk fuel g s = MRet (r, s') -> gz_ea (snd r).
Proof.
  intros strerror_m f G hk fuel g s r s' E H.
  exact (fetch_m_ear (gz_mode (snd r)) strerror_m f hk fuel g s r s' (fun _ => E) H eq_refl).
Qed.

Lemma gz_skip_loop_ea : forall (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel ffuel g s r s',
  gz_ea g ->
  gz_skip_loop strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m) (@GzReadFuel.rd_decomp strerror_m f)
    hk fuel ffuel g s = MRet (r, s') -> gz_ea (snd r).
Proof.
  intros strerror_m f G hk fuel ffuel g s r s' E H.
  exact (skip_loop_ear (gz_mode (snd r)) strerror_m f hk fuel ffuel g s r s' (fun _ => E) H eq_refl).
Qed.

Lemma gz_skip_m_ea : forall (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel ffuel g s r s',
  gz_ea g ->
  gz_skip_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m) (@GzReadFuel.rd_decomp strerror_m f)
    hk fuel ffuel g s = MRet (r, s') -> gz_ea (snd r).
Proof.
  intros strerror_m f G hk fuel ffuel g s r s' E H.
  exact (skip_m_ear (gz_mode (snd r)) strerror_m f hk fuel ffuel g s r s' (fun _ => E) H eq_refl).
Qed.

Lemma gz_read_loop_ea : forall (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel ffuel len acc g s
  r s', gz_ea g ->
  gz_read_loop strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m) (@GzReadFuel.rd_decomp strerror_m f)
    hk fuel ffuel len acc g s = MRet (r, s') -> gz_ea (snd r).
Proof.
  intros strerror_m f G hk fuel ffuel len acc g s r s' E H.
  exact (read_loop_ear (gz_mode (snd r)) strerror_m f hk fuel ffuel len acc g s r s' (fun _ => E) H eq_refl).
Qed.

Lemma gz_read_m_ea : forall (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel sfuel ffuel len g s
  r s', gz_ea g ->
  gz_read_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m) (@GzReadFuel.rd_decomp strerror_m f)
    hk fuel sfuel ffuel len g s = MRet (r, s') -> gz_ea (snd r).
Proof.
  intros strerror_m f G hk fuel sfuel ffuel len g s r s' E H.
  exact (read_m_ear (gz_mode (snd r)) strerror_m f hk fuel sfuel ffuel len g s r s' (fun _ => E) H eq_refl).
Qed.

Lemma gzgets_loop_ea : forall (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel ffuel left acc g
  s r s', gz_ea g ->
  GzGetsM.gzgets_loop strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
    (@GzReadFuel.rd_decomp strerror_m f) hk fuel ffuel left acc g s = MRet (r, s') -> gz_ea (snd r).
Proof.
  intros strerror_m f G hk fuel ffuel left acc g s r s' E H.
  exact (gets_loop_ear (gz_mode (snd r)) strerror_m f hk fuel ffuel left acc g s r s' (fun _ => E) H eq_refl).
Qed.

 
Definition ea_keepR {A : Type} (g : gzst) (out : A -> gzst)
    (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) : Prop :=
  ear GZ_READ g -> forall garb gh a gh', m (ZHooksS.hooksS garb) gh = MRet (a, gh') -> ear GZ_READ (out a).

Lemma avail_keepR : forall (strerror_m : Z -> list Z) g,
  ea_keepR g snd (fun hk => gz_avail_m strerror_m (@GzErrorS.gz_error_h) hk g).
Proof. intros strerror_m g E garb gh a gh' H. exact (ear_avail strerror_m GZ_READ _ g gh a gh' E H). Qed.

Lemma fetch_loop_keepR : forall (strerror_m : Z -> list Z) (f : nat) fuel g,
  ea_keepR g snd (fun hk => gz_fetch_loop strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
                              (@GzReadFuel.rd_decomp strerror_m f) hk fuel g).
Proof. intros strerror_m f fuel g E garb gh a gh' H. exact (fetch_loop_ear GZ_READ strerror_m f _ fuel g gh a gh' E H). Qed.

Lemma fetch_m_keepR : forall (strerror_m : Z -> list Z) (f : nat) fuel g,
  ea_keepR g snd (fun hk => gz_fetch_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
                              (@GzReadFuel.rd_decomp strerror_m f) hk fuel g).
Proof. intros strerror_m f fuel g E garb gh a gh' H. exact (fetch_m_ear GZ_READ strerror_m f _ fuel g gh a gh' E H). Qed.

Lemma skip_loop_keepR : forall (strerror_m : Z -> list Z) (f : nat) fuel ffuel g,
  ea_keepR g snd (fun hk => gz_skip_loop strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
                              (@GzReadFuel.rd_decomp strerror_m f) hk fuel ffuel g).
Proof.
  intros strerror_m f fuel ffuel g E garb gh a gh' H. exact (skip_loop_ear GZ_READ strerror_m f _ fuel ffuel g gh a gh' E H).
Qed.

Lemma skip_m_keepR : forall (strerror_m : Z -> list Z) (f : nat) fuel ffuel g,
  ea_keepR g snd (fun hk => gz_skip_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
                              (@GzReadFuel.rd_decomp strerror_m f) hk fuel ffuel g).
Proof.
  intros strerror_m f fuel ffuel g E garb gh a gh' H. exact (skip_m_ear GZ_READ strerror_m f _ fuel ffuel g gh a gh' E H).
Qed.

Lemma read_loop_keepR : forall (strerror_m : Z -> list Z) (f : nat) fuel ffuel len acc g,
  ea_keepR g snd (fun hk => gz_read_loop strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
                              (@GzReadFuel.rd_decomp strerror_m f) hk fuel ffuel len acc g).
Proof.
  intros strerror_m f fuel ffuel len acc g E garb gh a gh' H.
  exact (read_loop_ear GZ_READ strerror_m f _ fuel ffuel len acc g gh a gh' E H).
Qed.

Lemma read_m_keepR : forall (strerror_m : Z -> list Z) (f : nat) fuel sfuel ffuel len g,
  ea_keepR g snd (fun hk => gz_read_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
                              (@GzReadFuel.rd_decomp strerror_m f) hk fuel sfuel ffuel len g).
Proof.
  intros strerror_m f fuel sfuel ffuel len g E garb gh a gh' H.
  exact (read_m_ear GZ_READ strerror_m f _ fuel sfuel ffuel len g gh a gh' E H).
Qed.

Lemma gets_loop_keepR : forall (strerror_m : Z -> list Z) (f : nat) fuel ffuel left acc g,
  ea_keepR g snd (fun hk => GzGetsM.gzgets_loop strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
                              (@GzReadFuel.rd_decomp strerror_m f) hk fuel ffuel left acc g).
Proof.
  intros strerror_m f fuel ffuel left acc g E garb gh a gh' H.
  exact (gets_loop_ear GZ_READ strerror_m f _ fuel ffuel left acc g gh a gh' E H).
Qed.

 
Lemma skip_have_ear : forall m0 g, ear m0 g -> ear m0 (gz_skip_have_m g).
Proof. intros m0 g E. exact E. Qed.

 
Lemma again_clear_ear : forall m0 {G} (hk : ZHooksS.gzhooks G) g s g' s',
  ear m0 g -> GzRdOpsM.gz_again_clear (@GzErrorS.gz_error_h) hk g s = MRet (g', s') -> ear m0 g'.
Proof.
  intros m0 G hk g s g' s' E H. unfold GzRdOpsM.gz_again_clear in H.
  destruct (negb (gz_again g =? 0)).
  - exact (ear_error_h m0 hk g _ _ s g' s' E H).
  - apply GzReadCP0.sret_mret in H as (-> & _). exact E.
Qed.

Lemma gzread_m_ear : forall m0 (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel sfuel ffuel len g s
  r s', ear m0 g ->
  gzread_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m) (@GzReadFuel.rd_decomp strerror_m f)
    hk fuel sfuel ffuel len g s = MRet (r, s') -> ear m0 (snd r).
Proof.
  intros m0 strerror_m f G hk fuel sfuel ffuel len g s r s' E H. unfold gzread_m in H.
  destruct (negb (gz_mode g =? GZ_READ)); [apply GzReadCP0.sret_mret in H as (-> & _); exact E|].
  destruct (gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); exact E|].
  apply GzReadCP0.sbind_mret in H as (g0 & s0 & E0 & H).
  assert (A0 : ear m0 g0).
  { destruct (negb (gz_again g =? 0)).
    - exact (ear_error_h m0 hk g _ _ s g0 s0 E E0).
    - apply GzReadCP0.sret_mret in E0 as (-> & _). exact E. }
  destruct (2147483648 <=? len).
  - apply GzReadCP0.sbind_mret in H as (g1 & s1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
    destruct (negb (gz_serious g0)).
    + exact (ear_error_h m0 hk g0 _ _ s0 g1 s1 A0 E1).
    + apply GzReadCP0.sret_mret in E1 as (-> & _). exact A0.
  - apply GzReadCP0.sbind_mret in H as ([bytes g1] & s1 & E1 & H).
    pose proof (read_m_ear m0 strerror_m f hk fuel sfuel ffuel len g0 s0 (bytes, g1) s1 A0 E1) as A1. cbn [snd] in A1.
    destruct ((length bytes =? 0)%nat).
    + destruct (gz_serious g1); [apply GzReadCP0.sret_mret in H as (-> & _); exact A1|].
      destruct (negb (gz_again g1 =? 0)).
      * apply GzReadCP0.sbind_mret in H as (e & s2 & _ & H). apply GzReadCP0.sbind_mret in H as (g2 & s3 & E3 & H).
        apply GzReadCP0.sret_mret in H as (-> & _). exact (ear_error_h m0 hk g1 _ _ s2 g2 s3 A1 E3).
      * apply GzReadCP0.sret_mret in H as (-> & _). exact A1.
    + apply GzReadCP0.sret_mret in H as (-> & _). exact A1.
Qed.

Lemma gzgetc_m_ear : forall m0 (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel sfuel ffuel g s r s',
  ear m0 g ->
  GzRdOpsM.gzgetc_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
    (@GzReadFuel.rd_decomp strerror_m f) hk fuel sfuel ffuel g s = MRet (r, s') -> ear m0 (snd r).
Proof.
  intros m0 strerror_m f G hk fuel sfuel ffuel g s r s' E H. unfold GzRdOpsM.gzgetc_m in H.
  destruct (negb (gz_mode g =? GZ_READ)); [apply GzReadCP0.sret_mret in H as (-> & _); exact E|].
  destruct (gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); exact E|].
  apply GzReadCP0.sbind_mret in H as (g1 & s1 & E1 & H).
  pose proof (again_clear_ear m0 hk g s g1 s1 E E1) as A1.
  destruct (negb (gz_have g1 =? 0)).
  - apply GzReadCP0.sret_mret in H as (-> & _). exact A1.
  - apply GzReadCP0.sbind_mret in H as ([bytes g2] & s2 & E2 & H).
    pose proof (read_m_ear m0 strerror_m f hk fuel sfuel ffuel 1 g1 s1 (bytes, g2) s2 A1 E2) as A2. cbn [snd] in A2.
    destruct bytes as [|b t]; apply GzReadCP0.sret_mret in H as (-> & _); exact A2.
Qed.

Lemma gzgetc_macro_m_ear : forall m0 (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel sfuel ffuel g
  s r s', ear m0 g ->
  GzRdOpsM.gzgetc_macro_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
    (@GzReadFuel.rd_decomp strerror_m f) hk fuel sfuel ffuel g s = MRet (r, s') -> ear m0 (snd r).
Proof.
  intros m0 strerror_m f G hk fuel sfuel ffuel g s r s' E H. unfold GzRdOpsM.gzgetc_macro_m in H.
  destruct (negb (gz_have g =? 0)).
  - apply GzReadCP0.sret_mret in H as (-> & _). exact E.
  - exact (gzgetc_m_ear m0 strerror_m f hk fuel sfuel ffuel g s r s' E H).
Qed.

Lemma gzfread_m_ear : forall m0 (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) fuel sfuel ffuel size
  nitems g s r s', ear m0 g ->
  GzRdOpsM.gzfread_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
    (@GzReadFuel.rd_decomp strerror_m f) hk fuel sfuel ffuel size nitems g s = MRet (r, s') -> ear m0 (snd r).
Proof.
  intros m0 strerror_m f G hk fuel sfuel ffuel size nitems g s r s' E H. unfold GzRdOpsM.gzfread_m in H.
  destruct (negb (gz_mode g =? GZ_READ)); [apply GzReadCP0.sret_mret in H as (-> & _); exact E|].
  destruct (gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); exact E|].
  apply GzReadCP0.sbind_mret in H as (g1 & s1 & E1 & H).
  pose proof (again_clear_ear m0 hk g s g1 s1 E E1) as A1.
  destruct (negb (size =? 0) && (2 ^ 64 <=? size * nitems)).
  - destruct (gz_serious g1); [apply GzReadCP0.sret_mret in H as (-> & _); exact A1|].
    apply GzReadCP0.sbind_mret in H as (g2 & s2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _).
    exact (ear_error_h m0 hk g1 _ _ s1 g2 s2 A1 E2).
  - destruct (size * nitems =? 0); [apply GzReadCP0.sret_mret in H as (-> & _); exact A1|].
    apply GzReadCP0.sbind_mret in H as ([bytes g2] & s2 & E2 & H).
    pose proof (read_m_ear m0 strerror_m f hk fuel sfuel ffuel (size * nitems) g1 s1 (bytes, g2) s2 A1 E2) as A2.
    cbn [snd] in A2.
    apply GzReadCP0.sret_mret in H as (-> & _). exact A2.
Qed.

Lemma gzungetc_m_ear : forall m0 (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) sfuel ffuel c g s r s',
  ear m0 g ->
  GzRdOpsM.gzungetc_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
    (@GzReadFuel.rd_decomp strerror_m f) hk sfuel ffuel c g s = MRet (r, s') -> ear m0 (snd r).
Proof.
  intros m0 strerror_m f G hk sfuel ffuel c g s r s' E H. unfold GzRdOpsM.gzungetc_m in H.
  destruct (negb (gz_mode g =? GZ_READ)); [apply GzReadCP0.sret_mret in H as (-> & _); exact E|].
  apply GzReadCP0.sbind_mret in H as (g1 & s1 & E1 & H).
  assert (A1 : ear m0 g1).
  { destruct ((gz_how g =? LOOK) && (gz_have g =? 0)) eqn:EL.
    - apply andb_prop in EL as (EL & _). apply Z.eqb_eq in EL.
      apply GzReadCP0.sbind_mret in E1 as ([rc g0] & s0 & E0 & E1). apply GzReadCP0.sret_mret in E1 as (-> & _).
      refine (rd_look_ear m0 strerror_m hk g s (rc, g0) s0 _ E E0). rewrite EL.
      exact (fun X => GzReadCP0.copy_not_look (eq_sym X)).
    - apply GzReadCP0.sret_mret in E1 as (-> & _). exact E. }
  destruct (gz_serious g1 && (gz_again g1 =? 0) && (gz_size g1 =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); exact A1|].
  apply GzReadCP0.sbind_mret in H as (g2 & s2 & E2 & H).
  pose proof (again_clear_ear m0 hk g1 s1 g2 s2 A1 E2) as A2.
  apply GzReadCP0.sbind_mret in H as ([rs g3] & s3 & E3 & H).
  assert (A3 : ear m0 g3).
  { destruct (negb (gz_skip g2 =? 0)).
    - exact (skip_m_ear m0 strerror_m f hk sfuel ffuel g2 s2 (rs, g3) s3 A2 E3).
    - apply GzReadCP0.sret_mret in E3 as (E3 & _). injection E3 as _ ->. exact A2. }
  cbn in H.
  destruct (rs =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact A3|].
  destruct (c <? 0); [apply GzReadCP0.sret_mret in H as (-> & _); exact A3|].
  destruct (gz_have g3 =? 0).
  { apply GzReadCP0.sret_mret in H as (-> & _). unfold ear, gz_ea. cbn.
    unfold GzRdOpsM.gz_put_out, GzRdOpsM.gz_map_out. destruct (gz_out g3) as [[b o]|]; exact A3. }
  destruct (gz_have g3 =? 2 * gz_size g3).
  - destruct (gz_serious g3); [apply GzReadCP0.sret_mret in H as (-> & _); exact A3|].
    apply GzReadCP0.sbind_mret in H as (g4 & s4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
    exact (ear_error_h m0 hk g3 _ _ s3 g4 s4 A3 E4).
  - apply GzReadCP0.sret_mret in H as (-> & _). unfold ear, gz_ea. cbn.
    unfold GzRdOpsM.gz_put_out, GzRdOpsM.gz_map_out, GzRdOpsM.gz_slide.
    destruct (gz_next g3 =? 0); cbn; destruct (gz_out g3) as [[b o]|]; cbn; exact A3.
Qed.

Lemma gzgets_m_ear : forall m0 (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) sfuel ffuel len g s r s',
  ear m0 g ->
  GzGetsM.gzgets_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
    (@GzReadFuel.rd_decomp strerror_m f) hk sfuel ffuel len g s = MRet (r, s') -> ear m0 (snd r).
Proof.
  intros m0 strerror_m f G hk sfuel ffuel len g s r s' E H. unfold GzGetsM.gzgets_m in H.
  destruct (len <? 1); [apply GzReadCP0.sret_mret in H as (-> & _); exact E|].
  destruct (negb (gz_mode g =? GZ_READ)); [apply GzReadCP0.sret_mret in H as (-> & _); exact E|].
  destruct (negb (gz_err g =? ZIface.Z_OK) && negb (gz_err g =? ZIface.Z_BUF_ERROR) && (gz_again g =? 0)
            && (gz_have g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); exact E|].
  apply GzReadCP0.sbind_mret in H as (g0 & s0 & E0 & H).
  assert (A0 : ear m0 g0).
  { destruct (negb (gz_again g =? 0)).
    - exact (ear_error_h m0 hk g _ _ s g0 s0 E E0).
    - apply GzReadCP0.sret_mret in E0 as (-> & _). exact E. }
  apply GzReadCP0.sbind_mret in H as ([rs g1] & s1 & E1 & H).
  assert (A1 : ear m0 g1).
  { destruct (negb (gz_skip g0 =? 0)).
    - exact (skip_m_ear m0 strerror_m f hk sfuel ffuel g0 s0 (rs, g1) s1 A0 E1).
    - apply GzReadCP0.sret_mret in E1 as (E1 & _). injection E1 as _ ->. exact A0. }
  cbv beta iota in H.
  destruct (rs =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact A1|].
  cbv zeta in H.
  apply GzReadCP0.sbind_mret in H as ([bytes g2] & s2 & E2 & H).
  assert (A2 : ear m0 g2).
  { destruct (len - 1 =? 0).
    - apply GzReadCP0.sret_mret in E2 as (E2 & _). injection E2 as _ ->. exact A1.
    - exact (gets_loop_ear m0 strerror_m f hk _ ffuel (len - 1) [] g1 s1 (bytes, g2) s2 A1 E2). }
  cbv beta iota in H.
  destruct ((length bytes =? 0)%nat && (1 <? len)); apply GzReadCP0.sret_mret in H as (-> & _); exact A2.
Qed.

 
Lemma gzread_keepR : forall (strerror_m : Z -> list Z) (f : nat) fuel sfuel ffuel len g,
  ea_keepR g snd (fun hk => gzread_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
                              (@GzReadFuel.rd_decomp strerror_m f) hk fuel sfuel ffuel len g).
Proof.
  intros strerror_m f fuel sfuel ffuel len g E garb gh a gh' H.
  exact (gzread_m_ear GZ_READ strerror_m f _ fuel sfuel ffuel len g gh a gh' E H).
Qed.

Lemma gzgetc_keepR : forall (strerror_m : Z -> list Z) (f : nat) fuel sfuel ffuel g,
  ea_keepR g snd (fun hk => GzRdOpsM.gzgetc_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
                              (@GzReadFuel.rd_decomp strerror_m f) hk fuel sfuel ffuel g).
Proof.
  intros strerror_m f fuel sfuel ffuel g E garb gh a gh' H.
  exact (gzgetc_m_ear GZ_READ strerror_m f _ fuel sfuel ffuel g gh a gh' E H).
Qed.

Lemma gzgetc_macro_keepR : forall (strerror_m : Z -> list Z) (f : nat) fuel sfuel ffuel g,
  ea_keepR g snd (fun hk => GzRdOpsM.gzgetc_macro_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
                              (@GzReadFuel.rd_decomp strerror_m f) hk fuel sfuel ffuel g).
Proof.
  intros strerror_m f fuel sfuel ffuel g E garb gh a gh' H.
  exact (gzgetc_macro_m_ear GZ_READ strerror_m f _ fuel sfuel ffuel g gh a gh' E H).
Qed.

Lemma gzfread_keepR : forall (strerror_m : Z -> list Z) (f : nat) fuel sfuel ffuel size nitems g,
  ea_keepR g snd (fun hk => GzRdOpsM.gzfread_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
                              (@GzReadFuel.rd_decomp strerror_m f) hk fuel sfuel ffuel size nitems g).
Proof.
  intros strerror_m f fuel sfuel ffuel size nitems g E garb gh a gh' H.
  exact (gzfread_m_ear GZ_READ strerror_m f _ fuel sfuel ffuel size nitems g gh a gh' E H).
Qed.

Lemma gzungetc_keepR : forall (strerror_m : Z -> list Z) (f : nat) sfuel ffuel c g,
  ea_keepR g snd (fun hk => GzRdOpsM.gzungetc_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
                              (@GzReadFuel.rd_decomp strerror_m f) hk sfuel ffuel c g).
Proof.
  intros strerror_m f sfuel ffuel c g E garb gh a gh' H.
  exact (gzungetc_m_ear GZ_READ strerror_m f _ sfuel ffuel c g gh a gh' E H).
Qed.

Lemma gzgets_keepR : forall (strerror_m : Z -> list Z) (f : nat) sfuel ffuel len g,
  ea_keepR g snd (fun hk => GzGetsM.gzgets_m strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerror_m)
                              (@GzReadFuel.rd_decomp strerror_m f) hk sfuel ffuel len g).
Proof.
  intros strerror_m f sfuel ffuel len g E garb gh a gh' H.
  exact (gzgets_m_ear GZ_READ strerror_m f _ sfuel ffuel len g gh a gh' E H).
Qed.
