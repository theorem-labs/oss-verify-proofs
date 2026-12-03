(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzRdOpsM GzGetsM GzSeekM GzqS GzqM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzReadFuel.
Import ListNotations.
Open Scope Z_scope.

 
Definition gz_cp0 (g : gzst) : Prop := gz_how g = COPY -> gz_avail_in g = 0.

 
Lemma sbind_mret : forall {St A B} (m : ZIface.SM St A) (k : A -> ZIface.SM St B) s v,
  ZIface.sbind m k s = MRet v -> exists a s1, m s = MRet (a, s1) /\ k a s1 = MRet v.
Proof.
  intros St A B m k s v H. unfold ZIface.sbind in H.
  destruct (m s) as [[a s1]| | |] eqn:E; cbn in H; try discriminate.
  exists a, s1. split; [reflexivity | exact H].
Qed.

Lemma sret_mret : forall {St A} (a : A) (s : St) a' s', ZIface.sret a s = MRet (a', s') -> a' = a /\ s' = s.
Proof. intros St A a s a' s' H. unfold ZIface.sret in H. injection H as <- <-. split; reflexivity. Qed.

Lemma copy_not_look : COPY <> LOOK.
Proof. unfold COPY, LOOK. discriminate. Qed.
Lemma copy_not_gzip : COPY <> GZIP.
Proof. unfold COPY, GZIP. discriminate. Qed.

 
Lemma gz_error_m_how : forall g e m a, gz_how (gz_error_m g e m a) = gz_how g.
Proof. intros g e m a. unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; reflexivity. Qed.
Lemma gz_error_m_avail : forall g e m a, gz_avail_in (gz_error_m g e m a) = gz_avail_in g.
Proof. intros g e m a. unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; reflexivity. Qed.

 
Lemma gz_error_h_frame : forall {G} (hk : ZHooksS.gzhooks G) g e m s g' s',
  GzErrorS.gz_error_h hk g e m s = MRet (g', s') -> gz_how g' = gz_how g /\ gz_avail_in g' = gz_avail_in g.
Proof.
  intros G hk g e m s g' s' H. unfold GzErrorS.gz_error_h in H.
  apply sbind_mret in H as (u & s1 & _ & H).
  destruct m as [str|].
  - destruct (e =? Z_MEM_ERROR) eqn:EM.
    + apply sret_mret in H as (-> & _). rewrite gz_error_m_how, gz_error_m_avail. split; reflexivity.
    + apply sbind_mret in H as (r & s2 & _ & H). apply sret_mret in H as (-> & _).
      rewrite gz_error_m_how, gz_error_m_avail. split; reflexivity.
  - apply sret_mret in H as (-> & _). rewrite gz_error_m_how, gz_error_m_avail. split; reflexivity.
Qed.

Section Keep.
  Variable strerror_m : Z -> list Z.
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

   
  Lemma gz_load_frame : forall {G} (hk : ZHooksS.gzhooks G) g len s r s',
    gz_load_m strerror_m err hk g len s = MRet (r, s') ->
    gz_how (snd r) = gz_how g /\ gz_avail_in (snd r) = gz_avail_in g.
  Proof.
    intros G hk g len s r s' H. unfold gz_load_m in H.
    apply sbind_mret in H as (u & s1 & _ & H).
    apply sbind_mret in H as ([ret bytes] & s2 & _ & H).
    destruct (ret <? 0).
    - apply sbind_mret in H as (e & s3 & _ & H).
      destruct (e =? EAGAIN).
      + destruct (negb (length bytes =? 0)%nat).
        * apply sret_mret in H as (-> & _). split; reflexivity.
        * apply sbind_mret in H as (g2 & s4 & E2 & H). apply sret_mret in H as (-> & _).
          apply gz_error_h_frame in E2 as (E2a & E2b). cbn. rewrite E2a, E2b. split; reflexivity.
      + apply sbind_mret in H as (g2 & s4 & E2 & H). apply sret_mret in H as (-> & _).
        apply gz_error_h_frame in E2 as (E2a & E2b). cbn. rewrite E2a, E2b. split; reflexivity.
    - destruct (ret =? 0); apply sret_mret in H as (-> & _); split; reflexivity.
  Qed.

   
  Lemma gz_avail_how : forall {G} (hk : ZHooksS.gzhooks G) g s r s',
    gz_avail_m strerror_m err hk g s = MRet (r, s') -> gz_how (snd r) = gz_how g.
  Proof.
    intros G hk g s r s' H. unfold gz_avail_m in H.
    destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))).
    { apply sret_mret in H as (-> & _). reflexivity. }
    destruct (negb (gz_eof g =? 0)).
    { apply sret_mret in H as (-> & _). reflexivity. }
    destruct (gz_in g) as [[bi ii]|].
    2: { apply sret_mret in H as (-> & _). reflexivity. }
    apply sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H).
    apply gz_load_frame in E1 as (E1a & _). cbn in E1a.
    destruct (rc =? -1); apply sret_mret in H as (-> & _); cbn; exact E1a.
  Qed.

   
  Lemma gz_avail_cp0 : forall {G} (hk : ZHooksS.gzhooks G) g s r s',
    gz_how g <> COPY -> gz_avail_m strerror_m err hk g s = MRet (r, s') -> gz_how (snd r) <> COPY.
  Proof. intros G hk g s r s' N H. rewrite (gz_avail_how hk g s r s' H). exact N. Qed.

   
  Lemma gz_inf_reset_frame : forall {G} (hk : ZHooksS.gzhooks G) g s g' s',
    gz_inf_reset hk g s = MRet (g', s') -> gz_how g' = gz_how g /\ gz_avail_in g' = gz_avail_in g.
  Proof.
    intros G hk g s g' s' H. unfold gz_inf_reset in H.
    destruct (gz_strm g) as [| |z st].
    - apply sret_mret in H as (-> & _). split; reflexivity.
    - apply sret_mret in H as (-> & _). split; reflexivity.
    - apply sbind_mret in H as ([[st' z'] x] & s1 & _ & H). apply sret_mret in H as (-> & _). split; reflexivity.
  Qed.

   
  Lemma gz_look_alloc_frame : forall {G} (hk : ZHooksS.gzhooks G) g s r s',
    gz_look_alloc err hk g s = MRet (r, s') ->
    gz_how (snd r) = gz_how g /\ (gz_avail_in (snd r) = gz_avail_in g \/ gz_avail_in (snd r) = 0).
  Proof.
    intros G hk g s r s' H. unfold gz_look_alloc in H.
    destruct (negb (gz_size g =? 0)).
    { apply sret_mret in H as (-> & _). split; [reflexivity | left; reflexivity]. }
    apply sbind_mret in H as (ri & s1 & _ & H).
    apply sbind_mret in H as (ro & s2 & _ & H).
    destruct ri as [[bi fi]|], ro as [[bo fo]|].
    - apply sbind_mret in H as ([ost zr] & s3 & _ & H).
      destruct ost as [st|].
      + apply sret_mret in H as (-> & _). split; [reflexivity | right; reflexivity].
      + apply sbind_mret in H as (u1 & s4 & _ & H). apply sbind_mret in H as (u2 & s5 & _ & H).
        apply sbind_mret in H as (g2 & s6 & E & H). apply sret_mret in H as (-> & _).
        apply gz_error_h_frame in E as (Ea & Eb). cbn. rewrite Ea, Eb. split; [reflexivity | right; reflexivity].
    - apply sbind_mret in H as (u1 & s4 & _ & H). apply sbind_mret in H as (u2 & s5 & _ & H).
      apply sbind_mret in H as (g2 & s6 & E & H). apply sret_mret in H as (-> & _).
      apply gz_error_h_frame in E as (Ea & Eb). cbn. rewrite Ea, Eb. split; [reflexivity | left; reflexivity].
    - apply sbind_mret in H as (u1 & s4 & _ & H). apply sbind_mret in H as (u2 & s5 & _ & H).
      apply sbind_mret in H as (g2 & s6 & E & H). apply sret_mret in H as (-> & _).
      apply gz_error_h_frame in E as (Ea & Eb). cbn. rewrite Ea, Eb. split; [reflexivity | left; reflexivity].
    - apply sbind_mret in H as (u1 & s4 & _ & H). apply sbind_mret in H as (u2 & s5 & _ & H).
      apply sbind_mret in H as (g2 & s6 & E & H). apply sret_mret in H as (-> & _).
      apply gz_error_h_frame in E as (Ea & Eb). cbn. rewrite Ea, Eb. split; [reflexivity | left; reflexivity].
  Qed.

  Lemma not_copy_cp0 : forall g, gz_how g <> COPY -> gz_cp0 g.
  Proof. intros g N C. contradiction. Qed.

  

  Lemma gz_look_cp0 : forall {G} (hk : ZHooksS.gzhooks G) g s r s',
    gz_how g <> COPY -> gz_look_m strerror_m err hk g s = MRet (r, s') -> gz_cp0 (snd r).
  Proof.
    intros G hk g s r s' N H. unfold gz_look_m in H.
    apply sbind_mret in H as ([ok g1] & s1 & E1 & H).
    apply gz_look_alloc_frame in E1 as (H1 & _). cbn in H1.
    assert (N1 : gz_how g1 <> COPY) by (rewrite H1; exact N). clear H1.
    destruct (negb ok).
    { apply sret_mret in H as (-> & _). exact (not_copy_cp0 _ N1). }
    destruct ((gz_direct g1 =? -1) || (gz_junk g1 =? 0)).
    - destruct ((gz_junk g1 =? 0) && (gz_avail_in g1 =? 0)).
      + apply sbind_mret in H as ([rc g2] & s2 & E2 & H).
        pose proof (gz_avail_cp0 hk g1 s1 (rc, g2) s2 N1 E2) as N2. cbn in N2.
        destruct (rc =? -1).
        { apply sret_mret in H as (-> & _). exact (not_copy_cp0 _ N2). }
        destruct (gz_avail_in g2 =? 0).
        { apply sret_mret in H as (-> & _). exact (not_copy_cp0 _ N2). }
        apply sbind_mret in H as (g3 & s3 & _ & H). apply sret_mret in H as (-> & _).
        apply not_copy_cp0. cbn. intros C. exact (copy_not_gzip (eq_sym C)).
      + apply sbind_mret in H as (g3 & s3 & _ & H). apply sret_mret in H as (-> & _).
        apply not_copy_cp0. cbn. intros C. exact (copy_not_gzip (eq_sym C)).
    - apply sbind_mret in H as ([rc g2] & s2 & E2 & H).
      pose proof (gz_avail_cp0 hk g1 s1 (rc, g2) s2 N1 E2) as N2. cbn in N2.
      destruct (rc =? -1).
      { apply sret_mret in H as (-> & _). exact (not_copy_cp0 _ N2). }
      destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4))).
      { apply sret_mret in H as (-> & _). exact (not_copy_cp0 _ N2). }
      destruct ((3 <? gz_avail_in g2) && gz_magic4 (gz_in_bytes g2)).
      + apply sbind_mret in H as (g3 & s3 & _ & H). apply sret_mret in H as (-> & _).
        apply not_copy_cp0. cbn. intros C. exact (copy_not_gzip (eq_sym C)).
      + apply sret_mret in H as (-> & _). intros _.
        destruct (gz_out g2) as [[bo oo]|]; reflexivity.
  Qed.

   
  Lemma gz_decomp_loop_how : forall {G} (hk : ZHooksS.gzhooks G) fuel had ret acc g s r s',
    gz_decomp_loop strerror_m err hk fuel had ret acc g s = MRet (r, s') ->
    gz_how (snd r) = gz_how g \/ gz_how (snd r) = LOOK.
  Proof.
    intros G hk fuel. induction fuel as [|f IH]; intros had ret acc g s r s' H; cbn [gz_decomp_loop] in H.
    { apply sret_mret in H as (-> & _). left; reflexivity. }
    apply sbind_mret in H as ([rc g1] & s1 & E1 & H).
    assert (H1 : gz_how g1 = gz_how g).
    { destruct (gz_avail_in g =? 0).
      - exact (gz_avail_how hk g s (rc, g1) s1 E1).
      - apply sret_mret in E1 as (E1 & _). injection E1 as _ ->. reflexivity. }
    destruct (rc =? -1).
    { apply sret_mret in H as (-> & _). left; exact H1. }
    destruct (gz_avail_in g1 =? 0).
    { apply sbind_mret in H as (g2 & s2 & E2 & H). apply sret_mret in H as (-> & _).
      left. cbn. destruct (gz_again g1 =? 0).
      - apply gz_error_h_frame in E2 as (E2 & _). rewrite E2. exact H1.
      - apply sret_mret in E2 as (-> & _). exact H1. }
    destruct (gz_strm g1) as [| |z st].
    1, 2: apply sret_mret in H as (-> & _); left; exact H1.
    apply sbind_mret in H as ([[[st' zr] hd'] ] & s2 & _ & H).
     
    repeat match goal with
    | H : context [if ?c then _ else _] |- _ => destruct c
    end;
    try (apply sbind_mret in H as (g3 & s3 & E3 & H); apply sret_mret in H as (-> & _);
         apply gz_error_h_frame in E3 as (E3 & _); left; cbn; rewrite E3; exact H1);
    try (apply sret_mret in H as (-> & _); first [left; exact H1 | right; reflexivity]);
    try (destruct (IH _ _ _ _ _ _ _ H) as [IHa|IHb]; [left; rewrite IHa; exact H1 | right; exact IHb]).
  Qed.

   
  Lemma gz_decomp_cp0 : forall {G} (hk : ZHooksS.gzhooks G) fuel g tgt n s r s',
    gz_how g <> COPY -> gz_decomp_m strerror_m err hk fuel g tgt n s = MRet (r, s') -> gz_how (snd r) <> COPY.
  Proof.
    intros G hk fuel g tgt n s r s' N H. unfold gz_decomp_m in H.
    apply sbind_mret in H as ([[ret bytes] g1] & s1 & E1 & H).
    assert (N1 : gz_how g1 <> COPY).
    { destruct (gz_decomp_loop_how hk fuel n Z_OK [] g s _ s1 E1) as [E|E]; cbn in E; rewrite E;
        [exact N | exact (fun C => copy_not_look (eq_sym C))]. }
    destruct (ret =? ZIface.Z_STREAM_END).
    - apply sret_mret in H as (-> & _). cbn. exact (fun C => copy_not_look (eq_sym C)).
    - apply sret_mret in H as (-> & _). cbn.
      destruct tgt; [destruct (gz_out g1) as [[bo oo]|]|]; exact N1.
  Qed.
End Keep.

 
Section KeepLoops.
  Variable strerror_m : Z -> list Z.
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).
  Variable look : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> ZIface.SM G (Z * gzst).
  Variable dec : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> gz_target -> Z -> ZIface.SM G (Z * list Z * gzst).
  Hypothesis look_keep : forall {G} (hk : ZHooksS.gzhooks G) g s r s',
    gz_how g <> COPY -> look hk g s = MRet (r, s') -> gz_cp0 (snd r).
  Hypothesis dec_keep : forall {G} (hk : ZHooksS.gzhooks G) g tgt n s r s',
    gz_how g <> COPY -> dec hk g tgt n s = MRet (r, s') -> gz_how (snd r) <> COPY.

  Lemma gz_fetch_loop_cp0 : forall {G} (hk : ZHooksS.gzhooks G) fuel g s r s',
    gz_cp0 g -> gz_fetch_loop strerror_m err (@look) (@dec) hk fuel g s = MRet (r, s') -> gz_cp0 (snd r).
  Proof.
    intros G hk fuel. induction fuel as [|f IH]; intros g s r s' C H; cbn [gz_fetch_loop] in H.
    { apply sret_mret in H as (-> & _). exact C. }
    destruct (gz_how g =? LOOK) eqn:EL.
    - apply Z.eqb_eq in EL.
      apply sbind_mret in H as ([rc g1] & s1 & E1 & H).
      assert (C1 : gz_cp0 g1).
      { refine (look_keep hk g s (rc, g1) s1 _ E1). rewrite EL. exact (fun X => copy_not_look (eq_sym X)). }
      destruct (rc =? -1); [apply sret_mret in H as (-> & _); exact C1|].
      destruct (gz_how g1 =? LOOK); [apply sret_mret in H as (-> & _); exact C1|].
      destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))).
      + exact (IH g1 s1 r s' C1 H).
      + apply sret_mret in H as (-> & _); exact C1.
    - destruct (gz_how g =? COPY) eqn:EC.
      + destruct (gz_out g) as [[bo oo]|].
        * apply sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H).
          apply gz_load_frame in E1 as (E1a & E1b). cbn in E1a, E1b.
          assert (C2 : gz_cp0 (gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, write_at oo 0 bytes)) g1))).
          { unfold gz_cp0. cbn. rewrite E1a, E1b. exact C. }
          destruct (rc =? -1); apply sret_mret in H as (-> & _); exact C2.
        * apply sret_mret in H as (-> & _). exact C.
      + destruct (gz_how g =? GZIP) eqn:EG.
        * apply sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H).
          assert (N1 : gz_how g1 <> COPY).
          { refine (dec_keep hk g GzToOut (2 * gz_size g) s _ s1 _ E1). apply Z.eqb_neq in EC. exact EC. }
          apply not_copy_cp0 in N1.
          destruct (rc =? -1); [apply sret_mret in H as (-> & _); exact N1|].
          destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))).
          -- exact (IH g1 s1 r s' N1 H).
          -- apply sret_mret in H as (-> & _); exact N1.
        * apply sbind_mret in H as (g1 & s1 & E1 & H). apply sret_mret in H as (-> & _).
          apply gz_error_h_frame in E1 as (E1a & E1b). unfold gz_cp0. cbn. rewrite E1a, E1b. exact C.
  Qed.

  Lemma gz_fetch_m_cp0 : forall {G} (hk : ZHooksS.gzhooks G) fuel g s r s',
    gz_cp0 g -> gz_fetch_m strerror_m err (@look) (@dec) hk fuel g s = MRet (r, s') -> gz_cp0 (snd r).
  Proof.
    intros G hk fuel g s r s' C H. unfold gz_fetch_m in H.
    destruct (gz_serious g && (gz_again g =? 0)).
    - apply sret_mret in H as (-> & _). exact C.
    - exact (gz_fetch_loop_cp0 hk fuel g s r s' C H).
  Qed.

  Lemma gz_skip_loop_cp0 : forall {G} (hk : ZHooksS.gzhooks G) fuel ffuel g s r s',
    gz_cp0 g -> gz_skip_loop strerror_m err (@look) (@dec) hk fuel ffuel g s = MRet (r, s') -> gz_cp0 (snd r).
  Proof.
    intros G hk fuel ffuel. induction fuel as [|f IH]; intros g s r s' C H; cbn [gz_skip_loop] in H.
    { apply sret_mret in H as (-> & _). exact C. }
    destruct (negb (gz_have g =? 0)).
    - assert (C1 : gz_cp0 (gz_skip_have_m g)) by (unfold gz_cp0; cbn; exact C).
      destruct (gz_skip (gz_skip_have_m g) =? 0).
      + apply sret_mret in H as (-> & _). exact C1.
      + exact (IH _ s r s' C1 H).
    - destruct (negb (gz_eof g =? 0) && (gz_avail_in g =? 0)).
      + apply sbind_mret in H as (g1 & s1 & E1 & H). apply sret_mret in H as (-> & _).
        assert (F : gz_how g1 = gz_how g /\ gz_avail_in g1 = gz_avail_in g).
        { destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)).
          - exact (gz_error_h_frame hk g _ _ s g1 s1 E1).
          - apply sret_mret in E1 as (-> & _). split; reflexivity. }
        destruct F as (Fa & Fb). unfold gz_cp0. cbn. rewrite Fa, Fb. exact C.
      + apply sbind_mret in H as ([rc g1] & s1 & E1 & H).
        pose proof (gz_fetch_m_cp0 hk ffuel g s (rc, g1) s1 C E1) as C1. cbn in C1.
        destruct ((rc =? -1) && (gz_have g1 =? 0)).
        * apply sret_mret in H as (-> & _). exact C1.
        * destruct (gz_skip g1 =? 0).
          -- apply sret_mret in H as (-> & _). exact C1.
          -- exact (IH g1 s1 r s' C1 H).
  Qed.

  Lemma gz_skip_m_cp0 : forall {G} (hk : ZHooksS.gzhooks G) fuel ffuel g s r s',
    gz_cp0 g -> gz_skip_m strerror_m err (@look) (@dec) hk fuel ffuel g s = MRet (r, s') -> gz_cp0 (snd r).
  Proof. intros G hk fuel ffuel g s r s' C H. exact (gz_skip_loop_cp0 hk fuel ffuel g s r s' C H). Qed.

  Lemma gz_read_loop_cp0 : forall {G} (hk : ZHooksS.gzhooks G) fuel ffuel len acc g s r s',
    gz_cp0 g -> gz_read_loop strerror_m err (@look) (@dec) hk fuel ffuel len acc g s = MRet (r, s') ->
    gz_cp0 (snd r).
  Proof.
    intros G hk fuel ffuel. induction fuel as [|f IH]; intros len acc g s r s' C H; cbn [gz_read_loop] in H.
    { apply sret_mret in H as (-> & _). exact C. }
     
    assert (P : forall n bytes (e : bool) g1 s1, gz_cp0 g1 ->
              (let g2 := gz_set_xfer (gz_have g1) (gz_next g1) (SysState.s64 (gz_pos g1 + n)) (gz_skip g1) g1 in
               if (len - n =? 0) || e then ZIface.sret (acc ++ bytes, g2)
               else gz_read_loop strerror_m err (@look) (@dec) hk f ffuel (len - n) (acc ++ bytes) g2) s1
              = MRet (r, s') -> gz_cp0 (snd r)).
    { intros n bytes e g1 s1 C1 H1. cbn zeta in H1.
      assert (C2 : gz_cp0 (gz_set_xfer (gz_have g1) (gz_next g1) (SysState.s64 (gz_pos g1 + n)) (gz_skip g1) g1))
        by (unfold gz_cp0; cbn; exact C1).
      destruct ((len - n =? 0) || e).
      - apply sret_mret in H1 as (-> & _). exact C2.
      - exact (IH _ _ _ s1 r s' C2 H1). }
    destruct (negb (gz_have g =? 0)).
    { refine (P _ _ _ _ s _ H). unfold gz_cp0. cbn. exact C. }
    destruct (negb (gz_eof g =? 0) && (gz_avail_in g =? 0)).
    { apply sbind_mret in H as (g1 & s1 & E1 & H). apply sret_mret in H as (-> & _).
      assert (F : gz_how g1 = gz_how g /\ gz_avail_in g1 = gz_avail_in g).
      { destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)).
        - exact (gz_error_h_frame hk g _ _ s g1 s1 E1).
        - apply sret_mret in E1 as (-> & _). split; reflexivity. }
      destruct F as (Fa & Fb). unfold gz_cp0. cbn. rewrite Fa, Fb. exact C. }
    destruct ((gz_how g =? LOOK) || (Z.min len 4294967295 <? 2 * gz_size g)).
    { apply sbind_mret in H as ([rc g1] & s1 & E1 & H).
      pose proof (gz_fetch_m_cp0 hk ffuel g s (rc, g1) s1 C E1) as C1. cbn in C1.
      destruct ((len =? 0) || ((rc =? -1) && (gz_have g1 =? 0))).
      - apply sret_mret in H as (-> & _). exact C1.
      - exact (IH _ _ g1 s1 r s' C1 H). }
    destruct (gz_how g =? COPY) eqn:EC.
    { apply sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H).
      apply gz_load_frame in E1 as (E1a & E1b). cbn in E1a, E1b.
      refine (P _ _ _ g1 s1 _ H). unfold gz_cp0. rewrite E1a, E1b. exact C. }
    apply sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H).
    assert (N1 : gz_how g1 <> COPY).
    { refine (dec_keep hk g GzToUser _ s _ s1 _ E1). apply Z.eqb_neq in EC. exact EC. }
    refine (P _ _ _ _ s1 _ H). apply not_copy_cp0. cbn. exact N1.
  Qed.

  Lemma gz_read_m_cp0 : forall {G} (hk : ZHooksS.gzhooks G) fuel sfuel ffuel len g s r s',
    gz_cp0 g -> gz_read_m strerror_m err (@look) (@dec) hk fuel sfuel ffuel len g s = MRet (r, s') ->
    gz_cp0 (snd r).
  Proof.
    intros G hk fuel sfuel ffuel len g s r s' C H. unfold gz_read_m in H.
    destruct (len =? 0); [apply sret_mret in H as (-> & _); exact C|].
    apply sbind_mret in H as ([rc0 g0] & s0 & E0 & H).
    assert (C0 : gz_cp0 g0).
    { destruct (gz_skip g =? 0).
      - apply sret_mret in E0 as (E0 & _). injection E0 as _ ->. exact C.
      - exact (gz_skip_m_cp0 hk sfuel ffuel g s (rc0, g0) s0 C E0). }
    destruct (rc0 =? -1); [apply sret_mret in H as (-> & _); exact C0|].
    apply sbind_mret in H as ([bytes g1] & s1 & E1 & H).
    pose proof (gz_read_loop_cp0 hk fuel ffuel len [] g0 s0 (bytes, g1) s1 C0 E1) as C1. cbn in C1.
    apply sret_mret in H as (-> & _). cbn.
    destruct (negb (len - Z.of_nat (length bytes) =? 0) && negb (gz_eof g1 =? 0)); [unfold gz_cp0; cbn|]; exact C1.
  Qed.

  Lemma gzread_m_cp0 : forall {G} (hk : ZHooksS.gzhooks G) fuel sfuel ffuel len g s r s',
    gz_cp0 g -> gzread_m strerror_m err (@look) (@dec) hk fuel sfuel ffuel len g s = MRet (r, s') ->
    gz_cp0 (snd r).
  Proof.
    intros G hk fuel sfuel ffuel len g s r s' C H. unfold gzread_m in H.
    destruct (negb (gz_mode g =? GZ_READ)); [apply sret_mret in H as (-> & _); exact C|].
    destruct (gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)); [apply sret_mret in H as (-> & _); exact C|].
    apply sbind_mret in H as (g0 & s0 & E0 & H).
    assert (C0 : gz_cp0 g0).
    { destruct (negb (gz_again g =? 0)).
      - apply gz_error_h_frame in E0 as (Ea & Eb). unfold gz_cp0. rewrite Ea, Eb. exact C.
      - apply sret_mret in E0 as (-> & _). exact C. }
    destruct (2147483648 <=? len).
    - apply sbind_mret in H as (g1 & s1 & E1 & H). apply sret_mret in H as (-> & _).
      destruct (negb (gz_serious g0)).
      + apply gz_error_h_frame in E1 as (Ea & Eb). unfold gz_cp0. cbn. rewrite Ea, Eb. exact C0.
      + apply sret_mret in E1 as (-> & _). exact C0.
    - apply sbind_mret in H as ([bytes g1] & s1 & E1 & H).
      pose proof (gz_read_m_cp0 hk fuel sfuel ffuel len g0 s0 (bytes, g1) s1 C0 E1) as C1. cbn in C1.
      destruct ((length bytes =? 0)%nat).
      + destruct (gz_serious g1); [apply sret_mret in H as (-> & _); exact C1|].
        destruct (negb (gz_again g1 =? 0)).
        * apply sbind_mret in H as (e & s2 & _ & H). apply sbind_mret in H as (g2 & s3 & E3 & H).
          apply sret_mret in H as (-> & _). apply gz_error_h_frame in E3 as (Ea & Eb).
          unfold gz_cp0. cbn. rewrite Ea, Eb. exact C1.
        * apply sret_mret in H as (-> & _). exact C1.
      + apply sret_mret in H as (-> & _). exact C1.
  Qed.

   
  Lemma gz_again_clear_frame : forall {G} (hk : ZHooksS.gzhooks G) g s g' s',
    GzRdOpsM.gz_again_clear err hk g s = MRet (g', s') -> gz_how g' = gz_how g /\ gz_avail_in g' = gz_avail_in g.
  Proof.
    intros G hk g s g' s' H. unfold GzRdOpsM.gz_again_clear in H.
    destruct (negb (gz_again g =? 0)).
    - exact (gz_error_h_frame hk g _ _ s g' s' H).
    - apply sret_mret in H as (-> & _). split; reflexivity.
  Qed.

  Lemma gz_again_clear_cp0 : forall {G} (hk : ZHooksS.gzhooks G) g s g' s',
    gz_cp0 g -> GzRdOpsM.gz_again_clear err hk g s = MRet (g', s') -> gz_cp0 g'.
  Proof.
    intros G hk g s g' s' C H. apply gz_again_clear_frame in H as (Ha & Hb).
    unfold gz_cp0. rewrite Ha, Hb. exact C.
  Qed.

  Lemma gzgetc_m_cp0 : forall {G} (hk : ZHooksS.gzhooks G) fuel sfuel ffuel g s r s',
    gz_cp0 g -> GzRdOpsM.gzgetc_m strerror_m err (@look) (@dec) hk fuel sfuel ffuel g s = MRet (r, s') ->
    gz_cp0 (snd r).
  Proof.
    intros G hk fuel sfuel ffuel g s r s' C H. unfold GzRdOpsM.gzgetc_m in H.
    destruct (negb (gz_mode g =? GZ_READ)); [apply sret_mret in H as (-> & _); exact C|].
    destruct (gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)); [apply sret_mret in H as (-> & _); exact C|].
    apply sbind_mret in H as (g1 & s1 & E1 & H).
    pose proof (gz_again_clear_cp0 hk g s g1 s1 C E1) as C1.
    destruct (negb (gz_have g1 =? 0)).
    - apply sret_mret in H as (-> & _). unfold gz_cp0. cbn. exact C1.
    - apply sbind_mret in H as ([bytes g2] & s2 & E2 & H).
      pose proof (gz_read_m_cp0 hk fuel sfuel ffuel 1 g1 s1 (bytes, g2) s2 C1 E2) as C2. cbn in C2.
      destruct bytes as [|b t]; apply sret_mret in H as (-> & _); exact C2.
  Qed.

  Lemma gzgetc_macro_m_cp0 : forall {G} (hk : ZHooksS.gzhooks G) fuel sfuel ffuel g s r s',
    gz_cp0 g -> GzRdOpsM.gzgetc_macro_m strerror_m err (@look) (@dec) hk fuel sfuel ffuel g s = MRet (r, s') ->
    gz_cp0 (snd r).
  Proof.
    intros G hk fuel sfuel ffuel g s r s' C H. unfold GzRdOpsM.gzgetc_macro_m in H.
    destruct (negb (gz_have g =? 0)).
    - apply sret_mret in H as (-> & _). unfold gz_cp0. cbn. exact C.
    - exact (gzgetc_m_cp0 hk fuel sfuel ffuel g s r s' C H).
  Qed.

  Lemma gzfread_m_cp0 : forall {G} (hk : ZHooksS.gzhooks G) fuel sfuel ffuel size nitems g s r s',
    gz_cp0 g -> GzRdOpsM.gzfread_m strerror_m err (@look) (@dec) hk fuel sfuel ffuel size nitems g s = MRet (r, s') ->
    gz_cp0 (snd r).
  Proof.
    intros G hk fuel sfuel ffuel size nitems g s r s' C H. unfold GzRdOpsM.gzfread_m in H.
    destruct (negb (gz_mode g =? GZ_READ)); [apply sret_mret in H as (-> & _); exact C|].
    destruct (gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)); [apply sret_mret in H as (-> & _); exact C|].
    apply sbind_mret in H as (g1 & s1 & E1 & H).
    pose proof (gz_again_clear_cp0 hk g s g1 s1 C E1) as C1.
    destruct (negb (size =? 0) && (2 ^ 64 <=? size * nitems)).
    - destruct (gz_serious g1); [apply sret_mret in H as (-> & _); exact C1|].
      apply sbind_mret in H as (g2 & s2 & E2 & H). apply sret_mret in H as (-> & _).
      apply gz_error_h_frame in E2 as (Ea & Eb). unfold gz_cp0. cbn. rewrite Ea, Eb. exact C1.
    - destruct (size * nitems =? 0); [apply sret_mret in H as (-> & _); exact C1|].
      apply sbind_mret in H as ([bytes g2] & s2 & E2 & H).
      pose proof (gz_read_m_cp0 hk fuel sfuel ffuel (size * nitems) g1 s1 (bytes, g2) s2 C1 E2) as C2. cbn in C2.
      apply sret_mret in H as (-> & _). exact C2.
  Qed.

  Lemma gzungetc_m_cp0 : forall {G} (hk : ZHooksS.gzhooks G) sfuel ffuel c g s r s',
    gz_cp0 g -> GzRdOpsM.gzungetc_m strerror_m err (@look) (@dec) hk sfuel ffuel c g s = MRet (r, s') ->
    gz_cp0 (snd r).
  Proof.
    intros G hk sfuel ffuel c g s r s' C H. unfold GzRdOpsM.gzungetc_m in H.
    destruct (negb (gz_mode g =? GZ_READ)); [apply sret_mret in H as (-> & _); exact C|].
    apply sbind_mret in H as (g1 & s1 & E1 & H).
    assert (C1 : gz_cp0 g1).
    { destruct ((gz_how g =? LOOK) && (gz_have g =? 0)) eqn:EL.
      - apply andb_prop in EL as (EL & _). apply Z.eqb_eq in EL.
        apply sbind_mret in E1 as ([rc g0] & s0 & E0 & E1). apply sret_mret in E1 as (-> & _).
        refine (look_keep hk g s (rc, g0) s0 _ E0). rewrite EL. exact (fun X => copy_not_look (eq_sym X)).
      - apply sret_mret in E1 as (-> & _). exact C. }
    destruct (gz_serious g1 && (gz_again g1 =? 0) && (gz_size g1 =? 0)); [apply sret_mret in H as (-> & _); exact C1|].
    apply sbind_mret in H as (g2 & s2 & E2 & H).
    pose proof (gz_again_clear_cp0 hk g1 s1 g2 s2 C1 E2) as C2.
    apply sbind_mret in H as ([rs g3] & s3 & E3 & H).
    assert (C3 : gz_cp0 g3).
    { destruct (negb (gz_skip g2 =? 0)).
      - exact (gz_skip_m_cp0 hk sfuel ffuel g2 s2 (rs, g3) s3 C2 E3).
      - apply sret_mret in E3 as (E3 & _). injection E3 as _ ->. exact C2. }
    cbn in H.
    destruct (rs =? -1); [apply sret_mret in H as (-> & _); exact C3|].
    destruct (c <? 0); [apply sret_mret in H as (-> & _); exact C3|].
    destruct (gz_have g3 =? 0).
    { apply sret_mret in H as (-> & _). unfold gz_cp0. cbn.
      unfold GzRdOpsM.gz_put_out, GzRdOpsM.gz_map_out. destruct (gz_out g3) as [[b o]|]; exact C3. }
    destruct (gz_have g3 =? 2 * gz_size g3).
    - destruct (gz_serious g3); [apply sret_mret in H as (-> & _); exact C3|].
      apply sbind_mret in H as (g4 & s4 & E4 & H). apply sret_mret in H as (-> & _).
      apply gz_error_h_frame in E4 as (Ea & Eb). unfold gz_cp0. cbn. rewrite Ea, Eb. exact C3.
    - apply sret_mret in H as (-> & _). unfold gz_cp0. cbn.
      unfold GzRdOpsM.gz_put_out, GzRdOpsM.gz_map_out, GzRdOpsM.gz_slide.
      destruct (gz_next g3 =? 0); cbn; destruct (gz_out g3) as [[b o]|]; cbn; exact C3.
  Qed.

   
  Lemma gzgets_loop_cp0 : forall {G} (hk : ZHooksS.gzhooks G) fuel ffuel left acc g s r s',
    gz_cp0 g -> GzGetsM.gzgets_loop strerror_m err (@look) (@dec) hk fuel ffuel left acc g s = MRet (r, s') ->
    gz_cp0 (snd r).
  Proof.
    intros G hk fuel ffuel. induction fuel as [|f IH]; intros left acc g s r s' C H; cbn [GzGetsM.gzgets_loop] in H.
    { apply sret_mret in H as (-> & _). exact C. }
    apply sbind_mret in H as ([rc g1] & s1 & E1 & H).
    assert (C1 : gz_cp0 g1).
    { destruct (gz_have g =? 0).
      - exact (gz_fetch_m_cp0 hk ffuel g s (rc, g1) s1 C E1).
      - apply sret_mret in E1 as (E1 & _). injection E1 as _ ->. exact C. }
    cbn beta iota in H.
    destruct ((gz_have g =? 0) && (rc =? -1) && (gz_have g1 =? 0)); [apply sret_mret in H as (-> & _); exact C1|].
    destruct (gz_have g1 =? 0); [apply sret_mret in H as (-> & _); unfold gz_cp0; cbn; exact C1|].
    destruct (GzGetsM.eol_index _ 0) as [i|]; cbn zeta in H;
      (destruct (_ || _); [apply sret_mret in H as (-> & _); unfold gz_cp0; cbn; exact C1|]);
      (refine (IH _ _ _ s1 r s' _ H); unfold gz_cp0; cbn; exact C1).
  Qed.

  Lemma gzgets_m_cp0 : forall {G} (hk : ZHooksS.gzhooks G) sfuel ffuel len g s r s',
    gz_cp0 g -> GzGetsM.gzgets_m strerror_m err (@look) (@dec) hk sfuel ffuel len g s = MRet (r, s') ->
    gz_cp0 (snd r).
  Proof.
    intros G hk sfuel ffuel len g s r s' C H. unfold GzGetsM.gzgets_m in H.
    destruct (len <? 1); [apply sret_mret in H as (-> & _); exact C|].
    destruct (negb (gz_mode g =? GZ_READ)); [apply sret_mret in H as (-> & _); exact C|].
    destruct (negb (gz_err g =? ZIface.Z_OK) && negb (gz_err g =? ZIface.Z_BUF_ERROR) && (gz_again g =? 0)
              && (gz_have g =? 0)); [apply sret_mret in H as (-> & _); exact C|].
    apply sbind_mret in H as (g0 & s0 & E0 & H).
    assert (C0 : gz_cp0 g0).
    { destruct (negb (gz_again g =? 0)).
      - apply gz_error_h_frame in E0 as (Ea & Eb). unfold gz_cp0. rewrite Ea, Eb. exact C.
      - apply sret_mret in E0 as (-> & _). exact C. }
    apply sbind_mret in H as ([rs g1] & s1 & E1 & H).
    assert (C1 : gz_cp0 g1).
    { destruct (negb (gz_skip g0 =? 0)).
      - exact (gz_skip_m_cp0 hk sfuel ffuel g0 s0 (rs, g1) s1 C0 E1).
      - apply sret_mret in E1 as (E1 & _). injection E1 as _ ->. exact C0. }
    cbn beta iota in H.
    destruct (rs =? -1); [apply sret_mret in H as (-> & _); exact C1|].
    apply sbind_mret in H as ([bytes g2] & s2 & E2 & H).
    assert (C2 : gz_cp0 g2).
    { destruct (len - 1 =? 0).
      - apply sret_mret in E2 as (E2 & _). injection E2 as _ ->. exact C1.
      - exact (gzgets_loop_cp0 hk _ ffuel (len - 1) [] g1 s1 (bytes, g2) s2 C1 E2). }
    cbn beta iota in H.
    destruct ((length bytes =? 0)%nat && (1 <? len)); apply sret_mret in H as (-> & _); exact C2.
  Qed.
End KeepLoops.

 
Lemma rd_look_keep : forall (strerror_m : Z -> list Z) {G} (hk : ZHooksS.gzhooks G) g s r s',
  gz_how g <> COPY -> @GzReadFuel.rd_look strerror_m G hk g s = MRet (r, s') -> gz_cp0 (snd r).
Proof. intros strerror_m G hk g s r s' N H. exact (gz_look_cp0 strerror_m hk g s r s' N H). Qed.

Lemma rd_decomp_keep : forall (strerror_m : Z -> list Z) (f : nat) {G} (hk : ZHooksS.gzhooks G) g tgt n s r s',
  gz_how g <> COPY -> @GzReadFuel.rd_decomp strerror_m f G hk g tgt n s = MRet (r, s') -> gz_how (snd r) <> COPY.
Proof. intros strerror_m f G hk g tgt n s r s' N H. exact (gz_decomp_cp0 strerror_m hk f g tgt n s r s' N H). Qed.

 
Lemma gz_opened_cp0 : forall self pblk path gm fd start, gz_cp0 (gz_opened self pblk path gm fd start).
Proof. intros self pblk path gm fd start _. reflexivity. Qed.

Lemma gz_reset_m_cp0 : forall g, gz_cp0 (gz_reset_m g).
Proof. intros g _. reflexivity. Qed.

Lemma gzrewind_m_cp0 : forall {G} (hk : ZHooksS.gzhooks G) g s r s',
  gz_cp0 g -> GzSeekM.gzrewind_m hk g s = MRet (r, s') -> gz_cp0 (snd r).
Proof.
  intros G hk g s r s' C H. unfold GzSeekM.gzrewind_m in H.
  destruct (GzSeekM.gzrewind_ok g); [|apply sret_mret in H as (-> & _); exact C].
  apply sbind_mret in H as (rr & s1 & _ & H).
  destruct (rr =? -1); [apply sret_mret in H as (-> & _); exact C|].
  apply sbind_mret in H as (u & s2 & _ & H). apply sret_mret in H as (-> & _). apply gz_reset_m_cp0.
Qed.

Lemma gz_seek_tail_cp0 : forall g pos, gz_cp0 g -> gz_cp0 (snd (GzSeekM.gz_seek_tail g pos)).
Proof.
  intros g pos C. unfold GzSeekM.gz_seek_tail, GzSeekM.gz_seek_skip.
  destruct (gz_mode g =? GZ_READ); unfold gz_cp0; cbn; exact C.
Qed.

Lemma gzseek64_m_cp0 : forall {G} (hk : ZHooksS.gzhooks G) g offset whence s r s',
  gz_cp0 g -> GzSeekM.gzseek64_m hk g offset whence s = MRet (r, s') -> gz_cp0 (snd r).
Proof.
  intros G hk g offset whence s r s' C H. unfold GzSeekM.gzseek64_m in H.
  destruct (GzSeekM.gzseek64_plan g offset whence) as [|disp pos|pos|pos].
  - apply sret_mret in H as (-> & _). exact C.
  - apply sbind_mret in H as (rr & s1 & _ & H).
    destruct (rr =? -1); [apply sret_mret in H as (-> & _); exact C|].
    apply sbind_mret in H as (u & s2 & _ & H). apply sret_mret in H as (-> & _). intros _. reflexivity.
  - apply sbind_mret in H as ([rr g1] & s1 & E1 & H).
    pose proof (gzrewind_m_cp0 hk g s (rr, g1) s1 C E1) as C1. cbn in C1. cbn beta iota in H.
    destruct (rr =? -1); apply sret_mret in H as (-> & _); [exact C1 | exact (gz_seek_tail_cp0 g1 pos C1)].
  - apply sret_mret in H as (-> & _). exact (gz_seek_tail_cp0 g pos C).
Qed.

Lemma gzclearerr_hm_cp0 : forall {G} (hk : ZHooksS.gzhooks G) g s g' s',
  gz_cp0 g -> GzqM.gzclearerr_hm hk g s = MRet (g', s') -> gz_cp0 g'.
Proof.
  intros G hk g s g' s' C H. unfold GzqM.gzclearerr_hm in H.
  destruct (GzqS.gz_valid g).
  - apply gz_error_h_frame in H as (Ha & Hb). unfold gz_cp0. rewrite Ha, Hb.
    unfold GzqS.gz_clearerr_eof. destruct (gz_mode g =? GZ_READ); cbn; exact C.
  - apply sret_mret in H as (-> & _). exact C.
Qed.

Lemma gzdirect_hm_cp0 : forall {G} (hk : ZHooksS.gzhooks G) g s r s',
  gz_cp0 g -> GzqM.gzdirect_hm hk g s = MRet (r, s') -> gz_cp0 (snd r).
Proof.
  intros G hk g s r s' C H. unfold GzqM.gzdirect_hm in H.
  apply sbind_mret in H as (g1 & s1 & E1 & H). apply sret_mret in H as (-> & _). cbn.
  destruct (GzqS.gzdirect_looks g) eqn:EL.
  - apply sbind_mret in E1 as ([rc g0] & s0 & E0 & E1). apply sret_mret in E1 as (-> & _).
    assert (N : gz_how g <> COPY).
    { unfold GzqS.gzdirect_looks in EL. apply andb_prop in EL as (EL & _). apply andb_prop in EL as (_ & EL).
      apply Z.eqb_eq in EL. rewrite EL. exact (fun X => copy_not_look (eq_sym X)). }
    pose proof (rd_look_keep StrError.strerror_m hk g s (rc, g0) s0 N E0) as C0. cbn in C0.
    unfold gz_cp0. cbn. exact C0.
  - apply sret_mret in E1 as (-> & _). exact C.
Qed.
