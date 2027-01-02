(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateSync InflateHead GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzReadFuel GzReadCP0
  GzReadSysPf GzReadFuelSPf.
Import ListNotations.
Open Scope Z_scope.

 
Definition rr (s s' : SysState.sysS) (fd : Z) : Prop :=
  SysState.s_size s' = SysState.s_size s /\ (SysState.desc_of s fd = None -> SysState.desc_of s' fd = None).

Lemma rr_refl : forall s fd, rr s s fd.
Proof. intros s fd. split; [reflexivity | intros X; exact X]. Qed.

Lemma rr_eq : forall s s' fd, s' = s -> rr s s' fd.
Proof. intros s s' fd ->. apply rr_refl. Qed.

Lemma rr_trans : forall s1 s2 s3 fd, rr s1 s2 fd -> rr s2 s3 fd -> rr s1 s3 fd.
Proof. intros s1 s2 s3 fd (A1 & B1) (A2 & B2). split; [congruence | intros X; exact (B2 (B1 X))]. Qed.

 
Lemma sys_read_rr : forall s e fd n r e' bs s', SysState.sys_read s e fd n false = (r, e', bs, s') -> rr s s' fd.
Proof.
  intros s e fd n r e' bs s' H. unfold SysState.sys_read in H.
  destruct (SysState.tick s SysState.K_READ) as [en s1] eqn:T.
  pose proof (GzReadFuelSPf.tick_fds _ _ _ _ T) as (F1 & Z1).
  assert (D1 : SysState.desc_of s1 fd = SysState.desc_of s fd) by exact (GzReadFuelSPf.desc_of_fds s1 s fd F1).
  destruct (SysState.desc_of s1 fd) as [d|] eqn:D.
  2:{ injection H as _ _ _ <-. split; [exact Z1 | intros _; exact D]. }
  split; [| intros X; rewrite <- D1 in X; discriminate].
  cbv zeta in H.
  repeat match type of H with context [if ?c then _ else _] => destruct c end;
    injection H as _ _ _ <-; cbn; first [exact Z1 | congruence].
Qed.

Section Keep.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

  Lemma read_rr : forall fd n gh r gh', ZHooksS.gh_read hk fd n gh = MRet (r, gh') ->
    rr (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh') fd.
  Proof.
    intros fd n gh r gh' H. cbn [ZHooksS.gh_read ZHooksS.hooksS] in H. unfold ZHooksS.sys_read_step in H.
    destruct (SysState.sys_read (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false) as [[[rr0 e'] bs] s'] eqn:E.
    injection H as <- <-. cbn [ZHooksS.gs_sys ZHooksS.gs_with]. exact (sys_read_rr _ _ _ _ _ _ _ _ E).
  Qed.

  Lemma err_rr : forall g e m gh g' gh' fd, GzErrorS.gz_error_h hk g e m gh = MRet (g', gh') ->
    rr (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh') fd.
  Proof. intros g e m gh g' gh' fd H. apply rr_eq. exact (GzReadFuelSPf.gz_error_h_sys garb g e m gh g' gh' H). Qed.

  Lemma load_loop_rr : forall fuel fd len acc gh r gh', gz_load_loop hk fuel fd len acc gh = MRet (r, gh') ->
    rr (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh') fd.
  Proof.
    induction fuel as [|f IH]; intros fd len acc gh r gh' H; cbn [gz_load_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & ->). apply rr_refl. }
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh1 & E1 & H). cbv beta iota zeta in H.
    pose proof (read_rr _ _ _ _ _ E1) as R1.
    destruct (ret <=? 0); [apply GzReadCP0.sret_mret in H as (-> & ->); exact R1|].
    destruct (Z.of_nat (length acc) + ret <? len);
      [exact (rr_trans _ _ _ _ R1 (IH _ _ _ _ _ _ H)) | apply GzReadCP0.sret_mret in H as (-> & ->); exact R1].
  Qed.

  Lemma load_rr : forall g len gh r gh', gz_load_m StrError.strerror_m err hk g len gh = MRet (r, gh') ->
    rr (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh') (gz_fd g).
  Proof.
    intros g len gh r gh' H. unfold gz_load_m in H.
    apply GzReadCP0.sbind_mret in H as (u & gh1 & E1 & H).
    assert (S1 : ZHooksS.gs_sys gh1 = ZHooksS.gs_sys gh)
      by (cbn [ZHooksS.gh_set_errno ZHooksS.hooksS] in E1; injection E1 as _ <-; reflexivity).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh2 & E2 & H).
    pose proof (rr_trans _ _ _ _ (rr_eq _ _ _ S1) (load_loop_rr _ _ _ _ _ _ _ E2)) as R2.
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & gh3 & E3 & H).
      assert (S3 : ZHooksS.gs_sys gh3 = ZHooksS.gs_sys gh2)
        by (cbn [ZHooksS.gh_errno ZHooksS.hooksS] in E3; injection E3 as _ <-; reflexivity).
      pose proof (rr_trans _ _ _ _ R2 (rr_eq _ _ _ S3)) as R3.
      destruct (e =? EAGAIN); [destruct (negb (length bytes =? 0)%nat)|].
      + apply GzReadCP0.sret_mret in H as (-> & ->). exact R3.
      + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & ->).
        exact (rr_trans _ _ _ _ R3 (err_rr _ _ _ _ _ _ _ E4)).
      + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & ->).
        exact (rr_trans _ _ _ _ R3 (err_rr _ _ _ _ _ _ _ E4)).
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & ->); exact R2.
  Qed.

  Lemma load_fd : forall g len gh r gh', gz_load_m StrError.strerror_m err hk g len gh = MRet (r, gh') ->
    gz_fd (snd r) = gz_fd g.
  Proof.
    intros g len gh r gh' H. unfold gz_load_m in H.
    apply GzReadCP0.sbind_mret in H as (u & gh1 & _ & H).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh2 & _ & H).
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & gh3 & _ & H).
      destruct (e =? EAGAIN); [destruct (negb (length bytes =? 0)%nat)|].
      + apply GzReadCP0.sret_mret in H as (-> & _). reflexivity.
      + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        exact (GzReadFuelSPf.gz_error_h_fd _ _ _ _ _ _ _ E4).
      + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        exact (GzReadFuelSPf.gz_error_h_fd _ _ _ _ _ _ _ E4).
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & _); reflexivity.
  Qed.

  Lemma avail_rr : forall g gh r gh', gz_avail_m StrError.strerror_m err hk g gh = MRet (r, gh') ->
    rr (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh') (gz_fd g) /\ gz_fd (snd r) = gz_fd g.
  Proof.
    intros g gh r gh' H. unfold gz_avail_m in H.
    destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR)));
      [apply GzReadCP0.sret_mret in H as (-> & ->); split; [apply rr_refl | reflexivity]|].
    destruct (negb (gz_eof g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & ->); split; [apply rr_refl | reflexivity]|].
    destruct (gz_in g) as [[bi ii]|]; [|apply GzReadCP0.sret_mret in H as (-> & ->); split; [apply rr_refl | reflexivity]].
    apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H).
    pose proof (load_rr _ _ _ _ _ E1) as R1. pose proof (load_fd _ _ _ _ _ E1) as F1. cbn in R1, F1.
    destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & ->); cbn; split; [exact R1 | exact F1 | exact R1 | exact F1].
  Qed.

  Lemma malloc_sys : forall n gh a gh', ZHooksS.gh_malloc hk n gh = MRet (a, gh') -> ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh.
  Proof.
    intros n gh a gh' E. simpl in E. unfold ZHooksS.tramp_alloc in E.
    match type of E with context [if ?c then _ else _] => destruct c end; injection E as _ <-; reflexivity.
  Qed.

  Lemma free_sys : forall b gh a gh', ZHooksS.gh_free hk b gh = MRet (a, gh') -> ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh.
  Proof. intros b gh a gh' E. simpl in E. unfold ZHooksS.tramp_free in E. injection E as _ <-. reflexivity. Qed.

  Lemma free_opt_sys : forall b gh a gh', gz_free_opt hk b gh = MRet (a, gh') -> ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh.
  Proof.
    intros b gh a gh' E. unfold gz_free_opt in E. destruct b as [b|];
      [exact (free_sys _ _ _ _ E) | apply GzReadCP0.sret_mret in E as (_ & ->); reflexivity].
  Qed.

  Ltac sys_of E :=
    first [ exact (free_sys _ _ _ _ E) | exact (free_opt_sys _ _ _ _ E) | exact (malloc_sys _ _ _ _ E)
          | (apply GzReadCP0.sret_mret in E as (_ & ->); reflexivity) ].

  Lemma inf_reset_sys : forall g gh g' gh', gz_inf_reset hk g gh = MRet (g', gh') ->
    ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh /\ gz_fd g' = gz_fd g.
  Proof.
    intros g gh g' gh' E. unfold gz_inf_reset in E. destruct (gz_strm g) as [| |z st].
    1, 2: (apply GzReadCP0.sret_mret in E as (-> & ->); split; reflexivity).
    apply GzReadCP0.sbind_mret in E as ([[st' z'] x] & s1 & E1 & E). apply GzReadCP0.sret_mret in E as (-> & ->).
    split; [exact (GzReadSysPf.gz_resetH_sys garb st z gh _ s1 E1) | reflexivity].
  Qed.

  Lemma look_rr : forall g gh r gh', gz_look_m StrError.strerror_m err hk g gh = MRet (r, gh') ->
    rr (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh') (gz_fd g) /\ gz_fd (snd r) = gz_fd g.
  Proof.
    intros g gh r gh' H. unfold gz_look_m in H.
    apply GzReadCP0.sbind_mret in H as ([ok g1] & gh1 & E1 & H).
    assert (K1 : ZHooksS.gs_sys gh1 = ZHooksS.gs_sys gh /\ gz_fd g1 = gz_fd g).
    { unfold gz_look_alloc in E1. destruct (negb (gz_size g =? 0)).
      - apply GzReadCP0.sret_mret in E1 as (E & ->). injection E as _ ->. split; reflexivity.
      - apply GzReadCP0.sbind_mret in E1 as (ri & s2 & E2 & E1). apply GzReadCP0.sbind_mret in E1 as (ro & s3 & E3 & E1).
        pose proof (malloc_sys _ _ _ _ E2) as S2. pose proof (malloc_sys _ _ _ _ E3) as S3.
        destruct ri as [[bi fi]|], ro as [[bo fo]|];
          [apply GzReadCP0.sbind_mret in E1 as ([ost zr] & s4 & E4 & E1);
           pose proof (GzReadSysPf.gz_init2_sys garb _ s3 _ s4 E4) as S4;
           destruct ost;
           [apply GzReadCP0.sret_mret in E1 as (E & ->); injection E as _ ->; split; [congruence | reflexivity]|]
          | | |];
          (apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & E5 & E1); apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & E6 & E1);
           apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1); apply GzReadCP0.sret_mret in E1 as (E & ->);
           injection E as _ ->;
           assert (S5 : ZHooksS.gs_sys s5 = ZHooksS.gs_sys _) by sys_of E5;
           assert (S6 : ZHooksS.gs_sys s6 = ZHooksS.gs_sys s5) by sys_of E6;
           pose proof (GzReadFuelSPf.gz_error_h_sys garb _ _ _ _ _ _ E7) as S7;
           pose proof (GzReadFuelSPf.gz_error_h_fd _ _ _ _ _ _ _ E7) as F7;
           split; [congruence | rewrite F7; reflexivity]). }
    destruct K1 as (S1 & F1).
    destruct (negb ok); [apply GzReadCP0.sret_mret in H as (-> & ->); split; [apply rr_eq; exact S1 | exact F1]|].
    cbv zeta in H.
    assert (AV : forall rc g2 gh2, gz_avail_m StrError.strerror_m err hk g1 gh1 = MRet ((rc, g2), gh2) ->
                 rr (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh2) (gz_fd g) /\ gz_fd g2 = gz_fd g).
    { intros rc g2 gh2 E2. destruct (avail_rr _ _ _ _ E2) as (R2 & F2). cbn [snd] in F2.
      rewrite F1 in R2. split; [exact (rr_trans _ _ _ _ (rr_eq _ _ _ S1) R2) | congruence]. }
    destruct ((gz_direct g1 =? -1) || (gz_junk g1 =? 0)).
    - destruct ((gz_junk g1 =? 0) && (gz_avail_in g1 =? 0)).
      + apply GzReadCP0.sbind_mret in H as ([rc g2] & gh2 & E2 & H). destruct (AV _ _ _ E2) as (R2 & F2).
        destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact R2 | exact F2]|].
        destruct (gz_avail_in g2 =? 0); [apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact R2 | exact F2]|].
        apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & ->).
        destruct (inf_reset_sys _ _ _ _ E3) as (S3 & F3). split; [exact (rr_trans _ _ _ _ R2 (rr_eq _ _ _ S3)) | cbn; congruence].
      + apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & ->).
        destruct (inf_reset_sys _ _ _ _ E3) as (S3 & F3). split; [apply rr_eq; congruence | cbn; congruence].
    - apply GzReadCP0.sbind_mret in H as ([rc g2] & gh2 & E2 & H). destruct (AV _ _ _ E2) as (R2 & F2).
      destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact R2 | exact F2]|].
      destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4)));
        [apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact R2 | exact F2]|].
      destruct ((3 <? gz_avail_in g2) && gz_magic4 (gz_in_bytes g2)).
      + apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & ->).
        destruct (inf_reset_sys _ _ _ _ E3) as (S3 & F3). split; [exact (rr_trans _ _ _ _ R2 (rr_eq _ _ _ S3)) | cbn; congruence].
      + apply GzReadCP0.sret_mret in H as (-> & ->). split; [exact R2|]. cbn. destruct (gz_out g2) as [[bo oo]|]; cbn; exact F2.
  Qed.

  Lemma decomp_loop_rr : forall fuel had ret acc g gh r gh',
    gz_decomp_loop StrError.strerror_m err hk fuel had ret acc g gh = MRet (r, gh') ->
    rr (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh') (gz_fd g) /\ gz_fd (snd r) = gz_fd g.
  Proof.
    induction fuel as [|f IH]; intros had ret acc g gh r gh' H; cbn [gz_decomp_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & ->). split; [apply rr_refl | reflexivity]. }
    apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H).
    assert (K1 : rr (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh1) (gz_fd g) /\ gz_fd g1 = gz_fd g).
    { destruct (gz_avail_in g =? 0).
      - destruct (avail_rr _ _ _ _ E1) as (R & F). exact (conj R F).
      - apply GzReadCP0.sret_mret in E1 as (E & ->). injection E as _ ->. split; [apply rr_refl | reflexivity]. }
    destruct K1 as (R1 & F1).
    destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact R1 | exact F1]|].
    destruct (gz_avail_in g1 =? 0).
    { apply GzReadCP0.sbind_mret in H as (g2 & gh2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & ->). cbn.
      destruct (gz_again g1 =? 0).
      - split; [exact (rr_trans _ _ _ _ R1 (err_rr _ _ _ _ _ _ _ E2)) | rewrite (GzReadFuelSPf.gz_error_h_fd _ _ _ _ _ _ _ E2); exact F1].
      - apply GzReadCP0.sret_mret in E2 as (-> & ->). split; [exact R1 | exact F1]. }
    destruct (gz_strm g1) as [| |z st];
      [apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact R1 | exact F1]
      | apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact R1 | exact F1]|].
    apply GzReadCP0.sbind_mret in H as ([[st' zr] hd'] & gh2 & E2 & H). cbv zeta in H.
    pose proof (GzReadSysPf.gz_inflate_hm_sys garb st _ _ z gh1 _ gh2 E2) as S2.
    pose proof (rr_trans _ _ _ _ R1 (rr_eq _ _ _ S2)) as R2.
    repeat match type of H with context [if ?c then _ else _] => destruct c end;
    first
      [ apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H); apply GzReadCP0.sret_mret in H as (-> & ->); cbn;
        split; [exact (rr_trans _ _ _ _ R2 (err_rr _ _ _ _ _ _ _ E3)) | rewrite (GzReadFuelSPf.gz_error_h_fd _ _ _ _ _ _ _ E3); cbn; exact F1]
      | apply GzReadCP0.sret_mret in H as (-> & ->); cbn; split; [exact R2 | exact F1]
      | destruct (IH _ _ _ _ _ _ _ H) as (R3 & F3); cbn in R3, F3;
        split; [rewrite F1 in R3; exact (rr_trans _ _ _ _ R2 R3) | rewrite F3; exact F1] ].
  Qed.

  Lemma decomp_rr : forall fuel g tgt n gh r gh', gz_decomp_m StrError.strerror_m err hk fuel g tgt n gh = MRet (r, gh') ->
    rr (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh') (gz_fd g) /\ gz_fd (snd r) = gz_fd g.
  Proof.
    intros fuel g tgt n gh r gh' H. unfold gz_decomp_m in H.
    apply GzReadCP0.sbind_mret in H as ([[ret bytes] g1] & gh1 & E1 & H).
    destruct (decomp_loop_rr _ _ _ _ _ _ _ _ E1) as (R & F). cbn in F.
    cbv beta iota zeta in H.
    destruct (ret =? ZIface.Z_STREAM_END); apply GzReadCP0.sret_mret in H as (-> & ->); split; try exact R;
      cbn; destruct tgt; [destruct (gz_out g1) as [[bo oo]|]| |destruct (gz_out g1) as [[bo oo]|]|]; cbn; exact F.
  Qed.

  Lemma fetch_loop_rr : forall c fuel g gh r gh',
    gz_fetch_loop StrError.strerror_m err (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m c) hk fuel g gh = MRet (r, gh') ->
    rr (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh') (gz_fd g) /\ gz_fd (snd r) = gz_fd g.
  Proof.
    intros c. induction fuel as [|f IH]; intros g gh r gh' H; cbn [gz_fetch_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & ->). split; [apply rr_refl | reflexivity]. }
    cbv beta iota zeta in H.
    destruct (gz_how g =? LOOK).
    - apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H). cbv beta iota in H.
      destruct (look_rr _ _ _ _ E1) as (R1 & F1). cbn [snd] in F1.
      destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact R1 | exact F1]|].
      destruct (gz_how g1 =? LOOK); [apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact R1 | exact F1]|].
      match type of H with context [if ?c then _ else _] => destruct c end;
        [destruct (IH _ _ _ _ H) as (R2 & F2); rewrite F1 in R2;
         split; [exact (rr_trans _ _ _ _ R1 R2) | rewrite F2; exact F1]
        | apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact R1 | exact F1]].
    - destruct (gz_how g =? COPY).
      + destruct (gz_out g) as [[bo oo]|]; [|apply GzReadCP0.sret_mret in H as (-> & ->); split; [apply rr_refl | reflexivity]].
        apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota zeta in H.
        pose proof (load_rr _ _ _ _ _ E1) as R1. pose proof (load_fd _ _ _ _ _ E1) as F1. cbn in R1, F1.
        destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & ->); cbn; split; first [exact R1 | exact F1].
      + destruct (gz_how g =? GZIP).
        * apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota in H.
          destruct (decomp_rr c g GzToOut (2 * gz_size g) gh ((rc, bytes), g1) gh1 E1) as (R1 & F1). cbn [snd] in F1.
          destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact R1 | exact F1]|].
          match type of H with context [if ?c then _ else _] => destruct c end;
            [destruct (IH _ _ _ _ H) as (R2 & F2); rewrite F1 in R2;
             split; [exact (rr_trans _ _ _ _ R1 R2) | rewrite F2; exact F1]
            | apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact R1 | exact F1]].
        * apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & ->). cbn.
          split; [exact (err_rr _ _ _ _ _ _ _ E1) | exact (GzReadFuelSPf.gz_error_h_fd _ _ _ _ _ _ _ E1)].
  Qed.

  Lemma fetch_rr : forall c fuel g gh r gh',
    gz_fetch_m StrError.strerror_m err (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m c) hk fuel g gh = MRet (r, gh') ->
    rr (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh') (gz_fd g) /\ gz_fd (snd r) = gz_fd g.
  Proof.
    intros c fuel g gh r gh' H. unfold gz_fetch_m in H.
    destruct (gz_serious g && (gz_again g =? 0));
      [apply GzReadCP0.sret_mret in H as (-> & ->); split; [apply rr_refl | reflexivity]|].
    exact (fetch_loop_rr c fuel g gh r gh' H).
  Qed.
End Keep.

 
Definition rd_f2 (g : gzst) (gh : ZHooksS.zgS) : Prop :=
  SysState.desc_of (ZHooksS.gs_sys gh) (gz_fd g) <> None -> SysState.s_size (ZHooksS.gs_sys gh) <= GZ_RD_FILE_MAX.

Lemma rd_f2_rr : forall g gh g' gh', rd_f2 g gh -> rr (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh') (gz_fd g) ->
  gz_fd g' = gz_fd g -> rd_f2 g' gh'.
Proof.
  intros g gh g' gh' F (S & A) FD D. rewrite FD in D. rewrite S. apply F. intros X. exact (D (A X)).
Qed.

 
Theorem fetch_f2 : forall garb c fuel g gh r gh', rd_f2 g gh ->
  gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m c) (ZHooksS.hooksS garb) fuel g gh = MRet (r, gh') ->
  rd_f2 (snd r) gh'.
Proof.
  intros garb c fuel g gh r gh' F H. destruct (fetch_rr garb c fuel g gh r gh' H) as (R & FD).
  exact (rd_f2_rr g gh (snd r) gh' F R FD).
Qed.

Theorem look_f2 : forall garb g gh r gh', rd_f2 g gh ->
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS garb) g gh = MRet (r, gh') -> rd_f2 (snd r) gh'.
Proof.
  intros garb g gh r gh' F H. destruct (look_rr garb g gh r gh' H) as (R & FD).
  exact (rd_f2_rr g gh (snd r) gh' F R FD).
Qed.

Theorem decomp_f2 : forall garb c g tgt n gh r gh', rd_f2 g gh ->
  GzReadFuel.rd_decomp StrError.strerror_m c (ZHooksS.hooksS garb) g tgt n gh = MRet (r, gh') -> rd_f2 (snd r) gh'.
Proof.
  intros garb c g tgt n gh r gh' F H. destruct (decomp_rr garb c g tgt n gh r gh' H) as (R & FD).
  exact (rd_f2_rr g gh (snd r) gh' F R FD).
Qed.

Theorem avail_f2 : forall garb g gh r gh', rd_f2 g gh ->
  gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS garb) g gh = MRet (r, gh') -> rd_f2 (snd r) gh'.
Proof.
  intros garb g gh r gh' F H. destruct (avail_rr garb g gh r gh' H) as (R & FD).
  exact (rd_f2_rr g gh (snd r) gh' F R FD).
Qed.
