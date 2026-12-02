(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState GzHeader DeflateGz Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzWrite_m GzPut_m.
Import ListNotations.
Open Scope Z_scope.

 
Lemma mbind_ret_inv_pa : forall {A B} (m : M A) (f : A -> M B) b,
  mbind m f = MRet b -> exists a, m = MRet a /\ f a = MRet b.
Proof.
  intros A B m f b H. destruct m as [a| bs k| c| k]; cbn in H;
    [exists a; split; [reflexivity| exact H]| discriminate H| discriminate H| discriminate H].
Qed.

Lemma sbind_inv_pa : forall {St A B} (m : SM St A) (f : A -> SM St B) s x,
  sbind m f s = MRet x -> exists a s1, m s = MRet (a, s1) /\ f a s1 = MRet x.
Proof.
  intros St A B m f s x H. unfold sbind in H. apply mbind_ret_inv_pa in H as ([a s1] & E & F).
  exists a, s1. split; [exact E| exact F].
Qed.

Lemma sbind_ret_pa : forall {St A B} (m : SM St A) (f : A -> SM St B) s a s1,
  m s = MRet (a, s1) -> sbind m f s = f a s1.
Proof. intros St A B m f s a s1 H. unfold sbind. rewrite H. reflexivity. Qed.

 
Definition SW (g g' : gzst) : Prop := gz_size g' = gz_size g /\ gz_want g' = gz_want g.
Lemma SW_refl : forall g, SW g g.
Proof. intros g. split; reflexivity. Qed.
Lemma SW_trans : forall g1 g2 g3, SW g1 g2 -> SW g2 g3 -> SW g1 g3.
Proof. intros g1 g2 g3 [A B] [C D]. split; congruence. Qed.

Lemma errm_sw : forall g e m al, SW g (gz_error_m g e m al).
Proof.
  intros g e m al. unfold SW, gz_error_m.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; cbn; split; reflexivity.
Qed.

Ltac sw_close :=
  first [ apply errm_sw
        | (unfold SW; repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; cbn; split; reflexivity) ].

Lemma err_sw : forall (G : Type) (hk : ZHooksS.gzhooks G) g e m s g' s',
  GzErrorS.gz_error_h hk g e m s = MRet (g', s') -> SW g g'.
Proof.
  intros G hk g e m s g' s' H. unfold GzErrorS.gz_error_h in H.
  apply sbind_inv_pa in H as (u & s1 & _ & H). cbv beta in H.
  destruct m as [l|]; [destruct (e =? Z_MEM_ERROR)|].
  - unfold sret in H. injection H as <- _. sw_close.
  - apply sbind_inv_pa in H as (r & s2 & _ & H). cbv beta in H. unfold sret in H. injection H as <- _. sw_close.
  - unfold sret in H. injection H as <- _. sw_close.
Qed.

Section Write.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.
  Variable gzerr : gzst -> Z -> option (list Z) -> SM G gzst.
  Variable strerr : Z -> list Z.
  Hypothesis ERR_SW : forall g e m s g' s', gzerr g e m s = MRet (g', s') -> SW g g'.

  Lemma init_res : forall g s r g' s',
    GzWrite_m.gz_init_m hk gzerr g s = MRet ((r, g'), s') ->
    gz_want g' = gz_want g /\ (r = -1 \/ (r = 0 /\ gz_size g' = gz_want g)).
  Proof.
    intros g s r g' s' H. unfold GzWrite_m.gz_init_m in H. cbv zeta in H.
    apply sbind_inv_pa in H as (ri & s1 & _ & H). cbv beta in H.
    destruct ri as [[bi fi]|].
    - destruct (negb (gz_direct g =? 0)).
      + unfold sret in H. injection H as <- <- _. cbn. split; [reflexivity| right; split; reflexivity].
      + apply sbind_inv_pa in H as (ro & s2 & _ & H). cbv beta in H. destruct ro as [[bo fo]|].
        * apply sbind_inv_pa in H as ([od zr] & s3 & _ & H). cbv beta iota in H. destruct od as [ds|].
          -- destruct (zr_rc zr =? Z_OK).
             ++ unfold sret in H. injection H as <- <- _. cbn. split; [reflexivity| right; split; reflexivity].
             ++ apply sbind_inv_pa in H as (u1 & s4 & _ & H). cbv beta in H.
                apply sbind_inv_pa in H as (u2 & s5 & _ & H). cbv beta in H.
                apply sbind_inv_pa in H as (g1 & s6 & EG & H). cbv beta in H. unfold sret in H. injection H as <- <- _.
                destruct (ERR_SW _ _ _ _ _ _ EG) as [_ W]. split; [exact W| left; reflexivity].
          -- apply sbind_inv_pa in H as (u1 & s4 & _ & H). cbv beta in H.
             apply sbind_inv_pa in H as (u2 & s5 & _ & H). cbv beta in H.
             apply sbind_inv_pa in H as (g1 & s6 & EG & H). cbv beta in H. unfold sret in H. injection H as <- <- _.
             destruct (ERR_SW _ _ _ _ _ _ EG) as [_ W]. split; [exact W| left; reflexivity].
        * apply sbind_inv_pa in H as (u1 & s3 & _ & H). cbv beta in H.
          apply sbind_inv_pa in H as (g1 & s4 & EG & H). cbv beta in H. unfold sret in H. injection H as <- <- _.
          destruct (ERR_SW _ _ _ _ _ _ EG) as [_ W]. split; [exact W| left; reflexivity].
    - apply sbind_inv_pa in H as (g1 & s2 & EG & H). cbv beta in H. unfold sret in H. injection H as <- <- _.
      destruct (ERR_SW _ _ _ _ _ _ EG) as [_ W]. split; [exact W| left; reflexivity].
  Qed.

  Lemma write0_sw : forall g bs s r g' s', GzWrite_m.write0 hk g bs s = MRet ((r, g'), s') -> SW g g'.
  Proof.
    intros g bs s r g' s' H. unfold GzWrite_m.write0 in H.
    apply sbind_inv_pa in H as (u & s1 & _ & H). cbv beta in H.
    apply sbind_inv_pa in H as (r0 & s2 & _ & H). cbv beta in H. unfold sret in H. injection H as _ <- _.
    split; reflexivity.
  Qed.

  Lemma wr_direct_sw : forall fuel g ext s b g' ext' s',
    GzWrite_m.wr_direct hk fuel g ext s = MRet ((b, g', ext'), s') -> SW g g'.
  Proof.
    induction fuel as [|f IH]; intros g ext s b g' ext' s' H; cbn [GzWrite_m.wr_direct] in H.
    - unfold sret in H. injection H as _ <- _ _. apply SW_refl.
    - destruct (gz_avail_in g =? 0).
      + unfold sret in H. injection H as _ <- _ _. apply SW_refl.
      + apply sbind_inv_pa in H as ([r g1] & s1 & E1 & H). cbv beta iota in H.
        pose proof (write0_sw _ _ _ _ _ _ E1) as W1.
        destruct (r <? 0).
        * unfold sret in H. injection H as _ <- _ _. exact W1.
        * destruct (GzWrite_m.in_adv g1 ext r) as [g2 ext2] eqn:EA.
          apply IH in H. eapply SW_trans; [exact W1|]. eapply SW_trans; [| exact H].
          unfold GzWrite_m.in_adv in EA. injection EA as <- _. split; reflexivity.
  Qed.

  Lemma wr_out_sw : forall fuel g s b g' s', GzWrite_m.wr_out hk fuel g s = MRet ((b, g'), s') -> SW g g'.
  Proof.
    induction fuel as [|f IH]; intros g s b g' s' H; cbn [GzWrite_m.wr_out] in H.
    - unfold sret in H. injection H as _ <- _. apply SW_refl.
    - cbv zeta in H. destruct (gz_next g <? GzWrite_m.ptr_off (gz_next_out g)).
      + apply sbind_inv_pa in H as ([r g1] & s1 & E1 & H). cbv beta iota in H.
        pose proof (write0_sw _ _ _ _ _ _ E1) as W1.
        destruct (r <? 0).
        * unfold sret in H. injection H as _ <- _. exact W1.
        * apply IH in H. eapply SW_trans; [exact W1|]. eapply SW_trans; [| exact H]. split; reflexivity.
      + unfold sret in H. injection H as _ <- _. apply SW_refl.
  Qed.

  Lemma defl_step_sw : forall g ext flush, SW g (fst (fst (fst (GzWrite_m.defl_step g ext flush)))).
  Proof.
    intros g ext flush. unfold GzWrite_m.defl_step.
    destruct (gz_strm g) as [| z ds |]; try (cbn; split; reflexivity).
    destruct (DeflateGz.deflate_gm GzHeader.gz_header_zero ds _ flush) as [ds' zr].
    cbv zeta. unfold GzWrite_m.in_adv. cbn. split; reflexivity.
  Qed.

  Lemma dloop_sw : forall fuel g ext flush ret s co g' ext' s',
    GzWrite_m.dloop hk fuel g ext flush ret s = MRet ((co, g', ext'), s') -> SW g g'.
  Proof.
    induction fuel as [|f IH]; intros g ext flush ret s co g' ext' s' H; cbn [GzWrite_m.dloop] in H.
    - unfold sret in H. injection H as _ <- _ _. apply SW_refl.
    - cbv zeta in H.
      apply sbind_inv_pa in H as ([ok g1] & s1 & E1 & H). cbv beta iota in H.
      assert (W1 : SW g g1).
      { destruct (_ || _).
        - exact (wr_out_sw _ _ _ _ _ _ E1).
        - unfold sret in E1. injection E1 as _ <- _. apply SW_refl. }
      destruct (negb ok).
      + unfold sret in H. injection H as _ <- _ _. exact W1.
      + set (g2 := if gz_avail_out g1 =? 0
                   then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g1) g1)) else g1) in H.
        assert (W2 : SW g1 g2) by (unfold g2; destruct (gz_avail_out g1 =? 0); split; reflexivity).
        pose proof (defl_step_sw g2 ext flush) as W3.
        destruct (GzWrite_m.defl_step g2 ext flush) as [[[g3 ext3] rc] made]. cbn [fst] in W3.
        destruct (rc =? GzWrite_m.ZW_STREAM_ERROR).
        * unfold sret in H. injection H as _ <- _ _. eapply SW_trans; [exact W1|]. eapply SW_trans; [exact W2| exact W3].
        * destruct (made =? 0).
          -- unfold sret in H. injection H as _ <- _ _. eapply SW_trans; [exact W1|]. eapply SW_trans; [exact W2| exact W3].
          -- apply IH in H. eapply SW_trans; [exact W1|]. eapply SW_trans; [exact W2|]. eapply SW_trans; [exact W3| exact H].
  Qed.

  Lemma reset_strm_sw : forall g, SW g (GzWrite_m.reset_strm g).
  Proof.
    intros g. unfold GzWrite_m.reset_strm. destruct (gz_strm g) as [| z ds |]; try apply SW_refl.
    destruct (Api14.deflateReset14_m ds _) as [ds' zr]. split; reflexivity.
  Qed.

  Lemma werr_sw : forall g s g' s', GzWrite_m.werr hk gzerr strerr g s = MRet (g', s') -> SW g g'.
  Proof.
    intros g s g' s' H. unfold GzWrite_m.werr in H.
    apply sbind_inv_pa in H as (e & s1 & _ & H). cbv beta in H.
    apply ERR_SW in H. eapply SW_trans; [| exact H]. destruct (e =? GzWrite_m.EAGAIN_W); split; reflexivity.
  Qed.

  Lemma comp_tail_sw : forall g ext flush s r g' ext' s',
    GzWrite_m.gz_comp_tail hk gzerr strerr g ext flush s = MRet ((r, g', ext'), s') -> SW g g'.
  Proof.
    intros g ext flush s r g' ext' s' H. unfold GzWrite_m.gz_comp_tail in H.
    destruct (_ && _ && _).
    - unfold sret in H. injection H as _ <- _ _. apply SW_refl.
    - cbv zeta in H.
      set (g0 := if gz_reset g =? 0 then g else gz_set_reset 0 (GzWrite_m.reset_strm g)) in H.
      assert (W0 : SW g g0).
      { unfold g0. destruct (gz_reset g =? 0); [apply SW_refl|]. eapply SW_trans; [apply reset_strm_sw| split; reflexivity]. }
      apply sbind_inv_pa in H as ([[co g1] ext1] & s1 & E1 & H). cbv beta iota in H.
      pose proof (dloop_sw _ _ _ _ _ _ _ _ _ _ E1) as W1.
      destruct co.
      + unfold sret in H. injection H as _ <- _ _. eapply SW_trans; [exact W0|]. eapply SW_trans; [exact W1|].
        destruct (flush =? GzWrite_m.ZW_FINISH); split; reflexivity.
      + apply sbind_inv_pa in H as (e & s2 & _ & H). cbv beta zeta in H.
        apply sbind_inv_pa in H as (g2 & s3 & E2 & H). cbv beta in H. unfold sret in H. injection H as _ <- _ _.
        pose proof (ERR_SW _ _ _ _ _ _ E2) as W2.
        eapply SW_trans; [exact W0|]. eapply SW_trans; [exact W1|]. eapply SW_trans; [| exact W2].
        destruct (e =? GzWrite_m.EAGAIN_W), (flush =? GzWrite_m.ZW_FINISH); try destruct (ret =? GzWrite_m.ZW_STREAM_END);
          split; reflexivity.
      + apply sbind_inv_pa in H as (g2 & s2 & E2 & H). cbv beta in H. unfold sret in H. injection H as _ <- _ _.
        eapply SW_trans; [exact W0|]. eapply SW_trans; [exact W1| exact (ERR_SW _ _ _ _ _ _ E2)].
  Qed.

  Lemma comp_x_sw : forall g ext flush s r g' ext' s', gz_size g <> 0 ->
    GzWrite_m.gz_comp_x hk gzerr strerr g ext flush s = MRet ((r, g', ext'), s') -> SW g g'.
  Proof.
    intros g ext flush s r g' ext' s' NZ H. unfold GzWrite_m.gz_comp_x in H.
    rewrite (proj2 (Z.eqb_neq _ _) NZ) in H.
    apply sbind_inv_pa in H as ([r0 g1] & s1 & E1 & H). cbv beta iota in H.
    unfold sret in E1. injection E1 as <- <- <-. change (0 =? -1) with false in H. cbv iota in H.
    destruct (negb (gz_direct g =? 0)).
    - apply sbind_inv_pa in H as ([[ok g2] ext2] & s2 & E2 & H). cbv beta iota in H.
      pose proof (wr_direct_sw _ _ _ _ _ _ _ _ E2) as W2.
      destruct ok.
      + unfold sret in H. injection H as _ <- _ _. exact W2.
      + apply sbind_inv_pa in H as (g3 & s3 & E3 & H). cbv beta in H. unfold sret in H. injection H as _ <- _ _.
        eapply SW_trans; [exact W2| exact (werr_sw _ _ _ _ E3)].
    - destruct (gz_finish g =? 0).
      + exact (comp_tail_sw _ _ _ _ _ _ _ _ H).
      + cbv zeta in H. destruct (_ && _).
        * eapply SW_trans; [| exact (comp_tail_sw _ _ _ _ _ _ _ _ H)]. split; reflexivity.
        * apply sbind_inv_pa in H as ([[r1 g2] e2] & s2 & E2 & H). cbv beta iota zeta in H.
          pose proof (comp_tail_sw _ _ _ _ _ _ _ _ E2) as W2.
          destruct (r1 =? -1).
          -- unfold sret in H. injection H as _ <- _ _. eapply SW_trans; [| split; reflexivity].
             eapply SW_trans; [| exact W2]. split; reflexivity.
          -- eapply SW_trans; [| exact (comp_tail_sw _ _ _ _ _ _ _ _ H)].
             eapply SW_trans; [| split; reflexivity]. eapply SW_trans; [| exact W2]. split; reflexivity.
  Qed.

  Lemma comp_sw : forall g flush s r g' s', gz_size g <> 0 ->
    GzWrite_m.gz_comp_m hk gzerr strerr g flush s = MRet ((r, g'), s') -> SW g g'.
  Proof.
    intros g flush s r g' s' NZ H. unfold GzWrite_m.gz_comp_m in H.
    apply sbind_inv_pa in H as ([[r1 g1] e1] & s1 & E1 & H). cbv beta iota in H.
    unfold sret in H. injection H as _ <- _. exact (comp_x_sw _ _ _ _ _ _ _ _ NZ E1).
  Qed.

  Lemma zero_loop_sw : forall fuel first g s r g' s', gz_size g <> 0 ->
    GzWrite_m.zero_loop hk gzerr strerr fuel first g s = MRet ((r, g'), s') -> SW g g'.
  Proof.
    induction fuel as [|f IH]; intros first g s r g' s' NZ H; cbn [GzWrite_m.zero_loop] in H.
    - unfold sret in H. injection H as _ <- _. apply SW_refl.
    - cbv zeta in H.
      set (n := if gz_skip g <? gz_size g then gz_skip g else gz_size g) in H.
      set (g0 := if first then gz_set_in (GzWrite_m.buf_set (gz_in g)
                                (GzWrite_m.splice (GzWrite_m.buf_bytes (gz_in g)) 0 (repeat 0 (Z.to_nat n)))) g else g) in H.
      assert (W0 : SW g g0) by (unfold g0; destruct first; split; reflexivity).
      apply sbind_inv_pa in H as ([r1 g1] & s1 & E1 & H). cbv beta iota zeta in H.
      assert (NZ1 : gz_size (gz_set_next_in (GpBuf 0) (gz_set_avail_in n g0)) <> 0) by (cbn; rewrite (proj1 W0); exact NZ).
      pose proof (comp_sw _ _ _ _ _ _ NZ1 E1) as W1.
      assert (W01 : SW g g1) by (eapply SW_trans; [exact W0|]; eapply SW_trans; [| exact W1]; split; reflexivity).
      set (g2 := gz_set_skip _ (gz_set_pos _ g1)) in H.
      assert (W2 : SW g g2) by (eapply SW_trans; [exact W01| split; reflexivity]).
      destruct (r1 =? -1).
      + unfold sret in H. injection H as _ <- _. eapply SW_trans; [exact W2| split; reflexivity].
      + destruct (gz_skip g2 =? 0).
        * unfold sret in H. injection H as _ <- _. exact W2.
        * apply IH in H; [eapply SW_trans; [exact W2| exact H]|]. rewrite (proj1 W2). exact NZ.
  Qed.

  Lemma zero_res : forall g s r g' s', (gz_size g = 0 -> 0 < gz_want g) ->
    GzWrite_m.gz_zero_m hk gzerr strerr g s = MRet ((r, g'), s') ->
    gz_want g' = gz_want g /\ (r = -1 \/ gz_size g' = (if gz_size g =? 0 then gz_want g else gz_size g)).
  Proof.
    intros g s r g' s' WP H. unfold GzWrite_m.gz_zero_m in H.
    apply sbind_inv_pa in H as ([r0 g1] & s1 & E1 & H). cbv beta iota in H.
    assert (F1 : gz_want g1 = gz_want g /\ (r0 = -1 \/ (gz_size g1 = (if gz_size g =? 0 then gz_want g else gz_size g)
                                                           /\ gz_size g1 <> 0))).
    { destruct (Z.eqb_spec (gz_size g) 0) as [Z0|Z0].
      - specialize (WP Z0).
        destruct (init_res _ _ _ _ _ E1) as [WW [R|[_ SZ]]]; split; try exact WW; [left; exact R| right; split; lia].
      - unfold sret in E1. injection E1 as <- <- _. split; [reflexivity| right; split; [reflexivity| exact Z0]]. }
    destruct F1 as [WW1 F1].
    destruct (r0 =? -1) eqn:R0.
    - unfold sret in H. injection H as <- <- _. split; [exact WW1| left; reflexivity].
    - destruct F1 as [R|[SZ1 NZ1]]; [apply Z.eqb_neq in R0; contradiction|].
      apply sbind_inv_pa in H as ([r2 g2] & s2 & E2 & H). cbv beta iota in H.
      assert (W2 : SW g1 g2).
      { destruct (gz_avail_in g1 =? 0).
        - unfold sret in E2. injection E2 as _ <- _. apply SW_refl.
        - exact (comp_sw _ _ _ _ _ _ NZ1 E2). }
      destruct (r2 =? -1).
      + unfold sret in H. injection H as <- <- _. split; [rewrite (proj2 W2); exact WW1| left; reflexivity].
      + assert (NZ2 : gz_size g2 <> 0) by (rewrite (proj1 W2); exact NZ1).
        pose proof (zero_loop_sw _ _ _ _ _ _ _ NZ2 H) as W3.
        split; [rewrite (proj2 W3), (proj2 W2); exact WW1| right; rewrite (proj1 W3), (proj1 W2); exact SZ1].
  Qed.

   
  Lemma write1_addr : forall g a a' src s x,
    (gz_size g = 0 -> 1 < gz_want g) -> (gz_size g <> 0 -> 1 < gz_size g) ->
    GzWrite_m.gz_write_m hk gzerr strerr g a src 1 s = MRet x ->
    GzWrite_m.gz_write_m hk gzerr strerr g a' src 1 s = MRet x.
  Proof.
    intros g a a' src s x H0 H1 H. unfold GzWrite_m.gz_write_m in H |- *.
    change (1 =? 0) with false in H |- *. cbv iota in H |- *.
    apply sbind_inv_pa in H as ([r0 g1] & s1 & E1 & H). rewrite (sbind_ret_pa _ _ _ _ _ E1). cbv beta iota in H |- *.
    assert (S1 : r0 = -1 \/ 1 < gz_size g1).
    { destruct (Z.eqb_spec (gz_size g) 0) as [Z0|Z0].
      - destruct (init_res _ _ _ _ _ E1) as [WW [R|[_ SZ]]]; [left; exact R| right; rewrite SZ; exact (H0 Z0)].
      - unfold sret in E1. injection E1 as <- <- _. right. exact (H1 Z0). }
    destruct (r0 =? -1) eqn:R0; [exact H|].
    destruct S1 as [R|S1]; [apply Z.eqb_neq in R0; contradiction|].
    apply sbind_inv_pa in H as ([r1 g2] & s2 & E2 & H). rewrite (sbind_ret_pa _ _ _ _ _ E2). cbv beta iota in H |- *.
    assert (S2 : r1 = -1 \/ 1 < gz_size g2).
    { destruct (gz_skip g1 =? 0).
      - unfold sret in E2. injection E2 as <- <- _. right. exact S1.
      - destruct (zero_res g1 s1 _ _ _ ltac:(intros; lia) E2) as [_ [R|SZ]]; [left; exact R| right].
        rewrite SZ. destruct (Z.eqb_spec (gz_size g1) 0); lia. }
    destruct (r1 =? -1) eqn:R1; [exact H|].
    destruct S2 as [R|S2]; [apply Z.eqb_neq in R1; contradiction|].
    rewrite (proj2 (Z.ltb_lt 1 (gz_size g2)) S2) in H |- *. exact H.
  Qed.
End Write.

 
Definition gzputc_addr_stmt : Prop :=
  forall (G : Type) (hk : ZHooksS.gzhooks G) (g : gzst) (a a' c : Z) (s : G) x,
    (gz_mode g = GZ_WRITE -> GzWrite_m.gz_wok g) ->
    GzPut_m.gzputc_m hk g a c s = MRet x -> GzPut_m.gzputc_m hk g a' c s = MRet x.

Theorem gzputc_addr : gzputc_addr_stmt.
Proof.
  unfold gzputc_addr_stmt. intros G hk g a a' c s x WOK H.
  unfold GzPut_m.gzputc_m in H |- *.
  destruct (negb (GzPut_m.gz_guard_w g)) eqn:GD; [exact H|].
  assert (MW : gz_mode g = GZ_WRITE).
  { unfold GzPut_m.gz_guard_w in GD. apply negb_false_iff, andb_true_iff in GD. destruct GD as [GM _].
    apply Z.eqb_eq. exact GM. }
  pose proof (WOK MW) as (_ & W2 & _ & _ & _ & _ & _ & _ & _ & SZW).
  assert (SZW' : gz_size g <> 0 -> gz_size g = gz_want g) by (intros NZ; exact (proj1 (SZW NZ))).
  pose proof (err_sw G hk) as ESW.
  apply sbind_inv_pa in H as (g1 & s1 & E1 & H). rewrite (sbind_ret_pa _ _ _ _ _ E1). cbv beta in H |- *.
  pose proof (ESW _ _ _ _ _ _ E1) as W1.
  apply sbind_inv_pa in H as ([z g2] & s2 & E2 & H). rewrite (sbind_ret_pa _ _ _ _ _ E2). cbv beta iota in H |- *.
  assert (S2 : z = -1 \/ ((gz_size g2 = 0 -> 1 < gz_want g2) /\ (gz_size g2 <> 0 -> 1 < gz_size g2))).
  { destruct (gz_skip g1 =? 0).
    - unfold sret in E2. injection E2 as <- <- _. right. destruct W1 as [WS WW].
      split; intros; [rewrite WW; lia| rewrite WS in *; rewrite (SZW' ltac:(assumption)); lia].
    - destruct (zero_res hk _ StrError.strerror_m (fun g0 e m s0 g' s' X => ESW g0 e m s0 g' s' X) g1 s1 _ _ _
                  ltac:(intros; destruct W1 as [_ WW]; rewrite WW; lia) E2) as [WW2 [R|SZ]]; [left; exact R| right].
      destruct W1 as [WS WW]. rewrite WW in WW2. split; intros Hs.
      + rewrite WW2. lia.
      + rewrite SZ. rewrite WS. destruct (Z.eqb_spec (gz_size g) 0) as [Z0|Z0]; [lia| rewrite (SZW' Z0); lia]. }
  destruct (z =? -1) eqn:ZZ; [exact H|].
  destruct S2 as [R|[S20 S21]]; [apply Z.eqb_neq in ZZ; contradiction|].
  apply sbind_inv_pa in H as ([put g3] & s3 & E3 & H).
  pose proof (write1_addr hk _ StrError.strerror_m (fun g0 e m s0 g' s' X => ESW g0 e m s0 g' s' X) g2 a a' _ s2 _
                S20 S21 E3) as E3'.
  rewrite (sbind_ret_pa _ _ _ _ _ E3'). exact H.
Qed.
