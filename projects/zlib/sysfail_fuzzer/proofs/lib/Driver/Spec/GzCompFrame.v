(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz GzHeader Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

 
Definition gz_frame (g g' : gzst) : Prop :=
  gz_pos g' = gz_pos g /\ gz_skip g' = gz_skip g /\ gz_have g' = gz_have g.

Lemma fr_refl : forall g, gz_frame g g.
Proof. intros g. split; [reflexivity | split; reflexivity]. Qed.

Lemma fr_trans : forall a b c, gz_frame a b -> gz_frame b c -> gz_frame a c.
Proof. intros a b c (E1 & E2 & E3) (F1 & F2 & F3). split; [congruence | split; congruence]. Qed.

 
Ltac frs := unfold gz_frame; split; [reflexivity | split; reflexivity].

 
Definition gzerr_frame {G : Type} (gzerr : gzst -> Z -> option (list Z) -> ZIface.SM G gzst) : Prop :=
  forall g err msg s g' s', gzerr g err msg s = MRet (g', s') -> gz_frame g g'.

 
Lemma mbind_ret : forall {A B : Type} (m : M A) (f : A -> M B) b, mbind m f = MRet b -> exists a, m = MRet a /\ f a = MRet b.
Proof.
  intros A B m f b H. destruct m as [a|bs k|c|k]; cbn in H; try discriminate H. exists a. split; [reflexivity | exact H].
Qed.

Lemma sbind_ret : forall {St A B : Type} (m : ZIface.SM St A) (f : A -> ZIface.SM St B) s b s',
  ZIface.sbind m f s = MRet (b, s') -> exists a s1, m s = MRet (a, s1) /\ f a s1 = MRet (b, s').
Proof.
  intros St A B m f s b s' H. unfold ZIface.sbind in H. apply mbind_ret in H. destruct H as ([a s1] & E1 & E2).
  exists a, s1. split; [exact E1 | exact E2].
Qed.

Lemma sret_ret : forall {St A : Type} (a : A) (s : St) b s', @ZIface.sret St A a s = MRet (b, s') -> b = a /\ s' = s.
Proof.
  intros St A a s b s' H. unfold ZIface.sret in H. injection H as E1 E2. split; [symmetry; exact E1 | symmetry; exact E2].
Qed.

Ltac sinv H a s1 E := apply sbind_ret in H; destruct H as (a & s1 & E & H); cbv beta in H.
Ltac rinv H := apply sret_ret in H; destruct H as (-> & ->).

 
 

Lemma write0_fr : forall {G : Type} (hk : ZHooksS.gzhooks G) g bs s r s',
  write0 hk g bs s = MRet (r, s') -> snd r = gz_set_again 0 g.
Proof. intros G hk g bs s r s' H. unfold write0 in H. sinv H u s1 E1. sinv H w s2 E2. rinv H. reflexivity. Qed.

Lemma wr_direct_fr : forall {G : Type} (hk : ZHooksS.gzhooks G) fuel g ext s r s',
  wr_direct hk fuel g ext s = MRet (r, s') -> gz_frame g (snd (fst r)).
Proof.
  intros G hk fuel. induction fuel as [|f IH]; intros g ext s r s' H; cbn [wr_direct] in H.
  - rinv H. apply fr_refl.
  - destruct (gz_avail_in g =? 0).
    + rinv H. apply fr_refl.
    + sinv H rg s1 E1. destruct rg as [r0 g1]. pose proof (write0_fr hk _ _ _ _ _ E1) as W. cbn [snd] in W. subst g1.
      cbv beta iota in H. destruct (r0 <? 0).
      * rinv H. frs.
      * unfold in_adv in H. cbv beta iota zeta in H.
        eapply fr_trans; [| exact (IH _ _ _ _ _ H)]. frs.
Qed.

Lemma wr_out_fr : forall {G : Type} (hk : ZHooksS.gzhooks G) fuel g s r s',
  wr_out hk fuel g s = MRet (r, s') -> gz_frame g (snd r).
Proof.
  intros G hk fuel. induction fuel as [|f IH]; intros g s r s' H; cbn [wr_out] in H.
  - rinv H. apply fr_refl.
  - cbv zeta in H. destruct (gz_next g <? ptr_off (gz_next_out g)).
    + sinv H rg s1 E1. destruct rg as [r0 g1]. pose proof (write0_fr hk _ _ _ _ _ E1) as W. cbn [snd] in W. subst g1.
      cbv beta iota in H. destruct (r0 <? 0).
      * rinv H. frs.
      * eapply fr_trans; [| exact (IH _ _ _ _ H)]. frs.
    + rinv H. apply fr_refl.
Qed.

Lemma wro_fr : forall {G : Type} (hk : ZHooksS.gzhooks G) (b : bool) n g s a s1,
  (if b then wr_out hk n g else ZIface.sret (true, g)) s = MRet (a, s1) -> gz_frame g (snd a).
Proof. intros G hk b n g s a s1 H. destruct b; [exact (wr_out_fr hk _ _ _ _ _ H) | rinv H; apply fr_refl]. Qed.

Lemma defl_step_fr : forall g ext fl g' e rc m, defl_step g ext fl = (g', e, rc, m) -> gz_frame g g'.
Proof.
  intros g ext fl g' e rc m H. unfold defl_step in H. destruct (gz_strm g) as [|z ds|z st].
  2: { match type of H with context [DeflateGz.deflate_gm ?a ?b ?c ?d] =>
         destruct (DeflateGz.deflate_gm a b c d) as [ds' zr] end.
       unfold in_adv in H. cbv beta iota zeta in H. injection H as <- _ _ _. frs. }
  all: injection H as <- _ _ _; apply fr_refl.
Qed.

Lemma ao_fr : forall g,
  gz_frame g (if gz_avail_out g =? 0 then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g) g)) else g).
Proof. intros g. destruct (gz_avail_out g =? 0); [frs | apply fr_refl]. Qed.

Lemma dloop_fr : forall {G : Type} (hk : ZHooksS.gzhooks G) fuel g ext flush ret s r s',
  dloop hk fuel g ext flush ret s = MRet (r, s') -> gz_frame g (snd (fst r)).
Proof.
  intros G hk fuel. induction fuel as [|f IH]; intros g ext flush ret s r s' H; cbn [dloop] in H.
  - rinv H. apply fr_refl.
  - cbv zeta in H. sinv H og s1 E1. pose proof (wro_fr hk _ _ _ _ _ _ E1) as F1.
    destruct og as [ok g1]. cbn [snd] in F1. cbv beta iota in H.
    destruct ok; cbn [negb] in H.
    + pose proof (ao_fr g1) as F2.
      match type of H with context [defl_step ?x ext flush] =>
        destruct (defl_step x ext flush) as [[[g3 e3] rc] md] eqn:ED end.
      pose proof (defl_step_fr _ _ _ _ _ _ _ ED) as F3. cbv beta iota in H.
      destruct (rc =? ZW_STREAM_ERROR); [rinv H; exact (fr_trans _ _ _ F1 (fr_trans _ _ _ F2 F3))|].
      destruct (md =? 0); [rinv H; exact (fr_trans _ _ _ F1 (fr_trans _ _ _ F2 F3))|].
      exact (fr_trans _ _ _ F1 (fr_trans _ _ _ F2 (fr_trans _ _ _ F3 (IH _ _ _ _ _ _ _ H)))).
    + rinv H. exact F1.
Qed.

Lemma reset_strm_fr : forall g, gz_frame g (reset_strm g).
Proof.
  intros g. unfold reset_strm. destruct (gz_strm g) as [|z ds|z st]; [apply fr_refl| |apply fr_refl].
  destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr]. frs.
Qed.

 
Theorem gz_error_h_frame : forall {G : Type} (hk : ZHooksS.gzhooks G), gzerr_frame (GzErrorS.gz_error_h hk).
Proof.
  intros G hk g err msg s g' s' H. unfold GzErrorS.gz_error_h in H. sinv H u s1 E1.
  assert (EM : forall msg' alloc, gz_frame g (gz_error_m g err msg' alloc)).
  { intros msg' alloc. destruct (GzErrorRun.gz_error_m_errmsg g err msg' alloc) as (e & m & EQ & _). rewrite EQ. frs. }
  destruct msg as [t|].
  - destruct (err =? Z_MEM_ERROR).
    + rinv H. apply EM.
    + sinv H ra s2 E2. rinv H. apply EM.
  - rinv H. apply EM.
Qed.

Lemma werr_fr : forall {G : Type} (hk : ZHooksS.gzhooks G) gzerr strerr g s g' s', gzerr_frame gzerr ->
  werr hk gzerr strerr g s = MRet (g', s') -> gz_frame g g'.
Proof.
  intros G hk gzerr strerr g s g' s' GE H. unfold werr in H. sinv H e s1 E1.
  eapply fr_trans; [| exact (GE _ _ _ _ _ _ H)]. destruct (e =? EAGAIN_W); [frs | apply fr_refl].
Qed.

Lemma gz_init_fr : forall {G : Type} (hk : ZHooksS.gzhooks G) gzerr g s r s', gzerr_frame gzerr ->
  gz_init_m hk gzerr g s = MRet (r, s') -> gz_frame g (snd r).
Proof.
  intros G hk gzerr g s r s' GE H. unfold gz_init_m in H. cbv zeta in H. sinv H ri s1 E1.
  destruct ri as [[bi fi]|].
  - cbv beta iota zeta in H. destruct (negb (gz_direct g =? 0)).
    + rinv H. frs.
    + sinv H ro s2 E2. destruct ro as [[bo fo]|].
      * cbv beta iota zeta in H. sinv H rd s3 E3. destruct rd as [od zr]. cbv beta iota in H.
        destruct od as [ds|].
        -- destruct (zr_rc zr =? Z_OK).
           ++ rinv H. frs.
           ++ sinv H u1 s4 E4. sinv H u2 s5 E5. sinv H g1 s6 E6. rinv H. exact (GE _ _ _ _ _ _ E6).
        -- sinv H u1 s4 E4. sinv H u2 s5 E5. sinv H g1 s6 E6. rinv H. exact (GE _ _ _ _ _ _ E6).
      * cbv beta iota in H. sinv H u1 s3 E3. sinv H g1 s4 E4. rinv H. exact (GE _ _ _ _ _ _ E4).
  - cbv beta iota in H. sinv H g1 s2 E2. rinv H. exact (GE _ _ _ _ _ _ E2).
Qed.

Lemma tail_fr : forall {G : Type} (hk : ZHooksS.gzhooks G) gzerr strerr g ext flush s r s', gzerr_frame gzerr ->
  gz_comp_tail hk gzerr strerr g ext flush s = MRet (r, s') -> gz_frame g (snd (fst r)).
Proof.
  intros G hk gzerr strerr g ext flush s r s' GE H. unfold gz_comp_tail in H.
  destruct (negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (flush =? ZW_NO_FLUSH)).
  { rinv H. apply fr_refl. }
  cbv zeta in H.
  assert (F0 : gz_frame g (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g))).
  { destruct (gz_reset g =? 0); [apply fr_refl|]. eapply fr_trans; [apply reset_strm_fr | frs]. }
  revert F0 H. generalize (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)). intros g0 F0 H.
  sinv H cg s1 E1. pose proof (dloop_fr hk _ _ _ _ _ _ _ _ E1) as F1.
  destruct cg as [[co g1] e1]. cbn [fst snd] in F1. cbv beta iota in H.
  destruct co as [|rt|].
  - rinv H. eapply fr_trans; [exact (fr_trans _ _ _ F0 F1)|]. destruct (flush =? ZW_FINISH); [frs | apply fr_refl].
  - sinv H e s2 E2. cbv zeta in H. sinv H g2 s3 E3. rinv H.
    eapply fr_trans; [exact (fr_trans _ _ _ F0 F1)|]. eapply fr_trans; [| exact (GE _ _ _ _ _ _ E3)].
    destruct (e =? EAGAIN_W); destruct (flush =? ZW_FINISH); try destruct (rt =? ZW_STREAM_END); frs.
  - sinv H g2 s2 E2. rinv H. exact (fr_trans _ _ _ F0 (fr_trans _ _ _ F1 (GE _ _ _ _ _ _ E2))).
Qed.

 
 

Theorem gz_comp_x_frame : forall {G : Type} (hk : ZHooksS.gzhooks G) gzerr strerr g ext flush s r s',
  gzerr_frame gzerr ->
  gz_comp_x hk gzerr strerr g ext flush s = MRet (r, s') -> gz_frame g (snd (fst r)).
Proof.
  intros G hk gzerr strerr g ext flush s r s' GE H. unfold gz_comp_x in H. sinv H rg s1 E1.
  assert (F1 : gz_frame g (snd rg)).
  { destruct (gz_size g =? 0); [exact (gz_init_fr hk gzerr g _ _ _ GE E1) | rinv E1; apply fr_refl]. }
  destruct rg as [r0 g1]. cbn [snd] in F1. cbv beta iota in H.
  destruct (r0 =? -1); [rinv H; exact F1|].
  destruct (negb (gz_direct g1 =? 0)).
  - sinv H og s2 E2. pose proof (wr_direct_fr hk _ _ _ _ _ _ E2) as F2. destruct og as [[ok g2] e2].
    cbn [fst snd] in F2. cbv beta iota in H. destruct ok.
    + rinv H. exact (fr_trans _ _ _ F1 F2).
    + sinv H g3 s3 E3. rinv H. exact (fr_trans _ _ _ F1 (fr_trans _ _ _ F2 (werr_fr hk gzerr strerr _ _ _ _ GE E3))).
  - destruct (gz_finish g1 =? 0).
    + exact (fr_trans _ _ _ F1 (tail_fr hk gzerr strerr _ _ _ _ _ _ GE H)).
    + cbv zeta in H. destruct ((gz_avail_in (gz_set_finish 0 g1) =? 0) && (flush =? ZW_FINISH)).
      * eapply fr_trans; [exact F1|]. eapply fr_trans; [| exact (tail_fr hk gzerr strerr _ _ _ _ _ _ GE H)]. frs.
      * sinv H rf s2 E2. pose proof (tail_fr hk gzerr strerr _ _ _ _ _ _ GE E2) as F2.
        destruct rf as [[r1 g3] e3]. cbn [fst snd] in F2. cbv beta iota zeta in H.
        assert (F3 : gz_frame g g3) by (eapply fr_trans; [exact F1|]; eapply fr_trans; [| exact F2]; frs).
        destruct (r1 =? -1).
        -- rinv H. eapply fr_trans; [exact F3 | frs].
        -- eapply fr_trans; [exact F3|]. eapply fr_trans; [| exact (tail_fr hk gzerr strerr _ _ _ _ _ _ GE H)]. frs.
Qed.

Corollary gz_comp_x_frame_h : forall {G : Type} (hk : ZHooksS.gzhooks G) strerr g ext flush s r s',
  gz_comp_x hk (GzErrorS.gz_error_h hk) strerr g ext flush s = MRet (r, s') -> gz_frame g (snd (fst r)).
Proof.
  intros G hk strerr g ext flush s r s' H. exact (gz_comp_x_frame hk _ strerr g ext flush s r s' (gz_error_h_frame hk) H).
Qed.

Corollary gz_comp_m_frame_h : forall {G : Type} (hk : ZHooksS.gzhooks G) strerr g flush s r s',
  gz_comp_m hk (GzErrorS.gz_error_h hk) strerr g flush s = MRet (r, s') -> gz_frame g (snd r).
Proof.
  intros G hk strerr g flush s r s' H. unfold gz_comp_m in H. sinv H rg s1 E1.
  destruct rg as [[r0 g1] e1]. cbv beta iota in H. rinv H. exact (gz_comp_x_frame_h hk strerr g [] flush s _ s1 E1).
Qed.
