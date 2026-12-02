(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState GzHeader DeflateGz Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzBytesS GzBytesW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState Inflate InflateSync InflateHead ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS GzErrorS StrError GzWrite_m GzSetparamsM GzRdOpsM GzqS GzReadM.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation UB := (fun c : Z => 0 <= c < 256).
#[local] Abbreviation CB := (fun c : Z => 0 < c < 256).

 
 

Lemma sm_post_bindQ : forall {St A B} (Q : B -> Prop) (P : A -> Prop) (m : ZIface.SM St B) (f : B -> ZIface.SM St A),
  sm_post Q m -> (forall b, Q b -> sm_post P (f b)) -> sm_post P (ZIface.sbind m f).
Proof.
  intros St A B Q P m f Hm Hf s a s' E. unfold ZIface.sbind in E.
  destruct (m s) as [[b s1]| bs k| c| k] eqn:Em; cbn in E; try discriminate.
  exact (Hf b (Hm s b s1 Em) s1 a s' E).
Qed.

Lemma sm_post_mono : forall {St A} (P P' : A -> Prop) (m : ZIface.SM St A),
  sm_post P m -> (forall a, P a -> P' a) -> sm_post P' m.
Proof. intros St A P P' m H HP s a s' E. exact (HP a (H s a s' E)). Qed.

 
 

Lemma ub_app : forall l1 l2, Forall UB l1 -> Forall UB l2 -> Forall UB (l1 ++ l2).
Proof. intros l1 l2 H1 H2. apply Forall_app. split; assumption. Qed.

Lemma ub_splice : forall l off src, Forall UB l -> Forall UB src -> Forall UB (GzWrite_m.splice l off src).
Proof.
  intros l off src Hl Hs. unfold GzWrite_m.splice, GzWrite_m.zfirst, GzWrite_m.zskip.
  apply (gbo_Forall_app UB); [apply (gbo_Forall_firstn UB); exact Hl|].
  apply (gbo_Forall_app UB); [exact Hs| apply (gbo_Forall_skipn UB); exact Hl].
Qed.

Lemma ub_buf_bytes : forall o, buf_bytes_ok o -> Forall UB (GzWrite_m.buf_bytes o).
Proof. intros [[b s]|] H; cbn in *; [exact H| constructor]. Qed.

Lemma ok_buf_set : forall o s, Forall UB s -> buf_bytes_ok (GzWrite_m.buf_set o s).
Proof. intros [[b s0]|] s H; cbn; [exact H| exact Logic.I]. Qed.

Lemma ub_fresh : forall f n, Forall UB (GzWrite_m.fresh_bytes f n).
Proof.
  intros f n. unfold GzWrite_m.fresh_bytes. apply Forall_forall. intros x Hx.
  apply in_map_iff in Hx as (i & <- & _). unfold ZIface.init_u8.
  pose proof (ZIface.wrap8_range (f (0 + Z.of_nat i))) as R. change (2 ^ 8) with 256 in R. exact R.
Qed.

Lemma ub_repeat0 : forall n, Forall UB (repeat 0 n).
Proof. intros n. apply (gbo_Forall_repeat UB). lia. Qed.

Lemma cb_MSG_OOM : Forall CB GzWrite_m.MSG_OOM.
Proof. unfold GzWrite_m.MSG_OOM. repeat constructor; lia. Qed.
Lemma cb_MSG_CORRUPT : Forall CB GzWrite_m.MSG_CORRUPT.
Proof. unfold GzWrite_m.MSG_CORRUPT. repeat constructor; lia. Qed.
Lemma cb_MSG_INTLEN : Forall CB GzWrite_m.MSG_INTLEN.
Proof. unfold GzWrite_m.MSG_INTLEN. repeat constructor; lia. Qed.

 
Lemma gbo_in_adv : forall g ext k, gz_bytes_ok g -> gz_bytes_ok (fst (GzWrite_m.in_adv g ext k)).
Proof.
  intros g ext k H. unfold GzWrite_m.in_adv. cbn [fst].
  apply gz_bytes_ok_set_avail_in. apply gz_bytes_ok_set_next_in. exact H.
Qed.

Lemma gbo_reset_strm : forall g, gz_bytes_ok g -> gz_bytes_ok (GzWrite_m.reset_strm g).
Proof.
  intros g H. unfold GzWrite_m.reset_strm. destruct (gz_strm g) as [|z ds|z st]; try exact H.
  destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr]. apply gz_bytes_ok_set_strm. exact H.
Qed.

 
 

Definition PM (g : gzst) : Prop := Forall CB (gz_path g) /\ msg_bytes_ok (gz_msg g).

Lemma pm_eq : forall g g', gz_path g' = gz_path g -> gz_msg g' = gz_msg g -> PM g -> PM g'.
Proof. intros g g' Hp Hm [H1 H2]. unfold PM. rewrite Hp, Hm. exact (conj H1 H2). Qed.

Ltac pmk H := refine (pm_eq _ _ _ _ H); reflexivity.

Lemma pm_of_bytes : forall g, gz_bytes_ok g -> PM g.
Proof. intros g H. rewrite gz_bytes_ok_iff in H. destruct H as (H1 & H2 & _ & _). exact (conj H1 H2). Qed.

 
Lemma gz_bytes_ok_of_wok : forall g, GzWrite_m.gz_wok g -> PM g -> gz_bytes_ok g.
Proof.
  intros g W [HP HM]. rewrite gz_bytes_ok_iff. split; [exact HP|]. split; [exact HM|].
  destruct W as (_ & _ & _ & HD & _ & _ & _ & _ & H0 & H1).
  destruct (Z.eq_dec (gz_size g) 0) as [E|E].
  - destruct (H0 E) as (Ei & Eo & _). rewrite Ei, Eo. split; exact Logic.I.
  - destruct (H1 E) as (_ & (b & bs & Ei & _ & Bi) & _ & Hd1 & Hd0). rewrite Ei. split; [exact Bi|].
    destruct HD as [D|D].
    + destruct (Hd0 D) as (b' & os & z & ds & q & Eo & _ & Bo & _). rewrite Eo. exact Bo.
    + destruct (Hd1 D) as (Eo & _). rewrite Eo. exact Logic.I.
Qed.

 
Lemma pm_error_m : forall g err msg alloc, PM g -> (forall s, msg = Some s -> Forall CB s) ->
  PM (gz_error_m g err msg alloc).
Proof.
  intros g err msg alloc [HP HM] HS. unfold gz_error_m.
  destruct msg as [s|].
  - destruct (err =? Z_MEM_ERROR).
    + split; [exact HP| exact Logic.I].
    + destruct alloc as [b|]; [| split; [exact HP| exact Logic.I]].
      split; [exact HP|]. cbn. apply (gbo_Forall_app CB); [exact HP|].
      constructor; [lia| constructor; [lia| exact (HS s eq_refl)]].
  - split; [exact HP| exact Logic.I].
Qed.

 
Lemma pm_gz_error_h : forall {G} (hk : ZHooksS.gzhooks G) g err msg, PM g -> (forall s, msg = Some s -> Forall CB s) ->
  sm_post PM (GzErrorS.gz_error_h hk g err msg).
Proof.
  intros G hk g err msg H HS. unfold GzErrorS.gz_error_h. apply sm_post_bind. intros _.
  destruct msg as [s|].
  - destruct (err =? Z_MEM_ERROR); [apply sm_post_ret; exact (pm_error_m g err (Some s) None H HS)|].
    apply sm_post_bind. intros r. apply sm_post_ret. exact (pm_error_m g err (Some s) _ H HS).
  - apply sm_post_ret. exact (pm_error_m g err None None H HS).
Qed.

 
Lemma cb_strerror : forall e, Forall CB (StrError.strerror_m e).
Proof.
  intros e. unfold StrError.strerror_m.
  assert (HB : forallb (fun s => forallb (fun c => (0 <? c) && (c <? 256)) (StrError.bytes_of_string s))
                 StrError.errmsg_strings = true) by (vm_compute; reflexivity).
  destruct (nth_in_or_default (Z.to_nat (StrError.strerror_idx e)) StrError.errmsg_strings String.EmptyString) as [Hin|Heq].
  - rewrite forallb_forall in HB. specialize (HB _ Hin). rewrite forallb_forall in HB.
    apply Forall_forall. intros c Hc. specialize (HB c Hc). apply andb_prop in HB as [H1 H2].
    apply Z.ltb_lt in H1, H2. lia.
  - rewrite Heq. constructor.
Qed.

 
Lemma pm_in_adv : forall g ext k, PM g -> PM (fst (GzWrite_m.in_adv g ext k)).
Proof. intros g ext k H. pmk H. Qed.

Lemma pm_reset_strm : forall g, PM g -> PM (GzWrite_m.reset_strm g).
Proof.
  intros g H. unfold GzWrite_m.reset_strm. destruct (gz_strm g) as [|z ds|z st]; try exact H.
  destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr]. pmk H.
Qed.

Lemma pm_defl_step : forall g ext flush, PM g -> PM (fst (fst (fst (GzWrite_m.defl_step g ext flush)))).
Proof.
  intros g ext flush H. unfold GzWrite_m.defl_step.
  destruct (gz_strm g) as [|z ds|z st]; cbn [fst]; try exact H.
  destruct (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (GzWrite_m.in_src g ext) (gz_avail_out g) z) flush)
    as [ds' zr]. pmk H.
Qed.

Lemma pm_params_step : forall g level strategy, PM g -> PM (GzSetparamsM.params_step g level strategy).
Proof.
  intros g level strategy H. unfold GzSetparamsM.params_step.
  destruct (gz_strm g) as [|z ds|z st]; try exact H.
  destruct (DeflateGz.deflateParams_pm GzHeader.gz_header_zero ds (mkZCall (GzWrite_m.in_src g []) (gz_avail_out g) z)
              level strategy) as [ds' zr]. pmk H.
Qed.

Section W.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.
  Variable gzerr_m : gzst -> Z -> option (list Z) -> ZIface.SM G gzst.
  Variable strerror_m : Z -> list Z.

  Hypothesis HERR : forall g e msg, PM g -> (forall s, msg = Some s -> Forall CB s) -> sm_post PM (gzerr_m g e msg).
  Hypothesis HSTR : forall e, Forall CB (strerror_m e).

  Lemma pm_write0 : forall g bs, PM g -> sm_post (fun r => PM (snd r)) (GzWrite_m.write0 hk g bs).
  Proof.
    intros g bs H. unfold GzWrite_m.write0. apply sm_post_bind. intros _. apply sm_post_bind. intros r.
    apply sm_post_ret. pmk H.
  Qed.

  Lemma pm_wr_out : forall fuel g, PM g -> sm_post (fun r => PM (snd r)) (GzWrite_m.wr_out hk fuel g).
  Proof.
    induction fuel as [|f IH]; intros g H; cbn [GzWrite_m.wr_out]; [apply sm_post_ret; exact H|]. cbv zeta.
    destruct (gz_next g <? GzWrite_m.ptr_off (gz_next_out g)); [| apply sm_post_ret; exact H].
    eapply sm_post_bindQ; [apply pm_write0; exact H|]. intros [r g1] H1. cbn [snd] in H1.
    destruct (r <? 0); [apply sm_post_ret; exact H1|]. apply IH. pmk H1.
  Qed.

  Lemma pm_wr_direct : forall fuel g ext, PM g -> sm_post (fun r => PM (snd (fst r))) (GzWrite_m.wr_direct hk fuel g ext).
  Proof.
    induction fuel as [|f IH]; intros g ext H; cbn [GzWrite_m.wr_direct]; [apply sm_post_ret; exact H|].
    destruct (gz_avail_in g =? 0); [apply sm_post_ret; exact H|].
    eapply sm_post_bindQ; [apply pm_write0; exact H|]. intros [r g1] H1. cbn [snd] in H1.
    destruct (r <? 0); [apply sm_post_ret; exact H1|].
    pose proof (pm_in_adv g1 ext r H1) as H2. destruct (GzWrite_m.in_adv g1 ext r) as [g2 ext2]. cbn [fst] in H2.
    apply IH. exact H2.
  Qed.

  Lemma pm_dloop : forall fuel g ext flush ret, PM g ->
    sm_post (fun r => PM (snd (fst r))) (GzWrite_m.dloop hk fuel g ext flush ret).
  Proof.
    induction fuel as [|f IH]; intros g ext flush ret H; cbn [GzWrite_m.dloop]; [apply sm_post_ret; exact H|].
    cbv zeta.
    eapply sm_post_bindQ with (Q := fun r => PM (snd r)).
    { destruct (_ || _); [apply pm_wr_out; exact H| apply sm_post_ret; exact H]. }
    intros [ok g1] H1. cbn [snd] in H1. destruct (negb ok); [apply sm_post_ret; exact H1|].
    set (g2 := if gz_avail_out g1 =? 0
               then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g1) g1)) else g1).
    assert (H2 : PM g2) by (subst g2; destruct (gz_avail_out g1 =? 0); [pmk H1| exact H1]).
    pose proof (pm_defl_step g2 ext flush H2) as H3.
    destruct (GzWrite_m.defl_step g2 ext flush) as [[[g3 ext3] rc] made]. cbn [fst] in H3.
    destruct (rc =? GzWrite_m.ZW_STREAM_ERROR); [apply sm_post_ret; exact H3|].
    destruct (made =? 0); [apply sm_post_ret; exact H3|]. apply IH. exact H3.
  Qed.

  Lemma pm_werr : forall g, PM g -> sm_post PM (GzWrite_m.werr hk gzerr_m strerror_m g).
  Proof.
    intros g H. unfold GzWrite_m.werr. apply sm_post_bind. intros e. apply HERR.
    - destruct (e =? GzWrite_m.EAGAIN_W); [pmk H| exact H].
    - intros s E. injection E as <-. apply HSTR.
  Qed.

  Lemma pm_gz_init_m : forall g, PM g -> sm_post (fun r => PM (snd r)) (GzWrite_m.gz_init_m hk gzerr_m g).
  Proof.
    intros g H. unfold GzWrite_m.gz_init_m. cbv zeta.
    assert (HE : sm_post (fun r : Z * gzst => PM (snd r))
                   (ZIface.sbind (gzerr_m g Z_MEM_ERROR (Some GzWrite_m.MSG_OOM)) (fun g1 => ZIface.sret (-1, g1)))).
    { eapply sm_post_bindQ; [apply HERR; [exact H| intros s E; injection E as <-; exact cb_MSG_OOM]|].
      intros g1 H1. apply sm_post_ret. exact H1. }
    apply sm_post_bind. intros [[bi fi]|]; [| exact HE].
    destruct (negb (gz_direct g =? 0)); [apply sm_post_ret; pmk H|].
    apply sm_post_bind. intros [[bo fo]|].
    - apply sm_post_bind. intros [od zr]. destruct od as [ds|].
      + destruct (zr_rc zr =? Z_OK); [apply sm_post_ret; pmk H|].
        apply sm_post_bind. intros _. apply sm_post_bind. intros _. exact HE.
      + apply sm_post_bind. intros _. apply sm_post_bind. intros _. exact HE.
    - apply sm_post_bind. intros _. exact HE.
  Qed.

  Lemma pm_gz_comp_tail : forall g ext flush, PM g ->
    sm_post (fun r => PM (snd (fst r))) (GzWrite_m.gz_comp_tail hk gzerr_m strerror_m g ext flush).
  Proof.
    intros g ext flush H. unfold GzWrite_m.gz_comp_tail.
    destruct (_ && _ && _); [apply sm_post_ret; exact H|]. cbv zeta.
    set (g0 := if gz_reset g =? 0 then g else gz_set_reset 0 (GzWrite_m.reset_strm g)).
    assert (H0 : PM g0).
    { subst g0. destruct (gz_reset g =? 0); [exact H|]. pose proof (pm_reset_strm g H) as HR. pmk HR. }
    eapply sm_post_bindQ; [apply pm_dloop; exact H0|]. intros [[co g1] ext1] H1. cbn [snd fst] in H1.
    destruct co as [|ret|].
    - apply sm_post_ret. cbn. destruct (flush =? GzWrite_m.ZW_FINISH); [pmk H1| exact H1].
    - apply sm_post_bind. intros e. cbv zeta.
      eapply sm_post_bindQ; [apply HERR|].
      + destruct (flush =? GzWrite_m.ZW_FINISH); [destruct (ret =? GzWrite_m.ZW_STREAM_END)|];
          (destruct (e =? GzWrite_m.EAGAIN_W); [pmk H1| pmk H1]).
      + intros s E. injection E as <-. apply HSTR.
      + intros g2 H2. apply sm_post_ret. exact H2.
    - eapply sm_post_bindQ; [apply HERR; [exact H1| intros s E; injection E as <-; exact cb_MSG_CORRUPT]|].
      intros g2 H2. apply sm_post_ret. exact H2.
  Qed.

  Lemma pm_gz_comp_x : forall g ext flush, PM g ->
    sm_post (fun r => PM (snd (fst r))) (GzWrite_m.gz_comp_x hk gzerr_m strerror_m g ext flush).
  Proof.
    intros g ext flush H. unfold GzWrite_m.gz_comp_x.
    eapply sm_post_bindQ with (Q := fun r => PM (snd r)).
    { destruct (gz_size g =? 0); [apply pm_gz_init_m; exact H| apply sm_post_ret; exact H]. }
    intros [r0 g1] H1. cbn [snd] in H1.
    destruct (r0 =? -1); [apply sm_post_ret; exact H1|].
    destruct (negb (gz_direct g1 =? 0)).
    - eapply sm_post_bindQ; [apply pm_wr_direct; exact H1|]. intros [[ok g2] ext2] H2. cbn [snd fst] in H2.
      destruct ok; [apply sm_post_ret; exact H2|].
      eapply sm_post_bindQ; [apply pm_werr; exact H2|]. intros g3 H3. apply sm_post_ret. exact H3.
    - destruct (gz_finish g1 =? 0); [apply pm_gz_comp_tail; exact H1|]. cbv zeta.
      assert (H1' : PM (gz_set_finish 0 g1)) by pmk H1.
      destruct (_ && _); [apply pm_gz_comp_tail; exact H1'|].
      eapply sm_post_bindQ; [apply pm_gz_comp_tail; pmk H1'|].
      intros [[r1 g2] ext2] H2. cbn [snd fst] in H2. cbv zeta.
      destruct (r1 =? -1); [apply sm_post_ret; cbn; pmk H2|].
      apply pm_gz_comp_tail. pmk H2.
  Qed.

  Lemma pm_gz_comp_m : forall g flush, PM g ->
    sm_post (fun r => PM (snd r)) (GzWrite_m.gz_comp_m hk gzerr_m strerror_m g flush).
  Proof.
    intros g flush H. unfold GzWrite_m.gz_comp_m.
    eapply sm_post_bindQ; [apply pm_gz_comp_x; exact H|]. intros [[r g1] ext1] H1. apply sm_post_ret. exact H1.
  Qed.

  Lemma pm_zero_loop : forall fuel first g, PM g ->
    sm_post (fun r => PM (snd r)) (GzWrite_m.zero_loop hk gzerr_m strerror_m fuel first g).
  Proof.
    induction fuel as [|f IH]; intros first g H; cbn [GzWrite_m.zero_loop]; [apply sm_post_ret; exact H|]. cbv zeta.
    set (n := if gz_skip g <? gz_size g then gz_skip g else gz_size g).
    set (g0 := if first then gz_set_in (GzWrite_m.buf_set (gz_in g) (GzWrite_m.splice (GzWrite_m.buf_bytes (gz_in g)) 0
                                                         (repeat 0 (Z.to_nat n)))) g else g).
    assert (H0 : PM g0) by (subst g0; destruct first; [pmk H| exact H]).
    eapply sm_post_bindQ; [apply pm_gz_comp_m; pmk H0|].
    intros [r g1] H1. cbn [snd] in H1. cbv zeta.
    assert (H2 : forall k, PM (gz_set_skip (gz_skip g1 - k) (gz_set_pos (SysState.s64 (gz_pos g1 + k)) g1)))
      by (intros k; pmk H1).
    destruct (r =? -1); [apply sm_post_ret; cbn [snd]; pmk (H2 (n - gz_avail_in g1))|].
    destruct (_ =? 0); [apply sm_post_ret; apply H2| apply IH; apply H2].
  Qed.

  Lemma pm_gz_zero_m : forall g, PM g -> sm_post (fun r => PM (snd r)) (GzWrite_m.gz_zero_m hk gzerr_m strerror_m g).
  Proof.
    intros g H. unfold GzWrite_m.gz_zero_m.
    eapply sm_post_bindQ with (Q := fun r => PM (snd r)).
    { destruct (gz_size g =? 0); [apply pm_gz_init_m; exact H| apply sm_post_ret; exact H]. }
    intros [r0 g1] H1. cbn [snd] in H1. destruct (r0 =? -1); [apply sm_post_ret; exact H1|].
    eapply sm_post_bindQ with (Q := fun r => PM (snd r)).
    { destruct (gz_avail_in g1 =? 0); [apply sm_post_ret; exact H1| apply pm_gz_comp_m; exact H1]. }
    intros [r1 g2] H2. cbn [snd] in H2. destruct (r1 =? -1); [apply sm_post_ret; exact H2|].
    apply pm_zero_loop. exact H2.
  Qed.

   
  Lemma pm_wbuf_loop : forall fuel g src len put, PM g ->
    sm_post (fun r => PM (snd r)) (GzWrite_m.wbuf_loop hk gzerr_m strerror_m fuel g src len put).
  Proof.
    induction fuel as [|f IH]; intros g src len put H; cbn [GzWrite_m.wbuf_loop]; [apply sm_post_ret; exact H|].
    cbv zeta.
    set (g0 := if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g).
    assert (H0 : PM g0) by (subst g0; destruct (gz_avail_in g =? 0); [pmk H| exact H]).
    set (hv := GzWrite_m.ptr_off (gz_next_in g0) + gz_avail_in g0).
    set (cp := Z.min ((gz_size g0 - hv) mod (GzWrite_m.UINT_MAX + 1)) len).
    assert (H2 : PM (gz_set_pos (SysState.s64 (gz_pos g0 + cp)) (gz_set_avail_in (gz_avail_in g0 + cp)
               (gz_set_in (GzWrite_m.buf_set (gz_in g0) (GzWrite_m.splice (GzWrite_m.buf_bytes (gz_in g0)) hv
                                                       (GzWrite_m.zfirst cp src))) g0)))) by pmk H0.
    destruct (len - cp =? 0); [apply sm_post_ret; exact H2|].
    eapply sm_post_bindQ; [apply pm_gz_comp_m; exact H2|]. intros [r g3] H3. cbn [snd] in H3.
    destruct (r =? -1); [apply sm_post_ret; exact H3|]. apply IH. exact H3.
  Qed.

  Lemma pm_wdir_loop : forall fuel g src len put, PM g ->
    sm_post (fun r => PM (snd r)) (GzWrite_m.wdir_loop hk gzerr_m strerror_m fuel g src len put).
  Proof.
    induction fuel as [|f IH]; intros g src len put H; cbn [GzWrite_m.wdir_loop]; [apply sm_post_ret; pmk H|]. cbv zeta.
    eapply sm_post_bindQ; [apply pm_gz_comp_x; pmk H|].
    intros [[r g1] src1] H1. cbn [snd fst] in H1. cbv zeta.
    assert (H2 : forall k, PM (gz_set_pos (SysState.s64 (gz_pos g1 + k)) g1)) by (intros k; pmk H1).
    destruct (r =? -1); [apply sm_post_ret; cbn [snd]; pmk H1|].
    destruct (_ =? 0); [apply sm_post_ret; cbn [snd]; pmk H1| apply IH; apply H2].
  Qed.

  Lemma pm_gz_write_m : forall g a src len, PM g ->
    sm_post (fun r => PM (snd r)) (GzWrite_m.gz_write_m hk gzerr_m strerror_m g a src len).
  Proof.
    intros g a src len H. unfold GzWrite_m.gz_write_m.
    destruct (len =? 0); [apply sm_post_ret; exact H|].
    eapply sm_post_bindQ with (Q := fun r => PM (snd r)).
    { destruct (gz_size g =? 0); [apply pm_gz_init_m; exact H| apply sm_post_ret; exact H]. }
    intros [r0 g1] H1. cbn [snd] in H1. destruct (r0 =? -1); [apply sm_post_ret; exact H1|].
    eapply sm_post_bindQ with (Q := fun r => PM (snd r)).
    { destruct (gz_skip g1 =? 0); [apply sm_post_ret; exact H1| apply pm_gz_zero_m; exact H1]. }
    intros [r1 g2] H2. cbn [snd] in H2. destruct (r1 =? -1); [apply sm_post_ret; exact H2|].
    destruct (len <? gz_size g2); [apply pm_wbuf_loop; exact H2|].
    eapply sm_post_bindQ with (Q := fun r => PM (snd r)).
    { destruct (gz_avail_in g2 =? 0); [apply sm_post_ret; exact H2| apply pm_gz_comp_m; exact H2]. }
    intros [r2 g3] H3. cbn [snd] in H3. destruct (r2 =? -1); [apply sm_post_ret; exact H3|].
    apply pm_wdir_loop. pmk H3.
  Qed.

  Lemma pm_gzwrite_m : forall g a src len, PM g ->
    sm_post (fun r => PM (snd r)) (GzWrite_m.gzwrite_m hk gzerr_m strerror_m g a src len).
  Proof.
    intros g a src len H. unfold GzWrite_m.gzwrite_m.
    destruct (_ || _); [apply sm_post_ret; exact H|].
    eapply sm_post_bindQ; [apply HERR; [exact H| intros s E; discriminate]|]. intros g1 H1.
    destruct (2147483648 <=? len).
    - eapply sm_post_bindQ; [apply HERR; [exact H1| intros s E; injection E as <-; exact cb_MSG_INTLEN]|].
      intros g2 H2. apply sm_post_ret. exact H2.
    - apply pm_gz_write_m. exact H1.
  Qed.

  Lemma pm_gzsetparams_m : forall g level strategy, PM g ->
    sm_post (fun r => PM (snd r)) (GzSetparamsM.gzsetparams_m hk gzerr_m strerror_m g level strategy).
  Proof.
    intros g level strategy H. unfold GzSetparamsM.gzsetparams_m.
    destruct (_ || _ || _); [apply sm_post_ret; exact H|].
    eapply sm_post_bindQ; [apply HERR; [exact H| intros s E; discriminate]|]. intros g1 H1.
    destruct (_ && _); [apply sm_post_ret; exact H1|].
    eapply sm_post_bindQ with (Q := fun r => PM (snd r)).
    { destruct (gz_skip g1 =? 0); [apply sm_post_ret; exact H1| apply pm_gz_zero_m; exact H1]. }
    intros [r1 g2] H2. cbn [snd] in H2. destruct (r1 =? -1); [apply sm_post_ret; exact H2|].
    eapply sm_post_bindQ with (Q := fun r => PM (snd r)).
    { destruct (gz_size g2 =? 0); [apply sm_post_ret; exact H2|].
      destruct (gz_avail_in g2 =? 0); [apply sm_post_ret; apply pm_params_step; exact H2|].
      eapply sm_post_bindQ; [apply pm_gz_comp_m; exact H2|]. intros [r2 g3] H3. cbn [snd] in H3.
      apply sm_post_ret. cbn [snd]. destruct (r2 =? -1); [exact H3| apply pm_params_step; exact H3]. }
    intros [r2 g3] H3. cbn [snd] in H3. destruct (r2 =? -1); [apply sm_post_ret; exact H3|].
    apply sm_post_ret. pmk H3.
  Qed.
End W.

 
 

Lemma gbo_gz_map_out : forall f g, gz_bytes_ok g -> (forall o, Forall UB o -> Forall UB (f o)) ->
  gz_bytes_ok (GzRdOpsM.gz_map_out f g).
Proof.
  intros f g H Hf. unfold GzRdOpsM.gz_map_out. apply gz_bytes_ok_set_out; [exact H|].
  pose proof (gz_bytes_ok_out g H) as Ho. destruct (gz_out g) as [[b o]|]; cbn in *; [exact (Hf o Ho)| exact Logic.I].
Qed.

 
Lemma gbo_gz_put_out : forall i c g, gz_bytes_ok g -> gz_bytes_ok (GzRdOpsM.gz_put_out i c g).
Proof.
  intros i c g H. unfold GzRdOpsM.gz_put_out. apply gbo_gz_map_out; [exact H|]. intros o Ho.
  apply (gbo_Forall_app UB); [apply (gbo_Forall_firstn UB); exact Ho|].
  apply (gbo_Forall_app UB); [| apply (gbo_Forall_skipn UB); exact Ho].
  constructor; [| constructor]. pose proof (Z.mod_pos_bound c 256 ltac:(lia)). lia.
Qed.

Lemma gbo_gz_take1 : forall g, gz_bytes_ok g -> gz_bytes_ok (GzRdOpsM.gz_take1 g).
Proof. intros g H. unfold GzRdOpsM.gz_take1. apply gz_bytes_ok_set_x. exact H. Qed.

Lemma gbo_gz_push_empty : forall c g, gz_bytes_ok g -> gz_bytes_ok (GzRdOpsM.gz_push_empty c g).
Proof.
  intros c g H. unfold GzRdOpsM.gz_push_empty. cbv zeta. apply gz_bytes_ok_set_past. apply gz_bytes_ok_set_x.
  apply gbo_gz_put_out. exact H.
Qed.

Lemma gbo_gz_push : forall c g, gz_bytes_ok g -> gz_bytes_ok (GzRdOpsM.gz_push c g).
Proof.
  intros c g H. unfold GzRdOpsM.gz_push. cbv zeta. apply gz_bytes_ok_set_past. apply gz_bytes_ok_set_x.
  apply gbo_gz_put_out. exact H.
Qed.

 
Lemma gbo_gz_slide : forall g, gz_bytes_ok g -> gz_bytes_ok (GzRdOpsM.gz_slide g).
Proof.
  intros g H. unfold GzRdOpsM.gz_slide. cbv zeta. apply gz_bytes_ok_set_x. apply gbo_gz_map_out; [exact H|].
  intros o Ho. apply (gbo_Forall_app UB); apply (gbo_Forall_firstn UB); exact Ho.
Qed.

 



Definition sm_postI {St A} (I : St -> Prop) (P : A -> Prop) (m : ZIface.SM St A) : Prop :=
  forall s a s', I s -> m s = Prog.MRet (a, s') -> P a /\ I s'.

Lemma sm_postI_ret : forall {St A} (I : St -> Prop) (P : A -> Prop) (a : A), P a -> sm_postI I P (ZIface.sret a).
Proof. intros St A I P a H s a' s' Hs E. unfold ZIface.sret in E. injection E as <- <-. split; assumption. Qed.

Lemma sm_postI_bindQ : forall {St A B} (I : St -> Prop) (Q : B -> Prop) (P : A -> Prop) (m : ZIface.SM St B)
    (f : B -> ZIface.SM St A),
  sm_postI I Q m -> (forall b, Q b -> sm_postI I P (f b)) -> sm_postI I P (ZIface.sbind m f).
Proof.
  intros St A B I Q P m f Hm Hf s a s' Hs E. unfold ZIface.sbind in E.
  destruct (m s) as [[b s1]| bs k| c| k] eqn:Em; cbn in E; try discriminate.
  destruct (Hm s b s1 Hs Em) as [HQ H1]. exact (Hf b HQ s1 a s' H1 E).
Qed.

Lemma sm_postI_mono : forall {St A} (I : St -> Prop) (P P' : A -> Prop) (m : ZIface.SM St A),
  sm_postI I P m -> (forall a, P a -> P' a) -> sm_postI I P' m.
Proof. intros St A I P P' m H HP s a s' Hs E. destruct (H s a s' Hs E) as [H1 H2]. exact (conj (HP a H1) H2). Qed.



Definition inlen_ok (o : option (N * list Z)) : Prop :=
  match o with Some (_, ii) => Z.of_nat (length ii) <= 65536 | None => True end.
Definition BND (g : gzst) : Prop := 0 <= gz_size g <= 65536 /\ 0 <= gz_want g <= 65536 /\ inlen_ok (gz_in g).
Definition SB (WB : ZIface.zstrm -> InflateState.inflate_state -> Prop) (g : gzst) : Prop :=
  (forall z st, gz_strm g = GzInf z st -> WB z st) /\ BND g.
Definition RB (WB : ZIface.zstrm -> InflateState.inflate_state -> Prop) (g : gzst) : Prop := gz_bytes_ok g /\ SB WB g.

Lemma sb_eq : forall WB g g', gz_strm g' = gz_strm g -> gz_size g' = gz_size g -> gz_want g' = gz_want g ->
  gz_in g' = gz_in g -> SB WB g -> SB WB g'.
Proof.
  intros WB g g' E Es Ew Ei [H B]. split.
  - intros z st E'. apply (H z st). rewrite <- E. exact E'.
  - unfold BND in *. rewrite Es, Ew, Ei. exact B.
Qed.

Ltac sbk H := refine (sb_eq _ _ _ _ _ _ _ H); reflexivity.

Lemma sb_set_strm_inf : forall WB g z st, WB z st -> SB WB g -> SB WB (gz_set_strm (GzInf z st) g).
Proof. intros WB g z st H [_ B]. split; [| exact B]. intros z' st' E. cbn in E. injection E as <- <-. exact H. Qed.

 
Lemma sb_set_in : forall WB v g, SB WB g -> inlen_ok v -> SB WB (gz_set_in v g).
Proof. intros WB v g [H (B1 & B2 & _)] Hv. split; [exact H| exact (conj B1 (conj B2 Hv))]. Qed.
Lemma sb_set_out : forall WB v g, SB WB g -> SB WB (gz_set_out v g). Proof. intros WB v g H. exact H. Qed.
Lemma sb_set_size : forall WB v g, SB WB g -> 0 <= v <= 65536 -> SB WB (gz_set_size v g).
Proof. intros WB v g [H (_ & B2 & B3)] Hv. split; [exact H| exact (conj Hv (conj B2 B3))]. Qed.
Lemma sb_set_next_in : forall WB v g, SB WB g -> SB WB (gz_set_next_in v g). Proof. intros WB v g H. exact H. Qed.
Lemma sb_set_avail_in : forall WB v g, SB WB g -> SB WB (gz_set_avail_in v g). Proof. intros WB v g H. exact H. Qed.

 
Lemma len_upd_at : forall l i v, length (GzReadM.upd_at l i v) = length l.
Proof. induction l as [|x l IH]; intros i v; [reflexivity|]. destruct i; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma len_write_at : forall bs l i, length (GzReadM.write_at l i bs) = length l.
Proof. induction bs as [|b bs IH]; intros l i; [reflexivity|]. cbn. rewrite IH. apply len_upd_at. Qed.

Lemma len_fwd_copy : forall n l src dst, length (GzReadM.fwd_copy l src dst n) = length l.
Proof. induction n as [|n IH]; intros l src dst; [reflexivity|]. cbn. rewrite IH. apply len_upd_at. Qed.

Lemma len_init_bytes : forall f n, length (GzReadM.init_bytes f n) = Z.to_nat n.
Proof. intros f n. unfold GzReadM.init_bytes. rewrite length_map, length_seq. reflexivity. Qed.

Lemma len_firstn_le : forall (n : nat) (l : list Z), (length (firstn n l) <= length l)%nat.
Proof.
  induction n as [|n IH]; intros l; [cbn; apply Nat.le_0_l|].
  destruct l as [|x l]; cbn; [apply Nat.le_refl| apply le_n_S; apply IH].
Qed.

Lemma len_skipn_le : forall (n : nat) (l : list Z), (length (skipn n l) <= length l)%nat.
Proof.
  induction n as [|n IH]; intros l; [cbn; apply Nat.le_refl|].
  destruct l as [|x l]; cbn; [apply Nat.le_refl| apply (Nat.le_trans _ (length l)); [apply IH| apply Nat.le_succ_diag_r]].
Qed.

Lemma len_gz_in_bytes : forall g, inlen_ok (gz_in g) -> Z.of_nat (length (GzReadM.gz_in_bytes g)) <= 65536.
Proof.
  intros g H. unfold GzReadM.gz_in_bytes. destruct (gz_in g) as [[b ii]|]; [| cbn; lia].
  destruct (gz_next_in g); [| cbn; lia]. cbn in H.
  pose proof (len_firstn_le (Z.to_nat (gz_avail_in g)) (skipn (Z.to_nat q) ii)) as L1.
  pose proof (len_skipn_le (Z.to_nat q) ii) as L2. lia.
Qed.

 
Lemma ub_nth0 : forall (l : list Z) n, Forall UB l -> 0 <= nth n l 0 < 256.
Proof.
  induction l as [|x l IH]; intros n H; destruct n; cbn; try lia; inversion H; subst; [assumption| apply IH; assumption].
Qed.

Lemma ub_upd_at : forall l i v, Forall UB l -> 0 <= v < 256 -> Forall UB (GzReadM.upd_at l i v).
Proof.
  induction l as [|x l IH]; intros i v H Hv; [constructor|]. inversion H; subst.
  destruct i; cbn; constructor; try assumption. apply IH; assumption.
Qed.

Lemma ub_write_at : forall bs l i, Forall UB l -> Forall UB bs -> Forall UB (GzReadM.write_at l i bs).
Proof.
  induction bs as [|b bs IH]; intros l i Hl Hb; [exact Hl|]. inversion Hb; subst. cbn.
  apply IH; [apply ub_upd_at; assumption| assumption].
Qed.

Lemma ub_fwd_copy : forall n l src dst, Forall UB l -> Forall UB (GzReadM.fwd_copy l src dst n).
Proof.
  induction n as [|n IH]; intros l src dst H; [exact H|]. cbn. apply IH. apply ub_upd_at; [exact H|].
  apply ub_nth0. exact H.
Qed.

Lemma ub_init_bytes : forall f n, (forall k, 0 <= f k < 256) -> Forall UB (GzReadM.init_bytes f n).
Proof.
  intros f n Hf. unfold GzReadM.init_bytes. apply Forall_forall. intros x Hx.
  apply in_map_iff in Hx as (k & <- & _). apply Hf.
Qed.

Lemma ub_gz_in_bytes : forall g, gz_bytes_ok g -> Forall UB (GzReadM.gz_in_bytes g).
Proof.
  intros g H. unfold GzReadM.gz_in_bytes. pose proof (gz_bytes_ok_in g H) as Hi.
  destruct (gz_in g) as [[b ii]|]; [| constructor]. destruct (gz_next_in g); [| constructor]. cbn in Hi.
  apply (gbo_Forall_firstn UB). apply (gbo_Forall_skipn UB). exact Hi.
Qed.

Lemma cb_msg_state_corrupt : Forall CB GzReadM.msg_state_corrupt.
Proof. unfold GzReadM.msg_state_corrupt. repeat constructor; lia. Qed.
Lemma cb_msg_unexpected_eof : Forall CB GzReadM.msg_unexpected_eof.
Proof. unfold GzReadM.msg_unexpected_eof. repeat constructor; lia. Qed.
Lemma cb_msg_inflate_corrupt : Forall CB GzReadM.msg_inflate_corrupt.
Proof. unfold GzReadM.msg_inflate_corrupt. repeat constructor; lia. Qed.
Lemma cb_msg_data_error : Forall CB GzReadM.msg_data_error.
Proof. unfold GzReadM.msg_data_error. repeat constructor; lia. Qed.
Lemma cb_gz_oom_bytes : Forall CB GzqS.gz_oom_bytes.
Proof. unfold GzqS.gz_oom_bytes. repeat constructor; lia. Qed.

Section R.
  Variable strerror_m : Z -> list Z.
  Variable gz_error_h : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> Z -> option (list Z) -> ZIface.SM G gzst.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.
  Variable I : G -> Prop.
  Variable WB : ZIface.zstrm -> InflateState.inflate_state -> Prop.

  Hypothesis HERRh : forall g e msg, RB WB g -> (forall s, msg = Some s -> Forall CB s) ->
    sm_postI I (RB WB) (gz_error_h hk g e msg).
  Hypothesis HSTR : forall e, Forall CB (strerror_m e).
  Hypothesis HZMSG : forall zm, Forall CB (ZApiMisc.zmsg zm).
  Hypothesis HRD : forall fd n, sm_postI I (fun r => Forall UB (snd r)) (ZHooksS.gh_read hk fd n).
  Hypothesis HMAL : forall n, sm_postI I (fun r => match r with Some (_, f) => forall k, 0 <= f k < 256 | None => True end)
                                (ZHooksS.gh_malloc hk n).
  Hypothesis HFREE : forall b, sm_postI I (fun _ => True) (ZHooksS.gh_free hk b).
  Hypothesis HSETE : forall v, sm_postI I (fun _ => True) (ZHooksS.gh_set_errno hk v).
  Hypothesis HGETE : sm_postI I (fun _ => True) (ZHooksS.gh_errno hk).
  

  Hypothesis HINI : forall z, sm_postI I (fun r => match fst r with Some st => WB (zr_strm (snd r)) st | None => True end)
                                (Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z hk) (ZIface.mkZCall [] 0 z) 31).
  Hypothesis HRST : forall st z, WB z st ->
    sm_postI I (fun r => WB (snd (fst r)) (fst (fst r))) (InflateSync.inflateResetH_m (ZHooksS.gh_z hk) st z).
  Hypothesis HINF : forall st inp ao z, WB z st -> Forall UB inp -> Z.of_nat (length inp) <= 65536 ->
    0 <= ao < 4294967296 ->
    sm_postI I (fun ri => Forall UB (zr_output (snd (fst ri))) /\ WB (zr_strm (snd (fst ri))) (fst (fst ri))
                          /\ Z.of_nat (length (zr_output (snd (fst ri)))) <= ao)
      (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) st (ZIface.mkZCall inp ao z) ZIface.Z_NO_FLUSH
         GzHeader.gz_header_zero).

  Lemma gbo_gz_load_loop : forall fuel fd len acc, Forall UB acc ->
    sm_postI I (fun r => Forall UB (snd r)) (GzReadM.gz_load_loop hk fuel fd len acc).
  Proof.
    induction fuel as [|f IH]; intros fd len acc H; cbn [GzReadM.gz_load_loop]; [apply sm_postI_ret; exact H|].
    cbv zeta. eapply sm_postI_bindQ; [apply HRD|]. intros [ret bytes] Hb. cbn [snd] in Hb.
    destruct (ret <=? 0); [apply sm_postI_ret; exact H|].
    destruct (_ <? len); [apply IH; apply ub_app; assumption| apply sm_postI_ret; cbn; apply ub_app; assumption].
  Qed.

  Lemma gbo_gz_load_m : forall g len, RB WB g ->
    sm_postI I (fun r => RB WB (snd r) /\ Forall UB (snd (fst r))) (GzReadM.gz_load_m strerror_m (@gz_error_h) hk g len).
  Proof.
    intros g len [H HS]. unfold GzReadM.gz_load_m. cbv zeta.
    assert (H0 : RB WB (gz_set_again 0 g)) by (split; [apply gz_bytes_ok_set_again; exact H| sbk HS]).
    assert (H0' : RB WB (gz_set_again 1 (gz_set_again 0 g)))
      by (split; [apply gz_bytes_ok_set_again; exact (proj1 H0)| sbk HS]).
    eapply sm_postI_bindQ; [apply HSETE|]. intros _ _.
    eapply sm_postI_bindQ; [apply gbo_gz_load_loop; constructor|]. intros [ret bytes] Hb. cbn [snd] in Hb.
    destruct (ret <? 0).
    - eapply sm_postI_bindQ; [apply HGETE|]. intros e _.
      destruct (e =? GzReadM.EAGAIN).
      + destruct (negb _); [apply sm_postI_ret; split; [exact H0'| exact Hb]|].
        eapply sm_postI_bindQ; [apply HERRh; [exact H0'| intros s E; injection E as <-; apply HSTR]|].
        intros g2 H2. apply sm_postI_ret. split; assumption.
      + eapply sm_postI_bindQ; [apply HERRh; [exact H0| intros s E; injection E as <-; apply HSTR]|].
        intros g2 H2. apply sm_postI_ret. split; assumption.
    - destruct (ret =? 0); apply sm_postI_ret; split; try exact Hb; [| exact H0].
      split; [apply gz_bytes_ok_set_eof; exact (proj1 H0)| sbk HS].
  Qed.

  Lemma gbo_gz_avail_m : forall g, RB WB g ->
    sm_postI I (fun r => RB WB (snd r)) (GzReadM.gz_avail_m strerror_m (@gz_error_h) hk g).
  Proof.
    intros g [H HS]. unfold GzReadM.gz_avail_m.
    destruct (negb _); [apply sm_postI_ret; exact (conj H HS)|]. destruct (negb _); [apply sm_postI_ret; exact (conj H HS)|].
    pose proof (gz_bytes_ok_in g H) as Hi. pose proof HS as (_ & _ & _ & Bi).
    destruct (gz_in g) as [[bi ii]|]; [| apply sm_postI_ret; exact (conj H HS)]. cbn in Hi, Bi. cbv zeta.
    set (ii1 := if gz_avail_in g =? 0 then ii
                else match gz_next_in g with
                     | GpBuf q => if q =? 0 then ii else GzReadM.fwd_copy ii (Z.to_nat q) 0 (Z.to_nat (gz_avail_in g))
                     | GpAt _ => ii end).
    assert (H1 : Forall UB ii1 /\ Z.of_nat (length ii1) <= 65536).
    { subst ii1. destruct (gz_avail_in g =? 0); [exact (conj Hi Bi)|]. destruct (gz_next_in g) as [q|a]; [| exact (conj Hi Bi)].
      destruct (q =? 0); [exact (conj Hi Bi)| split; [apply ub_fwd_copy; exact Hi| rewrite len_fwd_copy; exact Bi]]. }
    destruct H1 as [H1 HL1].
    eapply sm_postI_bindQ; [apply gbo_gz_load_m; split; [apply gz_bytes_ok_set_in; [exact H| exact H1]|
                                                        apply sb_set_in; [exact HS| exact HL1]]|].
    intros [[rc bytes] g1] [[Hg1 HS1] Hb]. cbn [snd fst] in Hg1, HS1, Hb.
    assert (H2 : RB WB (gz_set_in (Some (bi, GzReadM.write_at ii1 (Z.to_nat (gz_avail_in g)) bytes)) g1)).
    { split; [apply gz_bytes_ok_set_in; [exact Hg1| cbn; apply ub_write_at; assumption]|].
      apply sb_set_in; [exact HS1|]. cbn. rewrite len_write_at. exact HL1. }
    destruct (rc =? -1); apply sm_postI_ret; [exact H2|].
    split; [apply gz_bytes_ok_set_next_in; apply gz_bytes_ok_set_avail_in; exact (proj1 H2)|].
    apply sb_set_next_in. apply sb_set_avail_in. exact (proj2 H2).
  Qed.

  Lemma free_opt_keep : forall o, sm_postI I (fun _ => True) (GzReadM.gz_free_opt hk o).
  Proof. intros [b|]; cbn [GzReadM.gz_free_opt]; [apply HFREE| apply sm_postI_ret; exact Logic.I]. Qed.

  Lemma gbo_gz_look_alloc : forall g, RB WB g ->
    sm_postI I (fun r => RB WB (snd r)) (GzReadM.gz_look_alloc (@gz_error_h) hk g).
  Proof.
    intros g [H HS]. unfold GzReadM.gz_look_alloc. destruct (negb _); [apply sm_postI_ret; exact (conj H HS)|]. cbv zeta.
    eapply sm_postI_bindQ; [apply HMAL|]. intros ri Hri.
    eapply sm_postI_bindQ; [apply HMAL|]. intros ro Hro.
    assert (HE : forall g0, RB WB g0 -> sm_postI I (fun r : bool * gzst => RB WB (snd r))
                   (ZIface.sbind (gz_error_h hk g0 Z_MEM_ERROR (Some GzqS.gz_oom_bytes))
                                 (fun g2 => ZIface.sret (false, g2)))).
    { intros g0 H0. eapply sm_postI_bindQ; [apply HERRh; [exact H0| intros s E; injection E as <-; exact cb_gz_oom_bytes]|].
      intros g2 H2. apply sm_postI_ret. exact H2. }
    assert (HEg : RB WB (gz_set_out None (gz_set_in None g)))
      by (split; [apply gz_bytes_ok_set_out; [apply gz_bytes_ok_set_in; [exact H| exact Logic.I]| exact Logic.I]|
                  apply sb_set_out; apply sb_set_in; [exact HS| exact Logic.I]]).
    pose proof HS as (_ & _ & Bw & _).
    destruct ri as [[bi fi]|]; destruct ro as [[bo fo]|].
    - set (g1 := gz_set_avail_in 0 (gz_set_next_in (GpAt 0) (gz_set_size (gz_want g)
                   (gz_set_out (Some (bo, GzReadM.init_bytes fo ((2 * gz_want g) mod 4294967296)))
                      (gz_set_in (Some (bi, GzReadM.init_bytes fi (gz_want g))) g))))).
      assert (H1 : gz_bytes_ok g1).
      { subst g1. apply gz_bytes_ok_set_avail_in. apply gz_bytes_ok_set_next_in. apply gz_bytes_ok_set_size.
        apply gz_bytes_ok_set_out; [| cbn; apply ub_init_bytes; exact Hro].
        apply gz_bytes_ok_set_in; [exact H| cbn; apply ub_init_bytes; exact Hri]. }
      assert (HS1 : SB WB g1).
      { subst g1. apply sb_set_avail_in. apply sb_set_next_in. apply sb_set_size; [| exact Bw]. apply sb_set_out.
        apply sb_set_in; [exact HS|]. cbn. rewrite len_init_bytes. lia. }
      clearbody g1.
      eapply sm_postI_bindQ; [apply HINI|]. intros [ost zr] Hst. cbn [fst snd] in Hst. destruct ost as [st|].
      + apply sm_postI_ret. cbn [snd]. split; [apply gz_bytes_ok_set_strm; exact H1| apply sb_set_strm_inf; assumption].
      + eapply sm_postI_bindQ; [apply HFREE|]. intros _ _. eapply sm_postI_bindQ; [apply HFREE|]. intros _ _.
        apply HE. split; [| apply sb_set_size; [apply sb_set_out; apply sb_set_in; [exact HS1| exact Logic.I]| lia]].
        apply gz_bytes_ok_set_size. apply gz_bytes_ok_set_out; [| exact Logic.I].
        apply gz_bytes_ok_set_in; [exact H1| exact Logic.I].
    - eapply sm_postI_bindQ; [apply free_opt_keep|]. intros _ _. eapply sm_postI_bindQ; [apply free_opt_keep|].
      intros _ _. apply HE. exact HEg.
    - eapply sm_postI_bindQ; [apply free_opt_keep|]. intros _ _. eapply sm_postI_bindQ; [apply free_opt_keep|].
      intros _ _. apply HE. exact HEg.
    - eapply sm_postI_bindQ; [apply free_opt_keep|]. intros _ _. eapply sm_postI_bindQ; [apply free_opt_keep|].
      intros _ _. apply HE. exact HEg.
  Qed.

  Lemma gbo_gz_inf_reset : forall g, RB WB g -> sm_postI I (RB WB) (GzReadM.gz_inf_reset hk g).
  Proof.
    intros g [H HS]. unfold GzReadM.gz_inf_reset.
    destruct (gz_strm g) as [|z ds|z st] eqn:ES; try (apply sm_postI_ret; exact (conj H HS)).
    eapply sm_postI_bindQ; [apply HRST; exact (proj1 HS z st ES)|]. intros [[st' z'] x] Hw. cbn [fst snd] in Hw.
    apply sm_postI_ret. split; [apply gz_bytes_ok_set_strm; exact H| apply sb_set_strm_inf; [exact Hw| exact HS]].
  Qed.

  Lemma gbo_gz_look_m : forall g, RB WB g ->
    sm_postI I (fun r => RB WB (snd r)) (GzReadM.gz_look_m strerror_m (@gz_error_h) hk g).
  Proof.
    intros g H. unfold GzReadM.gz_look_m.
    eapply sm_postI_bindQ; [apply gbo_gz_look_alloc; exact H|]. intros [ok g1] H1. cbn [snd] in H1.
    destruct (negb ok); [apply sm_postI_ret; exact H1|]. cbv zeta.
    assert (HC : forall g2, RB WB g2 ->
               sm_postI I (fun r : Z * gzst => RB WB (snd r))
                 (ZIface.sbind (GzReadM.gz_inf_reset hk g2)
                    (fun g3 => ZIface.sret (0, gz_set_direct 0 (gz_set_junk (if gz_junk g2 =? -1 then 0 else 1)
                                                                  (gz_set_how GZIP g3)))))).
    { intros g2 H2. eapply sm_postI_bindQ; [apply gbo_gz_inf_reset; exact H2|]. intros g3 [H3 HS3]. apply sm_postI_ret.
      cbn [snd]. split; [| sbk HS3].
      apply gz_bytes_ok_set_direct. apply gz_bytes_ok_set_junk. apply gz_bytes_ok_set_how. exact H3. }
    destruct (_ || _).
    - destruct (_ && _); [| apply HC; exact H1].
      eapply sm_postI_bindQ; [apply gbo_gz_avail_m; exact H1|]. intros [rc g2] H2. cbn [snd] in H2.
      destruct (rc =? -1); [apply sm_postI_ret; exact H2|]. destruct (gz_avail_in g2 =? 0); [apply sm_postI_ret; exact H2|].
      apply HC. exact H2.
    - eapply sm_postI_bindQ; [apply gbo_gz_avail_m; exact H1|]. intros [rc g2] [H2 HS2]. cbn [snd] in H2, HS2.
      destruct (rc =? -1); [apply sm_postI_ret; exact (conj H2 HS2)|].
      destruct (_ || _); [apply sm_postI_ret; exact (conj H2 HS2)|].
      destruct (_ && _).
      + eapply sm_postI_bindQ; [apply gbo_gz_inf_reset; exact (conj H2 HS2)|]. intros g3 [H3 HS3]. apply sm_postI_ret.
        cbn [snd]. split; [| sbk HS3].
        apply gz_bytes_ok_set_direct. apply gz_bytes_ok_set_junk. apply gz_bytes_ok_set_how. exact H3.
      + apply sm_postI_ret. cbn [snd].
        pose proof (gz_bytes_ok_out g2 H2) as Ho. destruct (gz_out g2) as [[bo oo]|] eqn:EO.
        * split; [| sbk HS2]. apply gz_bytes_ok_set_how. apply gz_bytes_ok_set_avail_in. apply gz_bytes_ok_set_x.
          apply gz_bytes_ok_set_out; [exact H2|]. cbn in Ho |- *. apply ub_write_at; [exact Ho| apply ub_gz_in_bytes; exact H2].
        * split; [| sbk HS2]. apply gz_bytes_ok_set_how. apply gz_bytes_ok_set_avail_in. apply gz_bytes_ok_set_x. exact H2.
  Qed.

  Lemma gbo_gz_decomp_loop : forall fuel had ret acc g, RB WB g -> Forall UB acc ->
    0 <= had < 4294967296 -> Z.of_nat (length acc) <= had ->
    sm_postI I (fun r => RB WB (snd r) /\ Forall UB (snd (fst r)))
      (GzReadM.gz_decomp_loop strerror_m (@gz_error_h) hk fuel had ret acc g).
  Proof.
    induction fuel as [|f IH]; intros had ret acc g H HA HH HL; cbn [GzReadM.gz_decomp_loop];
      [apply sm_postI_ret; split; assumption|]. cbv zeta.
    eapply sm_postI_bindQ with (Q := fun r => RB WB (snd r)).
    { destruct (gz_avail_in g =? 0); [apply gbo_gz_avail_m; exact H| apply sm_postI_ret; exact H]. }
    intros [rc g1] H1. cbn [snd] in H1. destruct (rc =? -1); [apply sm_postI_ret; split; assumption|].
    destruct (gz_avail_in g1 =? 0).
    - eapply sm_postI_bindQ with (Q := RB WB).
      { destruct (gz_again g1 =? 0); [| apply sm_postI_ret; exact H1].
        apply HERRh; [exact H1| intros s E; injection E as <-; exact cb_msg_unexpected_eof]. }
      intros g2 H2. apply sm_postI_ret. split; assumption.
    - destruct H1 as [Hb1 HS1].
      destruct (gz_strm g1) as [|z ds|z st] eqn:ES; [apply sm_postI_ret; split; [exact (conj Hb1 HS1)| assumption]|
                                                     apply sm_postI_ret; split; [exact (conj Hb1 HS1)| assumption]|].
      eapply sm_postI_bindQ; [apply HINF; [exact (proj1 HS1 z st ES)| apply ub_gz_in_bytes; exact Hb1|
                                           apply len_gz_in_bytes; exact (proj2 (proj2 (proj2 HS1)))| lia]|].
      intros [[st' zr] x] (HO & Hw & Hlen). cbn [snd fst] in HO, Hw, Hlen. cbv zeta.
      assert (HA' : Forall UB (acc ++ zr_output zr)) by (apply ub_app; assumption).
      set (g2 := gz_set_strm (GzInf (zr_strm zr) st')
                   (gz_set_avail_in (gz_avail_in g1 - zr_consumed zr)
                      (gz_set_next_in (GpBuf (match gz_next_in g1 with GpBuf q => q | GpAt _ => 0 end + zr_consumed zr)) g1))).
      assert (H2 : RB WB g2).
      { subst g2. split; [| apply sb_set_strm_inf; [exact Hw| sbk HS1]].
        apply gz_bytes_ok_set_strm. apply gz_bytes_ok_set_avail_in. apply gz_bytes_ok_set_next_in. exact Hb1. }
      set (g3 := if 0 <? Z.of_nat (length (acc ++ zr_output zr)) then gz_set_junk 0 g2 else g2).
      assert (H3 : RB WB g3).
      { subst g3. destruct (_ <? _); [| exact H2]. split; [apply gz_bytes_ok_set_junk; exact (proj1 H2)| sbk (proj2 H2)]. }
      destruct (_ || _).
      { eapply sm_postI_bindQ; [apply HERRh; [exact H3| intros s E; injection E as <-; exact cb_msg_inflate_corrupt]|].
        intros g4 H4. apply sm_postI_ret. split; assumption. }
      destruct (zr_rc zr =? ZIface.Z_MEM_ERROR).
      { eapply sm_postI_bindQ; [apply HERRh; [exact H3| intros s E; injection E as <-; exact cb_gz_oom_bytes]|].
        intros g4 H4. apply sm_postI_ret. split; assumption. }
      destruct (zr_rc zr =? ZIface.Z_DATA_ERROR).
      { destruct (gz_junk g3 =? 1).
        - apply sm_postI_ret. split; [| exact HA']. split; [| sbk (proj2 H3)].
          apply gz_bytes_ok_set_how. apply gz_bytes_ok_set_eof. apply gz_bytes_ok_set_avail_in. exact (proj1 H3).
        - cbv zeta. eapply sm_postI_bindQ; [apply HERRh; [exact H3|]|].
          + intros s E. injection E as <-. destruct (_ =? ZIface.MSG_NULL); [exact cb_msg_data_error| apply HZMSG].
          + intros g4 H4. apply sm_postI_ret. split; assumption. }
      destruct (_ || _); [apply sm_postI_ret; split; assumption|].
      apply IH; [exact H3| exact HA'| exact HH| rewrite length_app, Nat2Z.inj_add; lia].
  Qed.

  Lemma gbo_gz_decomp_m : forall fuel g tgt n, RB WB g -> 0 <= n < 4294967296 ->
    sm_postI I (fun r => RB WB (snd r)) (GzReadM.gz_decomp_m strerror_m (@gz_error_h) hk fuel g tgt n).
  Proof.
    intros fuel g tgt n H Hn. unfold GzReadM.gz_decomp_m.
    eapply sm_postI_bindQ; [apply gbo_gz_decomp_loop; [exact H| constructor| exact Hn| cbn; lia]|].
    intros [[ret bytes] g1] [[H1 HS1] HB]. cbn [snd fst] in H1, HS1, HB. cbv zeta.
    assert (H2 : RB WB (match tgt with
                        | GzReadM.GzToOut =>
                            match gz_out g1 with
                            | Some (bo, oo) => gz_set_x (Z.of_nat (length bytes)) 0 (gz_pos g1)
                                                 (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1)
                            | None => gz_set_have (Z.of_nat (length bytes)) g1
                            end
                        | GzReadM.GzToUser => gz_set_have (Z.of_nat (length bytes)) g1
                        end)).
    { destruct tgt; [| split; [apply gz_bytes_ok_set_have; exact H1| sbk HS1]].
      pose proof (gz_bytes_ok_out g1 H1) as Ho.
      destruct (gz_out g1) as [[bo oo]|]; [| split; [apply gz_bytes_ok_set_have; exact H1| sbk HS1]].
      split; [| sbk HS1]. apply gz_bytes_ok_set_x. apply gz_bytes_ok_set_out; [exact H1|]. cbn in Ho |- *.
      apply ub_write_at; assumption. }
    destruct (ret =? ZIface.Z_STREAM_END); apply sm_postI_ret; cbn [snd]; [| exact H2].
    split; [| sbk (proj2 H2)]. apply gz_bytes_ok_set_how. apply gz_bytes_ok_set_junk. exact (proj1 H2).
  Qed.
End R.



Section R2.
  Variable strerror_m : Z -> list Z.
  Variable gz_error_h : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> Z -> option (list Z) -> ZIface.SM G gzst.
  Variable gz_look_m : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> ZIface.SM G (Z * gzst).
  Variable gz_decomp_m : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> GzReadM.gz_target -> Z -> ZIface.SM G (Z * list Z * gzst).
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.
  Variable I : G -> Prop.
  Variable WB : ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis HERRh : forall g e msg, RB WB g -> (forall s, msg = Some s -> Forall CB s) ->
    sm_postI I (RB WB) (gz_error_h hk g e msg).
  Hypothesis HSTR : forall e, Forall CB (strerror_m e).
  Hypothesis HRD : forall fd n, sm_postI I (fun r => Forall UB (snd r)) (ZHooksS.gh_read hk fd n).
  Hypothesis HSETE : forall v, sm_postI I (fun _ => True) (ZHooksS.gh_set_errno hk v).
  Hypothesis HGETE : sm_postI I (fun _ => True) (ZHooksS.gh_errno hk).
  Hypothesis HLOOK : forall g, RB WB g -> sm_postI I (fun r => RB WB (snd r)) (gz_look_m hk g).
  Hypothesis HDEC : forall g t n, RB WB g -> 0 <= n < 4294967296 ->
    sm_postI I (fun r => RB WB (snd r)) (gz_decomp_m hk g t n).

  Lemma gbo_gz_fetch_loop : forall fuel g, RB WB g ->
    sm_postI I (fun r => RB WB (snd r))
      (GzReadM.gz_fetch_loop strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m) hk fuel g).
  Proof.
    induction fuel as [|f IH]; intros g H; cbn [GzReadM.gz_fetch_loop]; [apply sm_postI_ret; exact H|]. cbv zeta.
    assert (HA : forall g1, RB WB g1 -> sm_postI I (fun r : Z * gzst => RB WB (snd r))
                   (if (gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))
                    then GzReadM.gz_fetch_loop strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m) hk f g1
                    else ZIface.sret (0, g1))).
    { intros g1 H1. destruct (_ && _); [apply IH; exact H1| apply sm_postI_ret; exact H1]. }
    destruct (gz_how g =? LOOK).
    { eapply sm_postI_bindQ; [apply HLOOK; exact H|]. intros [rc g1] H1. cbn [snd] in H1.
      destruct (rc =? -1); [apply sm_postI_ret; exact H1|]. destruct (gz_how g1 =? LOOK); [apply sm_postI_ret; exact H1|].
      apply HA. exact H1. }
    destruct (gz_how g =? COPY).
    { destruct H as [Hb HS]. pose proof (gz_bytes_ok_out g Hb) as Ho.
      destruct (gz_out g) as [[bo oo]|]; [| apply sm_postI_ret; exact (conj Hb HS)].
      cbn in Ho. eapply sm_postI_bindQ;
        [apply (gbo_gz_load_m strerror_m (@gz_error_h) hk I WB HERRh HSTR HRD HSETE HGETE);
         unfold GzReadM.gz_set_xfer; split; [apply gz_bytes_ok_set_skip; apply gz_bytes_ok_set_x; exact Hb| sbk HS]|].
      intros [[rc bytes] g1] [[H1 HS1] HB]. cbn [snd fst] in H1, HS1, HB. cbv zeta.
      assert (H2 : RB WB (gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1))).
      { split; [| sbk HS1]. apply gz_bytes_ok_set_have. apply gz_bytes_ok_set_out; [exact H1|]. cbn.
        apply ub_write_at; assumption. }
      destruct (rc =? -1); apply sm_postI_ret; exact H2. }
    destruct (gz_how g =? GZIP).
    { pose proof H as (_ & _ & Bs & _).
      eapply sm_postI_bindQ; [apply HDEC; [exact H| lia]|]. intros [[rc x] g1] H1. cbn [snd] in H1.
      destruct (rc =? -1); [apply sm_postI_ret; exact H1| apply HA; exact H1]. }
    eapply sm_postI_bindQ; [apply HERRh; [exact H| intros s E; injection E as <-; exact cb_msg_state_corrupt]|].
    intros g1 H1. apply sm_postI_ret. exact H1.
  Qed.

  Lemma gbo_gz_fetch_m : forall fuel g, RB WB g ->
    sm_postI I (fun r => RB WB (snd r))
      (GzReadM.gz_fetch_m strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m) hk fuel g).
  Proof.
    intros fuel g H. unfold GzReadM.gz_fetch_m. destruct (_ && _); [apply sm_postI_ret; exact H|].
    apply gbo_gz_fetch_loop. exact H.
  Qed.
End R2.

 



Lemma gbo_set_in_write_at : forall g1 bi ii k bytes, gz_bytes_ok g1 -> Forall UB ii -> Forall UB bytes ->
  gz_bytes_ok (gz_set_in (Some (bi, GzReadM.write_at ii k bytes)) g1).
Proof. intros g1 bi ii k bytes H Hi Hb. apply gz_bytes_ok_set_in; [exact H|]. cbn. apply ub_write_at; assumption. Qed.

Lemma gbo_set_out_write_at_have : forall g1 bo oo bytes, gz_bytes_ok g1 -> Forall UB oo -> Forall UB bytes ->
  gz_bytes_ok (gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1)).
Proof.
  intros g1 bo oo bytes H Ho Hb. apply gz_bytes_ok_set_have. apply gz_bytes_ok_set_out; [exact H|]. cbn.
  apply ub_write_at; assumption.
Qed.

 
Lemma gbo_write_one_post : forall g p a ni hv b, gz_bytes_ok g -> 0 <= b < 256 ->
  gz_bytes_ok (gz_set_pos p (gz_set_avail_in a
     (gz_set_in (GzWrite_m.buf_set (gz_in g) (GzWrite_m.splice (GzWrite_m.buf_bytes (gz_in g)) hv [b]))
        (gz_set_next_in ni g)))).
Proof.
  intros g p a ni hv b H Hb. apply gz_bytes_ok_set_pos. apply gz_bytes_ok_set_avail_in.
  apply gz_bytes_ok_set_in; [apply gz_bytes_ok_set_next_in; exact H|]. apply ok_buf_set. apply ub_splice.
  - apply ub_buf_bytes. exact (gz_bytes_ok_in g H).
  - constructor; [exact Hb| constructor].
Qed.

 


Section HooksSI.
  Variable J : SysState.sysS -> Prop.
  #[local] Abbreviation IJ := (fun gh : ZHooksS.zgS => J (ZHooksS.gs_sys gh)).

  Lemma hooksS_malloc_bytes : forall garb n, (forall t k, 0 <= garb t k < 256) ->
    sm_postI IJ (fun r => match r with Some (_, f) => forall k, 0 <= f k < 256 | None => True end)
      (ZHooksS.gh_malloc (ZHooksS.hooksS garb) n).
  Proof.
    intros garb n Hg gh a gh' Hs E. cbn [ZHooksS.hooksS ZHooksS.gh_malloc] in E. unfold ZHooksS.tramp_alloc in E.
    cbv zeta in E. match type of E with context [if ?c then _ else _] => destruct c end;
      injection E as <- <-; (split; [cbn; try exact Logic.I; intros k; apply Hg| exact Hs]).
  Qed.

  Lemma hooksS_free_keep : forall garb b, sm_postI IJ (fun _ => True) (ZHooksS.gh_free (ZHooksS.hooksS garb) b).
  Proof.
    intros garb b gh a gh' Hs E. cbn [ZHooksS.hooksS ZHooksS.gh_free] in E. unfold ZHooksS.tramp_free in E.
    injection E as <- <-. split; [exact Logic.I| exact Hs].
  Qed.

  Lemma hooksS_errno_keep : forall garb, sm_postI IJ (fun _ => True) (ZHooksS.gh_errno (ZHooksS.hooksS garb)).
  Proof. intros garb gh a gh' Hs E. cbn in E. injection E as <- <-. split; [exact Logic.I| exact Hs]. Qed.

  Lemma hooksS_set_errno_keep : forall garb v, sm_postI IJ (fun _ => True) (ZHooksS.gh_set_errno (ZHooksS.hooksS garb) v).
  Proof. intros garb v gh a gh' Hs E. cbn in E. injection E as <- <-. split; [exact Logic.I| exact Hs]. Qed.

  Lemma hooksS_malloc_keep : forall garb n, sm_postI IJ (fun _ => True) (ZHooksS.gh_malloc (ZHooksS.hooksS garb) n).
  Proof.
    intros garb n gh a gh' Hs E. cbn [ZHooksS.hooksS ZHooksS.gh_malloc] in E. unfold ZHooksS.tramp_alloc in E.
    cbv zeta in E. match type of E with context [if ?c then _ else _] => destruct c end;
      injection E as <- <-; split; [exact Logic.I| exact Hs| exact Logic.I| exact Hs].
  Qed.
End HooksSI.



Lemma gz_error_h_bytesI : forall {G} (hk : ZHooksS.gzhooks G) (I : G -> Prop) g err msg,
  (forall b, sm_postI I (fun _ => True) (ZHooksS.gh_free hk b)) ->
  (forall n, sm_postI I (fun _ => True) (ZHooksS.gh_malloc hk n)) ->
  gz_bytes_ok g -> (forall s, msg = Some s -> Forall CB s) ->
  sm_postI I gz_bytes_ok (GzErrorS.gz_error_h hk g err msg).
Proof.
  intros G hk I g err msg HF HM H HS. unfold GzErrorS.gz_error_h.
  eapply sm_postI_bindQ with (Q := fun _ => True).
  { unfold GzErrorS.gz_msg_free_h. destruct (gz_msg_freed g); [apply HF| apply sm_postI_ret; exact Logic.I]. }
  intros _ _. destruct msg as [s|].
  - destruct (err =? Z_MEM_ERROR).
    + apply sm_postI_ret. exact (gz_bytes_ok_error_m g err (Some s) None H HS).
    + eapply sm_postI_bindQ; [apply HM|]. intros r _. apply sm_postI_ret. exact (gz_bytes_ok_error_m g err (Some s) _ H HS).
  - apply sm_postI_ret. exact (gz_bytes_ok_error_m g err None None H HS).
Qed.



Lemma sys_read_bytes : forall s e fd n bn, Forall UB (SysState.s_bytes s) ->
  Forall UB (snd (fst (SysState.sys_read s e fd n bn))) /\ Forall UB (SysState.s_bytes (snd (SysState.sys_read s e fd n bn))).
Proof.
  intros s e fd n bn H. unfold SysState.sys_read.
  destruct (SysState.tick s SysState.K_READ) as [en s1] eqn:ET.
  assert (H1 : Forall UB (SysState.s_bytes s1)).
  { unfold SysState.tick in ET. injection ET as _ <-. cbn. exact H. }
  destruct (SysState.desc_of s1 fd) as [d|]; [| cbn; split; [constructor| exact H1]].
  assert (HF : forall k, Forall UB (snd (fst (k, e, SysState.file_copy_out s1 (SysState.d_off d) k,
                                            SysState.set_slot s1 (fd - SysState.FD_BASE)
                                              (SysState.set_off d (SysState.d_off d + k)))))
                         /\ Forall UB (SysState.s_bytes (snd (k, e, SysState.file_copy_out s1 (SysState.d_off d) k,
                                            SysState.set_slot s1 (fd - SysState.FD_BASE)
                                              (SysState.set_off d (SysState.d_off d + k)))))).
  { intros k. cbn. split; [| exact H1]. unfold SysState.file_copy_out, SysState.slice.
    apply ub_app; [apply (gbo_Forall_firstn UB); apply (gbo_Forall_skipn UB); exact H1| apply ub_repeat0]. }
  repeat match goal with
         | |- context [if ?c then _ else _] => destruct c
         end; cbv zeta beta in *; try apply HF; cbn; split; try constructor; exact H1.
Qed.

Lemma hooksS_read_bytes : forall garb fd n,
  sm_postI (fun gh : ZHooksS.zgS => Forall UB (SysState.s_bytes (ZHooksS.gs_sys gh))) (fun r => Forall UB (snd r))
    (ZHooksS.gh_read (ZHooksS.hooksS garb) fd n).
Proof.
  intros garb fd n gh a gh' Hs E. cbn [ZHooksS.hooksS ZHooksS.gh_read] in E. unfold ZHooksS.sys_read_step in E.
  pose proof (sys_read_bytes (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false Hs) as [HB HS'].
  destruct (SysState.sys_read (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false) as [[[r e'] bs] s'].
  injection E as <- <-. cbn in *. split; assumption.
Qed.

 
Lemma sys_wf_s_bytes : forall s, SysState.sys_wf s -> Forall UB (SysState.s_bytes s).
Proof. intros s (_ & H & _). exact H. Qed.

Lemma G0_bytes : forall t k, 0 <= ZHooksD.G0 t k < 256.
Proof. intros t k. unfold ZHooksD.G0. split; [apply Z.le_refl| reflexivity]. Qed.




Lemma rb_error_m : forall WB g err msg alloc, RB WB g -> (forall s, msg = Some s -> Forall CB s) ->
  RB WB (gz_error_m g err msg alloc).
Proof.
  intros WB g err msg alloc [H HS] HM. split; [exact (gz_bytes_ok_error_m g err msg alloc H HM)|].
  refine (sb_eq _ _ _ _ _ _ _ HS); unfold gz_error_m;
    destruct msg as [s|]; try destruct (err =? Z_MEM_ERROR); try destruct alloc; reflexivity.
Qed.

Lemma rb_gz_error_h : forall {G} (hk : ZHooksS.gzhooks G) (I : G -> Prop) WB g err msg,
  (forall b, sm_postI I (fun _ => True) (ZHooksS.gh_free hk b)) ->
  (forall n, sm_postI I (fun _ => True) (ZHooksS.gh_malloc hk n)) ->
  RB WB g -> (forall s, msg = Some s -> Forall CB s) ->
  sm_postI I (RB WB) (GzErrorS.gz_error_h hk g err msg).
Proof.
  intros G hk I WB g err msg HF HM H HS. unfold GzErrorS.gz_error_h.
  eapply sm_postI_bindQ with (Q := fun _ => True).
  { unfold GzErrorS.gz_msg_free_h. destruct (gz_msg_freed g); [apply HF| apply sm_postI_ret; exact Logic.I]. }
  intros _ _. destruct msg as [s|].
  - destruct (err =? Z_MEM_ERROR).
    + apply sm_postI_ret. exact (rb_error_m WB g err (Some s) None H HS).
    + eapply sm_postI_bindQ; [apply HM|]. intros r _. apply sm_postI_ret. exact (rb_error_m WB g err (Some s) _ H HS).
  - apply sm_postI_ret. exact (rb_error_m WB g err None None H HS).
Qed.
