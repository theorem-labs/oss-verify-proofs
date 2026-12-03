(*         (Part D, FG (C),           ): SAFEG6x's header-case pieces at gzhead <> 0, part 1:
   - DIG of a TWIN (DIG_twin): the normalized states of a model state and its twin are twins again (DREL_hn), so
                 's ZdTwinDI.DI_twin carries DI (hn s) over; the bit and header conjuncts are scalars (dcoreq);
   - DIG ignores the record pointer (DIG_gz), so the run state's set_gzhead to the record's address keeps it;
   - hpre (Defl6x_T0: the header walks' state facts at the state after the front's flush) from the run state's DIGc
     and HDRP (hpre_DIGc). NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore DeflateHpk DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG8U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflResGU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqBaseU ZdHdrpU ZdTwinDI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0.
Import ListNotations.
Local Open Scope Z_scope.

(* ===================================================================== *)
(** ** DIG of a twin *)
(* ===================================================================== *)

Lemma hz_twin : forall s1 s2, DREL s1 s2 -> hz s2 = hz s1 /\ hst (ds_status s2) = hst (ds_status s1).
Proof.
  intros s1 s2 DR. pose proof DR as (CORE & _). unfold dcoreq in CORE.
  assert (Es : ds_status s2 = ds_status s1) by (injection CORE; intros; congruence).
  assert (Ep : ds_pending s2 = ds_pending s1) by (injection CORE; intros; congruence).
  assert (Eb : ds_bi_valid s2 = ds_bi_valid s1) by (injection CORE; intros; congruence).
  unfold hz. rewrite Es, Ep, Eb. split; reflexivity.
Qed.

Lemma DREL_hn : forall s1 s2, DREL s1 s2 -> DREL (hn s1) (hn s2).
Proof.
  intros s1 s2 DR. destruct (hz_twin _ _ DR) as (Hz & Hh).
  unfold hn, ZdDeflInvGU.hs. rewrite Hz, Hh.
  assert (D0 : DREL (sg (hst (ds_status s1)) 0 s1) (sg (hst (ds_status s1)) 0 s2)).
  { unfold sg. apply ZdDeqBaseU.set_gzhead_relh. apply DeflateDeqCore.set_status_relh. exact DR. }
  destruct (hz s1); [| exact D0].
  unfold zb. apply ZdDeqBaseU.set_bi_valid_relh. apply ZdDeqBaseU.set_bi_buf_relh. exact D0.
Qed.

Lemma hn_mspm : forall s, ds_match_start (hn s) = ds_match_start s /\ ds_prev_match (hn s) = ds_prev_match s.
Proof. intros s. unfold hn, ZdDeflInvGU.hs. destruct (hz s); unfold zb, sg; destruct s; split; reflexivity. Qed.

Lemma cty_hn : forall s, cty (zin s) -> cty (zin (hn s)).
Proof.
  intros s CT. unfold hn, ZdDeflInvGU.hs. destruct (hz s); unfold zb, sg; destruct s; cbn in *;
    destruct CT; constructor; assumption.
Qed.

(** a twin with its own cells in range (cty) and its match pointers in range has the model state's DIG *)
Theorem DIG_twin : forall s1 s2, DIG s1 -> DREL s1 s2 -> cty (zin s2) ->
  0 <= ds_match_start s2 < 2 ^ 32 -> 0 <= ds_prev_match s2 < 2 ^ 32 -> DIG s2.
Proof.
  intros s1 s2 (D & B & BB & HH & GZ) DR CT MS PM.
  pose proof (hn_mspm s2) as (Ems & Epm).
  pose proof (ZdTwinDI.DI_twin (hn s1) (hn s2) D (DREL_hn _ _ DR) (cty_hn _ CT)
                ltac:(rewrite Ems; exact MS) ltac:(rewrite Epm; exact PM)) as D2.
  pose proof DR as (CORE & _). unfold dcoreq in CORE.
  assert (Es : ds_status s2 = ds_status s1) by (injection CORE; intros; congruence).
  assert (Eb : ds_bi_valid s2 = ds_bi_valid s1) by (injection CORE; intros; congruence).
  assert (Ebb : ds_bi_buf s2 = ds_bi_buf s1) by (injection CORE; intros; congruence).
  assert (Esn : ds_sym_next s2 = ds_sym_next s1) by (injection CORE; intros; congruence).
  assert (Ew : ds_wrap s2 = ds_wrap s1) by (injection CORE; intros; congruence).
  split; [exact D2|]. rewrite Es, Eb, Ebb, Esn, Ew.
  split; [exact B|]. split; [exact BB|]. split; [exact HH | exact GZ].
Qed.

(** DIG does not read the record pointer *)
Lemma hn_gz : forall s g, hn (set_gzhead s g) = hn s.
Proof.
  intros s g. unfold hn, ZdDeflInvGU.hs. replace (hz (set_gzhead s g)) with (hz s) by (destruct s; reflexivity).
  destruct (hz s); unfold zb, sg; destruct s; reflexivity.
Qed.

Lemma DIG_gz : forall s g, DIG s -> DIG (set_gzhead s g).
Proof.
  intros s g (D & B & BB & HH & GZ). split; [rewrite hn_gz; exact D|].
  split; [exact B|]. split; [exact BB|]. split; [exact HH | exact GZ].
Qed.

(* ===================================================================== *)
(** ** hpre *)
(* ===================================================================== *)

Lemma fp_lbs : forall s, ds_lit_bufsize (flush_pending s) = ds_lit_bufsize s.
Proof.
  intros s. destruct s. unfold flush_pending, tr_flush_bits, bi_flush, put_short, put_byte. cbn.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma nul_hstr : forall l, Defl6x_1.nul_len l = DeflateHdrpDef.hstrlen l.
Proof. induction l as [|a l IH]; cbn; [reflexivity|]. destruct (a =? 0); [reflexivity | rewrite IH; reflexivity]. Qed.

Section HP.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).

  (** the state after the front's flush, when the front goes on (G3): DIGc, nothing pending *)
  Lemma X3_DIGc : forall s f, DIGc s -> -2 <= f <= 5 -> Defl6_M_free.G3 s f ->
    let x := Defl6_M_free.X3 s f in
    DIGc x /\ ds_pending x = 0 /\ ds_pending_out x = 0 /\ ds_status x = ds_status s /\ ds_gzindex x = ds_gzindex s.
  Proof.
    intros s f Hs F G. cbv zeta.
    pose proof (DIGc_last_flush ws hs PBL ILEN OCAP tot0 s f F Hs) as H1.
    unfold Defl6_M_free.G3 in G. unfold Defl6_M_free.X3, Defl6_M_free.X2, Defl6_M_free.X1 in G |- *.
    destruct (Z.eqb_spec (ds_pending s) 0) as [P0|P0]; cbv beta iota in G |- *.
    - assert (P1 : ds_pending (set_last_flush s f) = 0) by (destruct s; exact P0).
      split; [exact H1|]. split; [exact P1|].
      split; [exact (DIGc_po0 ws hs PBL ILEN OCAP tot0 _ H1 P1)|]. split; destruct s; reflexivity.
    - specialize (G P0).
      destruct (DIGc_flush ws hs PBL ILEN OCAP tot0 HPBL (set_last_flush s f) H1 ltac:(destruct s; exact P0))
        as (Hx & Hao & _ & Hst & _).
      destruct (Hao G) as (Px & Pox).
      split; [exact Hx|]. split; [exact Px|]. split; [exact Pox|].
      split; [rewrite Hst; destruct s; reflexivity|].
      rewrite (ZdHdrpU.hp_gi _ _ (hpk_flush_pending (set_last_flush s f))). destruct s; reflexivity.
  Qed.

  (** a run state with nothing pending and a header status has the header walks' buffer facts (Defl6x_2.SI) *)
  Lemma SI_DIGc : forall s x, DIGc x -> ds_pending x = 0 -> ds_pending_out x = 0 ->
    ds_lit_bufsize x = ds_lit_bufsize s ->
    (ds_status x = GZIP_STATE \/ hdr4 (ds_status x) = true) -> Defl6x_2.SI s x 0.
  Proof.
    intros s x Hx P0 Po0 EL HS. pose proof Hx as (D & B & BB & HH & GZ).
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D)
      as (_ & qPB & qPbs & qLb & _ & _ & _ & _ & _ & _ & _ & _ & _ & qAo & qOut & qOc & qOl & _ & qAd & _).
    pose proof (cf_pbs _ (co_cfg _ _ _ _ _ _ _ D)) as PZ.
    pose proof (dcall_hn _ _ _ x (co_call _ _ _ _ _ _ _ D)) as CL.
    pose proof (hn_keep x) as (_ & _ & _ & _ & _ & _ & _ & Epbs & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Elb & _
                               & _ & Epb).
    pose proof (hn_fields x) as (_ & _ & _ & Fm & _).
    rewrite Epbs in qPbs, PZ. rewrite Elb in PZ. rewrite Epb in qLb. rewrite Fm in qAo, qOut, qOl, qAd.
    pose proof (dc_to _ _ _ _ CL) as TO.
    pose proof (wrap64_range (tot0 + zlength (cs_out_rev (ds_strm x)))) as W64.
    assert (B8 : ds_bi_valid x < 8).
    { destruct HS as [HS|HS]; [exact (GZ HS) | exact (proj1 (HH HS))]. }
    unfold Defl6x_2.SI, Defl6x_2.HI. rewrite P0, <- EL.
    split; [split; [lia|]; split; [exact BB|]; split; [exact Po0|]; split; [lia|]; rewrite TO; exact W64|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros i Hi; lia | lia].
  Qed.

  (** hpre from the run state's DIGc and HDRP *)
  Lemma hpre_DIGc : forall gzh s f, DIGc s -> -2 <= f <= 5 ->
    (ds_status s = GZIP_STATE \/ hdr4 (ds_status s) = true) -> DeflateHdrpDef.HDRP gzh s ->
    Defl6x_T0.hpre gzh s f.
  Proof.
    intros gzh s f Hs F HS HD G3.
    destruct (X3_DIGc s f Hs F G3) as (Hx & Px & Pox & Sx & Gx).
    set (x := Defl6_M_free.X3 s f) in *.
    assert (EL : ds_lit_bufsize x = ds_lit_bufsize s).
    { subst x. unfold Defl6_M_free.X3, Defl6_M_free.X2, Defl6_M_free.X1.
      destruct (ds_pending s =? 0); [destruct s; reflexivity|].
      rewrite fp_lbs. destruct s; reflexivity. }
    pose proof Hs as (D & _).
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D) as (_ & qPB & qPbs & _).
    pose proof (cf_pbs _ (co_cfg _ _ _ _ _ _ _ D)) as PZ.
    pose proof (hn_keep s) as (_ & _ & _ & _ & _ & _ & _ & Epbs & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Elb & _).
    rewrite Epbs in qPbs, PZ. rewrite Elb in PZ.
    destruct HD as (_ & _ & HX & HN & HC).
    unfold Defl6x_T0.hstx. split; [lia|].
    split; [rewrite Px; apply SI_DIGc; [exact Hx | exact Px | exact Pox | exact EL | rewrite Sx; exact HS]|].
    rewrite Sx, Gx. split; [intros E; exact (HX E)|].
    unfold Defl6x_T0.hstr_okx, DeflateHdrpDef.hstr_ok in *.
    split; intros E; [specialize (HN E) | specialize (HC E)].
    - destruct (gzh_name gzh); [rewrite nul_hstr; exact HN | exact HN].
    - destruct (gzh_comment gzh); [rewrite nul_hstr; exact HC | exact HC].
  Qed.
End HP.
