(** * Bridge.IRelCallE — J2-M4 (b): deflate()'s entry drain between calls (            ,           ; WIP)

    Between calls the queue may hold bytes and the symbol buffer may be non-empty.  With bi_valid <= 7 (em_core's
    [ec_biv], kept by [em_core_b]) the entry's flush_pending emits no bits, so it moves only the queue counters and
    the stream: [fp_facts7].  Then [em_core_b] survives the drain ([em_core_b_fp]), a drain that empties the queue
    gives [em_inv] back ([em_inv_of_b_drained]), and the relation survives it whatever the symbol buffer holds
    ([dst_flush_pending_b]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState Trees DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl plain_halts.Bridge.S5Fields asan_agrees.Bridge.BrFlush asan_agrees.Bridge.IRelCall asan_agrees.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefs BrDFlush.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Lemma fp_noflush_bits : forall s, 0 <= DS.ds_bi_valid s <= 7 -> DT.bi_flush s = s.
Proof.
  intros s H. unfold DT.bi_flush. cbv zeta.
  destruct (Z.eqb_spec (DS.ds_bi_valid s) 16); [lia|].
  destruct (Z.leb_spec 8 (DS.ds_bi_valid s)); [lia|]. reflexivity.
Qed.

Lemma fp_facts7 : forall s,
  0 <= DS.ds_bi_valid s <= 7 -> 0 <= DS.ds_pending_out s -> 0 <= DS.ds_pending s < 2 ^ 32 ->
  (DS.ds_pending s = 0 -> DS.ds_pending_out s = 0) ->
  0 <= DS.cs_avail_out (DS.ds_strm s) -> 0 <= DS.cs_total_out (DS.ds_strm s) ->
  DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) < 2 ^ 64 ->
  DS.ds_pending_buf (DL.flush_pending s) = DS.ds_pending_buf s
  /\ DS.ds_bi_valid (DL.flush_pending s) = DS.ds_bi_valid s /\ DS.ds_bi_buf (DL.flush_pending s) = DS.ds_bi_buf s
  /\ 0 <= DS.ds_pending_out (DL.flush_pending s) /\ 0 <= DS.ds_pending (DL.flush_pending s)
  /\ DS.ds_pending_out (DL.flush_pending s) + DS.ds_pending (DL.flush_pending s)
     <= DS.ds_pending_out s + DS.ds_pending s
  /\ 0 <= DS.cs_avail_out (DS.ds_strm (DL.flush_pending s)) <= DS.cs_avail_out (DS.ds_strm s)
  /\ DS.cs_total_out (DS.ds_strm (DL.flush_pending s)) + DS.cs_avail_out (DS.ds_strm (DL.flush_pending s))
     = DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s)
  /\ (DS.cs_avail_out (DS.ds_strm (DL.flush_pending s)) <> 0 ->
      DS.ds_pending (DL.flush_pending s) = 0 /\ DS.ds_pending_out (DL.flush_pending s) = 0)
  /\ (DS.ds_pending (DL.flush_pending s) = 0 -> DS.ds_pending_out (DL.flush_pending s) = 0).
Proof.
  intros s Hbv Hpo Hp H0 Ha Ht Hta.
  unfold DL.flush_pending, DT.tr_flush_bits. rewrite (fp_noflush_bits s Hbv). cbv zeta.
  rewrite (wrap32_id (DS.ds_pending s)) by lia.
  destruct (Z.ltb_spec (DS.cs_avail_out (DS.ds_strm s)) (DS.ds_pending s)) as [Hlt|Hge].
  - destruct (Z.eqb_spec (DS.cs_avail_out (DS.ds_strm s)) 0) as [E0|E0].
    + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [lia|]. split; [lia|]. split; [intros H; exfalso; exact (H E0)| exact H0].
    + replace (Z.ltb (DS.cs_avail_out (DS.ds_strm s)) (DS.ds_pending s)) with true
        by (symmetry; apply Z.ltb_lt; lia).
      replace (Z.eqb (DS.cs_avail_out (DS.ds_strm s)) 0) with false by (symmetry; apply Z.eqb_neq; exact E0).
      cbv iota.
      autorewrite with s5f_pending s5f_strm s5f_pending_out s5c_emit s5c_avail_out s5c_total_out.
      replace (Z.eqb (DS.ds_pending s - DS.cs_avail_out (DS.ds_strm s)) 0) with false
        by (symmetry; apply Z.eqb_neq; lia).
      cbv iota.
      rewrite (wrap64_id (DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s))) by lia.
      autorewrite with s5f_pending s5f_strm s5f_pending_out s5c_emit s5c_avail_out s5c_total_out.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [lia|]. split; [lia|]. split; intros; lia.
  - destruct (Z.eqb_spec (DS.ds_pending s) 0) as [E0|E0].
    + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [lia|]. split; [lia|]. split; [intros _; split; [exact E0| exact (H0 E0)]| exact H0].
    + replace (Z.ltb (DS.cs_avail_out (DS.ds_strm s)) (DS.ds_pending s)) with false
        by (symmetry; apply Z.ltb_ge; lia).
      replace (Z.eqb (DS.ds_pending s) 0) with false by (symmetry; apply Z.eqb_neq; exact E0).
      cbv iota.
      autorewrite with s5f_pending s5f_strm s5f_pending_out s5c_emit s5c_avail_out s5c_total_out.
      replace (DS.ds_pending s - DS.ds_pending s) with 0 by lia. cbn [Z.eqb]. cbv iota.
      autorewrite with s5f_pending_out s5f_pending s5f_strm s5c_avail_out s5c_total_out.
      rewrite (wrap64_id (DS.cs_total_out (DS.ds_strm s) + DS.ds_pending s)) by lia.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [lia|]. split; [lia|]. split; intros; lia.
Qed.

(** With bi_valid <= 7 the drain changes, besides the queue counters, only the stream. *)
Lemma fp_strm_eq : forall s, 0 <= DS.ds_bi_valid s <= 7 -> 0 <= DS.ds_pending_out s -> 0 <= DS.ds_pending s < 2 ^ 32 ->
  (DS.ds_pending s = 0 -> DS.ds_pending_out s = 0) ->
  0 <= DS.cs_avail_out (DS.ds_strm s) -> 0 <= DS.cs_total_out (DS.ds_strm s) ->
  DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) < 2 ^ 64 ->
  DS.set_pending (DS.set_pending_out (DL.flush_pending s) 0) 0
  = DS.set_strm (DS.set_pending (DS.set_pending_out s 0) 0) (DS.ds_strm (DL.flush_pending s)).
Proof.
  intros s Hbv Hpo Hp H0 Ha Ht Hta.
  destruct (fp_facts7 s Hbv Hpo Hp H0 Ha Ht Hta) as (P1 & P2 & P3 & _).
  rewrite (flush_pending_shape s) at 1. unfold bw6. rewrite P1, P2, P3. reflexivity.
Qed.

Lemma em_inv_set_strm_g : forall z st, em_inv_w z ->
  DS.cs_data_type st = DS.cs_data_type (DS.ds_strm z) ->
  0 <= DS.cs_total_out st -> 0 <= DS.cs_avail_out st < 2 ^ 32 ->
  DS.cs_total_out st + DS.cs_avail_out st + arr_len (DS.ds_pending_buf z) < 2 ^ 64 ->
  em_inv_w (DS.set_strm z st).
Proof.
  intros z st [H Hn] Hdt Ht Ha Hr. split; [|exact Hn].
  destruct H. constructor; autorewrite with s5f_strm.
  all: first [ assumption | lia | (rewrite Hdt; assumption) | match goal with Hx : _ |- _ => exact Hx end ].
Qed.
(* Corollary of the general lemma above. *)
Lemma em_inv_set_strm : forall z st, em_inv z ->
  DS.cs_data_type st = DS.cs_data_type (DS.ds_strm z) ->
  0 <= DS.cs_total_out st -> 0 <= DS.cs_avail_out st < 2 ^ 32 ->
  DS.cs_total_out st + DS.cs_avail_out st + arr_len (DS.ds_pending_buf z) < 2 ^ 64 ->
  em_inv (DS.set_strm z st).
Proof.
  intros z st He D T A R. apply em_inv_of_w; [exact (proj1 (ec_lbs _ (proj1 He))) |].
  exact (em_inv_set_strm_g z st (em_inv_w_of z He) D T A R).
Qed.

(** [em_core_b] survives the entry drain. *)
(** [em_core_b_w] survives the entry drain. *)
Lemma em_core_b_fp_g : forall s, em_core_b_w s -> em_core_b_w (DL.flush_pending s).
Proof.
  intros s [Hc (Q1 & Q2 & Q3 & Q4)].
  pose proof Hc as [Hc0 _].
  assert (Hbv : 0 <= DS.ds_bi_valid s <= 7) by exact (ecw_biv _ Hc0).
  assert (Ha : 0 <= DS.cs_avail_out (DS.ds_strm s) < 2 ^ 32) by exact (ecw_aout _ Hc0).
  assert (Ht : 0 <= DS.cs_total_out (DS.ds_strm s)) by exact (ecw_tout _ Hc0).
  assert (Hr : DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) + arr_len (DS.ds_pending_buf s) < 2 ^ 64)
    by exact (ecw_room _ Hc0).
  assert (Hpbl : arr_len (DS.ds_pending_buf s) = DS.ds_lit_bufsize s * 4) by exact (ecw_pbl _ Hc0).
  assert (Hlbs : 128 <= DS.ds_lit_bufsize s <= 32768) by exact (ecw_lbs _ Hc0).
  destruct (fp_facts7 s Hbv Q1 ltac:(lia) Q4 ltac:(lia) Ht ltac:(lia))
    as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10).
  destruct (flush_pending_strm_in s) as (_ & _ & _ & _ & _ & S6).
  constructor.
  - rewrite (fp_strm_eq s Hbv Q1 ltac:(lia) Q4 ltac:(lia) Ht ltac:(lia)).
    apply em_inv_set_strm_g; [exact Hc | exact S6 | lia | lia |].
    change (arr_len (DS.ds_pending_buf (DS.set_pending (DS.set_pending_out s 0) 0))) with (arr_len (DS.ds_pending_buf s)).
    lia.
  - rewrite P1. split; [exact P4|]. split; [exact P5|]. split; [lia| exact P10].
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_fp : forall s, em_core_b s -> em_core_b (DL.flush_pending s).
Proof.
  intros s B.
  assert (L : DS.ds_lit_bufsize (DL.flush_pending s) = DS.ds_lit_bufsize s).
  { unfold DL.flush_pending, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Trees.tr_flush_bits, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Trees.bi_flush. cbv zeta.
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end; cbv iota); reflexivity. }
  apply em_core_b_of_w; [rewrite L; exact (proj1 (ec_lbs _ (proj1 (eb_core _ B)))) |].
  exact (em_core_b_fp_g s (em_core_b_to_w s B)).
Qed.

(** A drain that empties the queue gives [em_inv] back. *)
(** A drain that empties the queue gives [em_inv_w] back. *)
Lemma em_inv_of_b_drained_g : forall s, em_core_b_w s -> DS.ds_pending s = 0 -> em_inv_w s.
Proof.
  intros s [Hc (Q1 & Q2 & Q3 & Q4)] Hp. pose proof (Q4 Hp) as Hpo.
  assert (E : DS.set_pending (DS.set_pending_out s 0) 0 = s).
  { destruct s. cbn [DS.ds_pending DS.ds_pending_out] in Hp, Hpo. subst. reflexivity. }
  rewrite E in Hc. exact Hc.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_inv_of_b_drained : forall s, em_core_b s -> DS.ds_pending s = 0 -> em_inv s.
Proof.
  intros s B P. apply em_inv_of_w; [exact (proj1 (ec_lbs _ (proj1 (eb_core _ B)))) |].
  exact (em_inv_of_b_drained_g s (em_core_b_to_w s B) P).
Qed.

(** [BrDFlush.dst_flush_pending] whatever the symbol buffer holds, when the drain emits no bits. *)
Theorem dst_flush_pending_b : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> flush_room s -> fp_ok s ->
  0 <= DS.ds_bi_valid s <= 7 -> 0 <= DS.ds_pending_out s -> 0 <= DS.ds_pending s < 2 ^ 32 ->
  (DS.ds_pending s = 0 -> DS.ds_pending_out s = 0) ->
  DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) < 2 ^ 64 ->
  dst_rel (DL.flush_pending s) (RD.flush_pending t) pre_out pre_in.
Proof.
  intros s t pre_out pre_in Hrel Hfr Hok Hbv Hpo Hp H0 Hta.
  pose proof Hok as (Ha & _ & Ht & _).
  destruct (fp_facts7 s Hbv Hpo Hp H0 Ha Ht Hta) as (P1 & P2 & P3 & P4 & P5 & P6 & _).
  pose proof Hrel as (Hg & Hl & Hb & Hs & Ht' & Hm).
  pose proof Hm as Hm'. unfold strm_rel in Hm'. cbv zeta in Hm'.
  destruct Hm' as (_ & _ & _ & _ & _ & _ & Hout & Hav & _ & Htot & _).
  destruct (br_flush_pending s t pre_out (conj Hb (conj Hout (conj Hav Htot))) Hfr Hok)
    as (Hb' & Hout' & Hav' & Htot').
  destruct (rt_flush_pending_frame t) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 &
                                          F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22).
  pose proof (flush_pending_pb_len s) as PL.
  destruct (flush_pending_strm_in s) as (S1 & S2 & S3 & S4 & S5' & S6).
  unfold dst_rel. split; [|split; [|split; [|split; [|split]]]].
  - unfold geom_rel in *. cbv zeta in *. rewrite F1, F2, F3, F4, PL.
    rewrite flush_pending_shape. bw6_fields. exact Hg.
  - unfold lz_rel in *. cbv zeta in *. rewrite F5. rewrite flush_pending_shape. bw6_fields. exact Hl.
  - exact Hb'.
  - destruct Hs as (Hsn0 & Hsr & Hsb & Hsz & Hov). unfold sym_rel. cbv zeta.
    rewrite F18, F19, PL. rewrite (flush_pending_shape s). bw6_fields.
    split; [exact Hsn0|]. split; [lia|].
    split.
    + intros i Hi. rewrite <- (Hsb i Hi). unfold DS.sym_buf_get. bw6_fields. rewrite P1. reflexivity.
    + split; [exact Hsz|]. intros Hpos. pose proof (Hov Hpos). lia.
  - unfold tree_rel in *. cbv zeta in *.
    rewrite F11, F12, F13, F14, F15, F16, F17, F20, F21, F22.
    rewrite flush_pending_shape. bw6_fields. exact Ht'.
  - unfold strm_rel in *. cbv zeta in *.
    destruct Hm as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12).
    rewrite S1, S2, S3, S4, S5', S6, F6, F7, F8, F9, F10.
    split; [exact M1|]. split; [exact M2|]. split; [exact M3|]. split; [exact M4|].
    repeat split; assumption.
Qed.

(** Stores em_core does not read keep [em_core_b]. *)
(** Stores em_core_w does not read keep [em_core_b_w]. *)
Lemma em_core_b_set_last_flush_g : forall u v, em_core_b_w u -> em_core_b_w (DS.set_last_flush u v).
Proof.
  intros u v [[Hc Hn] Hq]. constructor.
  - split; [|exact Hn]. destruct Hc. constructor.
    all: first [ assumption | match goal with Hx : _ |- _ => exact Hx end ].
  - exact Hq.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_set_last_flush : forall u v, em_core_b u -> em_core_b (DS.set_last_flush u v).
Proof.
  intros u v B. apply em_core_b_of_w; [exact (proj1 (ec_lbs _ (proj1 (eb_core _ B)))) |].
  exact (em_core_b_set_last_flush_g u v (em_core_b_to_w u B)).
Qed.

Lemma em_core_b_set_status_g : forall u v, em_core_b_w u -> em_core_b_w (DS.set_status u v).
Proof.
  intros u v [[Hc Hn] Hq]. constructor.
  - split; [|exact Hn]. destruct Hc. constructor.
    all: first [ assumption | match goal with Hx : _ |- _ => exact Hx end ].
  - exact Hq.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_set_status : forall u v, em_core_b u -> em_core_b (DS.set_status u v).
Proof.
  intros u v B. apply em_core_b_of_w; [exact (proj1 (ec_lbs _ (proj1 (eb_core _ B)))) |].
  exact (em_core_b_set_status_g u v (em_core_b_to_w u B)).
Qed.

Lemma em_core_b_set_adler_g : forall u a, em_core_b_w u -> em_core_b_w (DS.set_strm u (DS.cset_adler (DS.ds_strm u) a)).
Proof.
  intros u a [[Hc Hn] Hq]. constructor.
  - split; [|exact Hn]. destruct Hc. constructor.
    all: first [ assumption | match goal with Hx : _ |- _ => exact Hx end ].
  - exact Hq.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_set_adler : forall u a, em_core_b u -> em_core_b (DS.set_strm u (DS.cset_adler (DS.ds_strm u) a)).
Proof.
  intros u a B. apply em_core_b_of_w; [exact (proj1 (ec_lbs _ (proj1 (eb_core _ B)))) |].
  exact (em_core_b_set_adler_g u a (em_core_b_to_w u B)).
Qed.

(** The zlib header's bytes, at INIT with no symbols: a byte into the queue keeps [em_core_b] (the symbol area is
    empty, so nothing that reads it changes). *)
(** The zlib header's bytes, at INIT with no symbols: a byte into the queue keeps [em_core_b_w] (the symbol area is
    empty, so nothing that reads it changes). *)
Lemma em_inv_set_pb0_g : forall z pb, em_inv_w z -> DS.ds_sym_next z = 0 -> arr_len pb = arr_len (DS.ds_pending_buf z) ->
  (forall i, 0 <= i < arr_len pb -> 0 <= arr_get pb i < 256) -> em_inv_w (DS.set_pending_buf z pb).
Proof.
  intros z pb [H Hn] Hsn Hl Hb. split; [|exact Hn].
  destruct H. constructor.
  - exact ecw_level.
  - exact ecw_strategy.
  - exact ecw_dt.
  - exact ecw_lbs.
  - exact ecw_lbs2.
  - autorewrite with s5f_pending_buf. rewrite Hl. exact ecw_pbl.
  - exact ecw_symend.
  - exact ecw_pending.
  - exact ecw_pout.
  - exact ecw_biv.
  - exact ecw_bib.
  - autorewrite with s5f_pending_buf. exact Hb.
  - exact ecw_tout.
  - exact ecw_aout.
  - autorewrite with s5f_pending_buf. rewrite Hl. exact ecw_room.
  - exact ecw_sn.
  - exact ecw_nsym.
  - intros j Hj. exfalso. unfold DO.nsym in Hj. autorewrite with s5f_pending_buf in Hj. rewrite Hsn in Hj.
    cbn in Hj. lia.
  - unfold DO.freq_hist, DO.nsym in *. autorewrite with s5f_pending_buf. rewrite Hsn in *.
    change (Z.to_nat (0 / 3)) with 0%nat in *. cbn [RefDeflSafeZ.zsum] in *. exact ecw_hist.
  - exact ecw_optlen.
  - exact ecw_statlen.
  - exact ecw_tl.
  - exact ecw_fc.
  - exact ecw_dl.
  - exact ecw_depth.
  - exact ecw_blc.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_inv_set_pb0 : forall z pb, em_inv z -> DS.ds_sym_next z = 0 -> arr_len pb = arr_len (DS.ds_pending_buf z) ->
  (forall i, 0 <= i < arr_len pb -> 0 <= arr_get pb i < 256) -> em_inv (DS.set_pending_buf z pb).
Proof.
  intros z pb He S L B. apply em_inv_of_w; [exact (proj1 (ec_lbs _ (proj1 He))) |].
  exact (em_inv_set_pb0_g z pb (em_inv_w_of z He) S L B).
Qed.

Lemma em_core_b_put_byte_g : forall s c, em_core_b_w s -> DS.ds_sym_next s = 0 -> DS.ds_pending_out s = 0 ->
  DS.ds_pending s + 1 <= arr_len (DS.ds_pending_buf s) -> em_core_b_w (DS.put_byte s c).
Proof.
  intros s c [Hc (Q1 & Q2 & Q3 & Q4)] Hsn Hpo Hroom.
  assert (E : DS.set_pending (DS.set_pending_out (DS.put_byte s c) 0) 0
              = DS.set_pending_buf (DS.set_pending (DS.set_pending_out s 0) 0)
                                   (arr_set (DS.ds_pending_buf s) (DS.ds_pending s) (wrap8 c))) by reflexivity.
  constructor.
  - rewrite E. apply em_inv_set_pb0_g; [exact Hc | exact Hsn | apply arr_len_set |].
    intros i Hi. rewrite arr_len_set in Hi. rewrite arr_get_set.
    destruct ((DS.ds_pending s =? i) && arr_inb (DS.ds_pending_buf s) (DS.ds_pending s)); [apply wrap8_range|].
    destruct Hc as [Hc0 _]. exact (ecw_pbb _ Hc0 i Hi).
  - unfold DS.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_out s5f_pending_buf. rewrite arr_len_set.
    split; [lia|]. split; [lia|]. split; [lia|]. intros F. lia.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_put_byte : forall s c, em_core_b s -> DS.ds_sym_next s = 0 -> DS.ds_pending_out s = 0 ->
  DS.ds_pending s + 1 <= arr_len (DS.ds_pending_buf s) -> em_core_b (DS.put_byte s c).
Proof.
  intros s c B S P R. apply em_core_b_of_w; [exact (proj1 (ec_lbs _ (proj1 (eb_core _ B)))) |].
  exact (em_core_b_put_byte_g s c (em_core_b_to_w s B) S P R).
Qed.

Lemma psm_facts : forall s b,
  DS.ds_sym_next (DL.putShortMSB s b) = DS.ds_sym_next s /\ DS.ds_pending_out (DL.putShortMSB s b) = DS.ds_pending_out s
  /\ DS.ds_pending (DL.putShortMSB s b) = DS.ds_pending s + 2
  /\ arr_len (DS.ds_pending_buf (DL.putShortMSB s b)) = arr_len (DS.ds_pending_buf s)
  /\ DS.ds_strstart (DL.putShortMSB s b) = DS.ds_strstart s.
Proof.
  intros s b. unfold DL.putShortMSB, DS.put_byte. cbv zeta.
  autorewrite with s5f_pending s5f_pending_buf. rewrite !arr_len_set.
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; reflexivity.
Qed.

Lemma em_core_b_psm_g : forall s b, em_core_b_w s -> DS.ds_sym_next s = 0 -> DS.ds_pending_out s = 0 ->
  DS.ds_pending s + 2 <= arr_len (DS.ds_pending_buf s) -> em_core_b_w (DL.putShortMSB s b).
Proof.
  intros s b B Hsn Hpo Hroom. unfold DL.putShortMSB. cbv zeta.
  apply em_core_b_put_byte_g.
  - apply em_core_b_put_byte_g; [exact B | exact Hsn | exact Hpo | lia].
  - exact Hsn.
  - exact Hpo.
  - unfold DS.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_buf. rewrite arr_len_set. lia.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_psm : forall s b, em_core_b s -> DS.ds_sym_next s = 0 -> DS.ds_pending_out s = 0 ->
  DS.ds_pending s + 2 <= arr_len (DS.ds_pending_buf s) -> em_core_b (DL.putShortMSB s b).
Proof.
  intros s b B S P R. apply em_core_b_of_w; [exact (proj1 (ec_lbs _ (proj1 (eb_core _ B)))) |].
  exact (em_core_b_psm_g s b (em_core_b_to_w s B) S P R).
Qed.

(** The zlib header (written at INIT, no symbols yet) leaves the state in [em_core_b]. *)
(** The zlib header (written at INIT, no symbols yet) leaves the state in [em_core_b_w]. *)
Lemma em_core_b_hdr_g : forall s, em_inv_w s -> DS.ds_sym_next s = 0 -> em_core_b_w (fst (SDfl.deflate_zlib_header s)).
Proof.
  intros s He Hsn. pose proof He as [Hc _].
  pose proof (ecw_pending _ Hc) as Hp. pose proof (ecw_pout _ Hc) as Hpo.
  pose proof (ecw_pbl _ Hc) as Hpbl. pose proof (ecw_lbs _ Hc) as Hlbs.
  pose proof (em_core_b_of_g s He) as B0.
  unfold SDfl.deflate_zlib_header. cbv zeta.
  match goal with |- context [DL.putShortMSB s ?b] =>
    pose proof (em_core_b_psm_g s b B0 Hsn Hpo ltac:(lia)) as B1;
    destruct (psm_facts s b) as (F1 & F2 & F3 & F4 & F5);
    set (s1 := DL.putShortMSB s b) in * end.
  rewrite F5.
  destruct (negb (DS.ds_strstart s =? 0)).
  - match goal with |- context [DL.putShortMSB (DL.putShortMSB s1 ?b2) ?b3] =>
      pose proof (em_core_b_psm_g s1 b2 B1 ltac:(rewrite F1; exact Hsn) ltac:(rewrite F2; exact Hpo)
                    ltac:(rewrite F3, F4; lia)) as B2;
      destruct (psm_facts s1 b2) as (G1 & G2 & G3 & G4 & G5);
      pose proof (em_core_b_psm_g (DL.putShortMSB s1 b2) b3 B2 ltac:(rewrite G1, F1; exact Hsn)
                    ltac:(rewrite G2, F2; exact Hpo) ltac:(rewrite G3, G4, F3, F4; lia)) as B3;
      set (s3 := DL.putShortMSB (DL.putShortMSB s1 b2) b3) in * end.
    match goal with |- context [DL.flush_pending (DS.set_status (DS.set_strm s3 (DS.cset_adler (DS.ds_strm s3) ?a)) ?st)] =>
      pose proof (em_core_b_fp_g _ (em_core_b_set_status_g _ st (em_core_b_set_adler_g s3 a B3))) as BF end.
    match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst];
      [exact (em_core_b_set_last_flush_g _ (-1) BF) | exact BF].
  - match goal with |- context [DL.flush_pending (DS.set_status (DS.set_strm s1 (DS.cset_adler (DS.ds_strm s1) ?a)) ?st)] =>
      pose proof (em_core_b_fp_g _ (em_core_b_set_status_g _ st (em_core_b_set_adler_g s1 a B1))) as BF end.
    match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst];
      [exact (em_core_b_set_last_flush_g _ (-1) BF) | exact BF].
Qed.
(* Proved directly: its old floor needs lit_bufsize kept through the zlib header's whole chain. *)
Lemma em_core_b_hdr : forall s, em_inv s -> DS.ds_sym_next s = 0 -> em_core_b (fst (SDfl.deflate_zlib_header s)).
Proof.
  intros s He Hsn. pose proof He as [Hc _].
  pose proof (ec_pending _ Hc) as Hp. pose proof (ec_pout _ Hc) as Hpo.
  pose proof (ec_pbl _ Hc) as Hpbl. pose proof (ec_lbs _ Hc) as Hlbs.
  pose proof (em_core_b_of s He) as B0.
  unfold SDfl.deflate_zlib_header. cbv zeta.
  match goal with |- context [DL.putShortMSB s ?b] =>
    pose proof (em_core_b_psm s b B0 Hsn Hpo ltac:(lia)) as B1;
    destruct (psm_facts s b) as (F1 & F2 & F3 & F4 & F5);
    set (s1 := DL.putShortMSB s b) in * end.
  rewrite F5.
  destruct (negb (DS.ds_strstart s =? 0)).
  - match goal with |- context [DL.putShortMSB (DL.putShortMSB s1 ?b2) ?b3] =>
      pose proof (em_core_b_psm s1 b2 B1 ltac:(rewrite F1; exact Hsn) ltac:(rewrite F2; exact Hpo)
                    ltac:(rewrite F3, F4; lia)) as B2;
      destruct (psm_facts s1 b2) as (G1 & G2 & G3 & G4 & G5);
      pose proof (em_core_b_psm (DL.putShortMSB s1 b2) b3 B2 ltac:(rewrite G1, F1; exact Hsn)
                    ltac:(rewrite G2, F2; exact Hpo) ltac:(rewrite G3, G4, F3, F4; lia)) as B3;
      set (s3 := DL.putShortMSB (DL.putShortMSB s1 b2) b3) in * end.
    match goal with |- context [DL.flush_pending (DS.set_status (DS.set_strm s3 (DS.cset_adler (DS.ds_strm s3) ?a)) ?st)] =>
      pose proof (em_core_b_fp _ (em_core_b_set_status _ st (em_core_b_set_adler s3 a B3))) as BF end.
    match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst];
      [exact (em_core_b_set_last_flush _ (-1) BF) | exact BF].
  - match goal with |- context [DL.flush_pending (DS.set_status (DS.set_strm s1 (DS.cset_adler (DS.ds_strm s1) ?a)) ?st)] =>
      pose proof (em_core_b_fp _ (em_core_b_set_status _ st (em_core_b_set_adler s1 a B1))) as BF end.
    match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst];
      [exact (em_core_b_set_last_flush _ (-1) BF) | exact BF].
Qed.
