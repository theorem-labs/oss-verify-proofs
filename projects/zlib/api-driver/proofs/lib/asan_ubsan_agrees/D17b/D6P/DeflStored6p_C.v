(*         (Part D, the plain twins,           ): the SAFE bridge for deflate_stored on the dsl PLAIN image (D6P):
   [stored_safe6p ds flush] (what DeflStored6p_B.deflate_stored_run6p_ok asks of the model) from the stored-call
   invariant DeflInvStored.dsr0 at the call, a flush in 0..5 and ds_wrap in 0..2 (raw, zlib, and since        's E14c
   gzip: the inlined read_buf's crc32 branches in DeflStored6p_3 / _7). D6U/DeflStored6u_C's proof on the P
   walk's names (                 the P walk's model-side definitions are D6U's text under P names), so the copy loop's
   facts come trip by trip from DeflInvStored.strip_run, the used / mid / fin facts from sused_run / smid_run / sfin_run.
   NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz DeflateBlk SendModel AdlerModel DeflateInv DeflateInvKeep DeflInvStored
  RefFlushPend1 RefDeflStored2 RefDeflStored3 RefDeflStored4 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvFw RefDeflateHdr4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FlushPend6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require DeflStored6p_3 DeflStored6p_3b DeflStored6p_4 DeflStored6p_5
  DeflStored6p_6 DeflStored6p_7 DeflStored6p_8 DeflStored6p_9 DeflStored6p_B.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(* ------------------------------------------------------------------ *)
(* model helpers                                                       *)
(* ------------------------------------------------------------------ *)

Lemma s4_keep : forall (b : bool) s3 L,
  ds_wrap (if b then awpost s3 L else s3) = ds_wrap s3
  /\ cs_adler (ds_strm (if b then awpost s3 L else s3)) = cs_adler (ds_strm s3).
Proof. intros [] s3 L; split; reflexivity. Qed.

Lemma rb_wrap : forall s n, 0 < n <= cs_avail_in (ds_strm s) -> ds_wrap (rbpost s n) = ds_wrap s.
Proof. intros s n Hn. destruct (rbpost_shape s n Hn) as (st' & E & _). rewrite E. reflexivity. Qed.

(* the trip's end state keeps ds_wrap (stated on the trip's shape, any copy branch) *)
Lemma strip_shape_wrap : forall (b : bool) (s3 : deflate_state) L len,
  ((if b then len - L else len) <> 0 -> (if b then len - L else len) <= cs_avail_in (ds_strm (if b then awpost s3 L else s3))) ->
  0 <= (if b then len - L else len) ->
  ds_wrap (if negb ((if b then len - L else len) =? 0) then rbpost (if b then awpost s3 L else s3) (if b then len - L else len)
           else (if b then awpost s3 L else s3)) = ds_wrap s3.
Proof.
  intros b s3 L len H1 H2.
  destruct (Z.eqb_spec (if b then len - L else len) 0) as [E|E]; cbn [negb].
  - exact (proj1 (s4_keep b s3 L)).
  - rewrite rb_wrap by (split; [lia | exact (H1 E)]). exact (proj1 (s4_keep b s3 L)).
Qed.

(* the stored block's header, its 4 length bytes and the flush keep ds_wrap and the check value *)
Lemma trip_keep : forall X l, cty X -> 0 <= ds_bi_valid X <= 16 -> 0 <= ds_bi_buf X < 2 ^ 16 -> 0 <= ds_pending X -> 0 <= l <= 1 ->
  ds_wrap (flush_pending (hdr4 (tr_stored_block X None 0 l) (slen X))) = ds_wrap X
  /\ cs_adler (ds_strm (flush_pending (hdr4 (tr_stored_block X None 0 l) (slen X)))) = cs_adler (ds_strm X).
Proof.
  intros X l CT Hbv Hbb Hp Hl.
  destruct (tsb0_facts X l CT Hbv Hbb Hp Hl) as (CT1 & EP1 & _).
  destruct (hdr4_facts (tr_stored_block X None 0 l) (slen X) CT1) as (_ & EP2 & _ & _ & _ & ES2 & _).
  pose proof (ep_kp _ _ EP1) as K1. pose proof (ep_kp _ _ EP2) as K2.
  destruct (RefDeflateHdr4.flush_pending_keeps (hdr4 (tr_stored_block X None 0 l) (slen X)))
    as (_ & _ & _ & W3 & _ & _ & _ & _ & _ & _ & A3 & _).
  rewrite W3, A3, ES2, (kp_wrap _ _ K2), (kp_wrap _ _ K1), (kp_strm _ _ K1). split; reflexivity.
Qed.

Lemma hstop_false : forall ds flush X, DeflStored6p_3b.hstop ds flush X = false -> hdrb X <= cs_avail_out (ds_strm X).
Proof.
  intros ds flush X H. unfold DeflStored6p_3b.hstop in H. apply orb_false_iff in H as [H _]. apply Z.ltb_ge in H. exact H.
Qed.

Lemma hlast_rng : forall flush X, 0 <= DeflStored6p_3b.hlast flush X <= 1.
Proof.
  intros flush X. unfold DeflStored6p_3b.hlast, slast.
  destruct (flush =? 4); [destruct (sall X)|]; lia.
Qed.

Lemma uslide_wrap : forall X, ds_wrap (DeflStored6p_5.USLIDE X) = ds_wrap X.
Proof.
  intros X. unfold DeflStored6p_5.USLIDE. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma used_wrap : forall X u, ds_wrap (deflate_stored_used X u) = ds_wrap X.
Proof.
  intros X u. rewrite DeflStored6p_5.dsu_split. unfold DeflStored6p_5.DSU, DeflStored6p_4.e9_st, DeflStored6p_5.SBS.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [reflexivity | exact (uslide_wrap X)].
Qed.

(* read_buf into the window, as the walk's MRD and as the model's rbw *)
Lemma mrd_rbw : forall Y h, 0 <= h -> 0 <= cs_avail_in (ds_strm Y) ->
  DeflStored6p_7.MRD Y (DeflStored6p_6.m3_have Y h)
  = (if negb ((if cs_avail_in (ds_strm Y) <? h then cs_avail_in (ds_strm Y) else h) =? 0)
     then rbw Y (if cs_avail_in (ds_strm Y) <? h then cs_avail_in (ds_strm Y) else h) else Y).
Proof.
  intros Y h Hh Ha. unfold DeflStored6p_7.MRD, DeflStored6p_6.m3_have.
  destruct (Z.eqb_spec (if cs_avail_in (ds_strm Y) <? h then cs_avail_in (ds_strm Y) else h) 0) as [E|E];
    cbn [negb]; [reflexivity|].
  apply rbw_eq; destruct (Z.ltb_spec (cs_avail_in (ds_strm Y)) h); cbv beta iota in *; lia.
Qed.

(* the state deflate_stored_fin starts from: the walk's MIDS is the model's mid_post *)
Lemma mids_post : forall X, 0 <= ds_window_size X - ds_strstart X -> ds_window_size X - ds_strstart X + ds_w_size X < 2 ^ 32 ->
  0 <= ds_w_size X -> 0 <= cs_avail_in (ds_strm X) -> DeflStored6p_7.MIDS X = mid_post X.
Proof.
  intros X H1 H2 H3 H4.
  assert (Eh : DeflStored6p_6.mhave X = mid_hv X) by (unfold DeflStored6p_6.mhave, mid_hv; apply wrap32_id; lia).
  assert (Ec : DeflStored6p_7.MSC X = mid_c X) by (unfold DeflStored6p_7.MSC, mid_c; rewrite Eh; reflexivity).
  unfold DeflStored6p_7.MIDS. rewrite Ec, Eh. unfold mid_post, mid_n, mid_hv2, mid_s2.
  destruct (mid_c X).
  - rewrite slide_eq, (wrap32_id (mid_hv X + ds_w_size X)) by (unfold mid_hv; lia).
    cbv beta iota. rewrite mrd_rbw; [reflexivity | unfold mid_hv; lia | rewrite strm_slide2; exact H4].
  - cbv beta iota. rewrite mrd_rbw; [reflexivity | unfold mid_hv; lia | exact H4].
Qed.

(* the fin's tests and block, as the walk names them and as the model does *)
Lemma fin_names : forall flush Y, 0 <= ds_strstart Y - ds_block_start Y < 2 ^ 32 ->
  DeflStored6p_9.FLEN Y = tlen Y
  /\ DeflStored6p_9.FCOND flush Y = (tcond1 Y || tcond2 flush Y)
  /\ DeflStored6p_9.FTSB flush Y = tr_stored_block Y (Some (ds_block_start Y)) (tlen Y) (tlast flush Y).
Proof.
  intros flush Y Hr.
  assert (E1 : DeflStored6p_9.FLEFT Y = tleft Y) by (unfold DeflStored6p_9.FLEFT, tleft; apply wrap32_id; exact Hr).
  assert (E2 : DeflStored6p_8.m6_h Y = thave Y)
    by (unfold DeflStored6p_8.m6_h, DeflStored6p_8.m6_hh, thave; rewrite hdrb_model; reflexivity).
  assert (E3 : DeflStored6p_9.FLEN Y = tlen Y) by (unfold DeflStored6p_9.FLEN, tlen; rewrite E1, E2; reflexivity).
  assert (E4 : DeflStored6p_9.FLAST flush Y = tlast flush Y) by (unfold DeflStored6p_9.FLAST, tlast; rewrite E3, E1; reflexivity).
  split; [exact E3|]. split.
  - unfold DeflStored6p_9.FCOND, tcond1, tcond2, tmb. rewrite E1, E2. reflexivity.
  - unfold DeflStored6p_9.FTSB. rewrite E3, E4. reflexivity.
Qed.

Lemma hw_fields : forall s,
  ds_pending_buf_size (hwpost s) = ds_pending_buf_size s /\ ds_strstart (hwpost s) = ds_strstart s
  /\ ds_window (hwpost s) = ds_window s.
Proof. intros s. unfold hwpost. destruct (ds_high_water s <? ds_strstart s); repeat split; reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* the bridge, over the stored-call invariant                          *)
(* ------------------------------------------------------------------ *)

Section Bridge.
Variables (ws hs PBL ILEN OCAP tot0 : Z).
Local Notation DSR0 := (dsr0 ws hs PBL ILEN OCAP tot0).

Lemma dfacts : forall s, DSR0 s ->
  cty s /\ dcall ILEN OCAP tot0 s /\ ds_w_size s = ws /\ ds_lit_bufsize s * 4 = PBL /\ 0 <= ds_wrap s /\ ds_pending s = 0.
Proof.
  intros s [[_ I CL Ews _ Epbl _ Ewr _] P0 _].
  exact (conj (di_cty _ _ _ _ I) (conj CL (conj Ews (conj Epbl (conj Ewr P0))))).
Qed.

Local Ltac dopen D :=
  let B := fresh "B" in
  pose proof (dst_basics ws hs PBL ILEN OCAP tot0 _ (sr_dst _ _ _ _ _ _ _ D)) as B; decompose [and] B; clear B.

Lemma u8_win : forall s, DSR0 s -> forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window s) j < 256.
Proof. intros s D j Hj. pose proof (dfacts s D) as (CT & _). dopen D. exact (ct_win _ CT j ltac:(lia)). Qed.

Lemma u8_in : forall s, DSR0 s -> forall j, 0 <= j < arr_len (cs_input (ds_strm s)) -> 0 <= arr_get (cs_input (ds_strm s)) j < 256.
Proof. intros s D j Hj. pose proof (dfacts s D) as (CT & _). exact (ct_in _ CT j Hj). Qed.

Lemma fp_pre_of : forall ds s, ds_lit_bufsize ds * 4 = PBL -> PBL < 2 ^ 31 -> fp_ok PBL OCAP s -> DeflStored6p_3.fp_pre ds s.
Proof.
  intros ds s E HP (B & P1 & P2 & P3 & A1 & A2 & T & _).
  unfold DeflStored6p_3.fp_pre. cbv zeta. rewrite E.
  destruct (FlushPend6u.fp_len_equ (tr_flush_bits s) ltac:(lia) ltac:(lia)) as (_ & F1 & _).
  split; [exact B|]. repeat split; lia.
Qed.

Lemma strip_wrap : forall X l, DSR0 X -> 0 <= l <= 1 -> hdrb X <= cs_avail_out (ds_strm X) ->
  ds_wrap (DeflStored6p_3.strip X l) = ds_wrap X.
Proof.
  intros X l DX Hl Hh.
  pose proof (dfacts X DX) as (CTx & _ & _ & _ & _ & P0x). dopen DX.
  destruct (strip_run ws hs PBL ILEN OCAP tot0 X l DX Hh Hl) as (OK & _ & _ & _).
  unfold stripG_ok in OK. cbv zeta in OK. destruct OK as (_ & _ & _ & _ & _ & (_ & _ & _ & RD)).
  destruct (trip_keep X l CTx ltac:(lia) ltac:(lia) ltac:(lia) Hl) as (W3 & _).
  pose proof (slen_range X ltac:(unfold sleft; lia) ltac:(lia) Hh) as (Rs & _).
  rewrite DeflStored6p_3.strip_eq. cbv zeta.
  rewrite strip_shape_wrap; [exact W3 | intros Hn; exact (proj1 (RD Hn)) |].
  unfold sL. destruct (Z.ltb_spec (slen X) (sleft X)); destruct (negb (sleft X =? 0)); cbv beta iota; lia.
Qed.

(* one trip's model facts, from strip_run *)
Lemma trip_pre_of : forall ds X l, DSR0 ds -> DSR0 X -> 0 <= ds_wrap X <= 2 -> 0 <= l <= 1 ->
  hdrb X <= cs_avail_out (ds_strm X) -> DeflStored6p_3b.trip_pre ds X l.
Proof.
  intros ds X l Dd DX Hw Hl Hh s3 s4 len' Es3 Es4 El'.
  pose proof (dfacts ds Dd) as (CTd & CLd & Ewsd & Epbld & _ & _).
  pose proof (dfacts X DX) as (CTx & CLx & _ & _ & _ & P0x).
  pose proof (dc_ilen _ _ _ _ CLd) as Eild. pose proof (dc_ad _ _ _ _ CLx) as Hadx.
  dopen Dd. dopen DX. rewrite zlength_of_nat in *.
  destruct (strip_run ws hs PBL ILEN OCAP tot0 X l DX Hh Hl) as (OK & _ & _ & _).
  unfold stripG_ok in OK. cbv zeta in OK. rewrite <- Es3 in OK. rewrite <- Es4 in OK. rewrite <- El' in OK.
  destruct OK as (_ & BI & Hpd & FP & WIN & RD).
  destruct (trip_keep X l CTx ltac:(lia) ltac:(lia) ltac:(lia) Hl) as (W3 & A3). rewrite <- Es3 in W3, A3.
  destruct (s4_keep (negb (sleft X =? 0)) s3 (sL X)) as (W4 & A4). rewrite <- Es4 in W4, A4.
  rewrite Epbld, Ewsd.
  split; [exact BI|]. split; [exact Hpd|].
  split; [exact (fp_pre_of ds _ Epbld ltac:(lia) FP)|].
  split.
  - intros Hn. destruct (WIN Hn) as (Wb0 & Wb1 & _ & Wo & _ & Wt). repeat split; lia.
  - intros Hn. destruct RD as (Ra & _ & _ & RD).
    destruct (RD Hn) as (R1 & R2 & R3 & _ & _ & _ & Rc & _ & Rti & Rto & R4).
    split; [exact (conj R1 (proj2 Ra))|]. split; [exact R4|]. split; [exact R2|]. split; [lia|]. split; [lia|].
    split; [exact Rc|]. split; [lia|]. split; [exact Rti|]. split; [exact Rto | exact (u8_in ds Dd)].
Qed.

(* the copy loop's model facts, trip by trip *)
Lemma lpre_of : forall ds flush, DSR0 ds -> forall n X, DSR0 X -> 0 <= ds_wrap X <= 2 ->
  cs_avail_out (ds_strm X) < Z.of_nat n -> DeflStored6p_3b.lpre ds flush n X.
Proof.
  intros ds flush Dd. induction n as [|n IH]; intros X DX Hw Hn.
  - pose proof (proj2 (proj2 (proj2 (dsr0_wf ws hs PBL ILEN OCAP tot0 X DX)))) as H. cbn in Hn. lia.
  - pose proof (dsr0_wf ws hs PBL ILEN OCAP tot0 X DX) as (WF & _ & _ & _).
    cbn [DeflStored6p_3b.lpre]. split; [exact WF|].
    intros Hst. pose proof (hstop_false ds flush X Hst) as Hh. pose proof (hlast_rng flush X) as Hl.
    split; [exact (trip_pre_of ds X _ Dd DX Hw Hl Hh)|].
    intros _.
    destruct (strip_run ws hs PBL ILEN OCAP tot0 X _ DX Hh Hl) as (_ & D' & Ao & _).
    assert (ES : DeflStored6p_3.strip X (DeflStored6p_3b.hlast flush X) = stripG X (DeflStored6p_3b.hlast flush X))
      by reflexivity.
    apply IH; [rewrite ES; exact D' | rewrite (strip_wrap X _ DX Hl Hh); exact Hw | rewrite ES; lia].
Qed.

(* the loop's end state: the invariant, ds_wrap and avail_in only falls *)
Lemma loop_end : forall ds flush,
  0 <= wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds)) < 32769 ->
  forall n X, DSR0 X -> 0 <= ds_wrap X <= 2 ->
  DSR0 (fst (deflate_stored_loop n X flush (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds)))))
  /\ ds_wrap (fst (deflate_stored_loop n X flush (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))))) = ds_wrap X
  /\ cs_avail_in (ds_strm (fst (deflate_stored_loop n X flush (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))))))
     <= cs_avail_in (ds_strm X).
Proof.
  intros ds flush HMB. induction n as [|n IH]; intros X DX Hw.
  - cbn [deflate_stored_loop fst]. split; [exact DX|]. split; [reflexivity | lia].
  - pose proof (dsr0_wf ws hs PBL ILEN OCAP tot0 X DX) as (_ & Hbs & Hss & _).
    cbn [deflate_stored_loop]. rewrite (DeflStored6p_3b.body_eq_h ds flush HMB X Hbs Hss).
    destruct (DeflStored6p_3b.hstop ds flush X) eqn:EH; cbv beta iota.
    + cbn [fst]. split; [exact DX|]. split; [reflexivity | lia].
    + pose proof (hstop_false ds flush X EH) as Hh. pose proof (hlast_rng flush X) as Hl.
      destruct (strip_run ws hs PBL ILEN OCAP tot0 X _ DX Hh Hl) as (_ & D' & _ & Ai).
      assert (ES : DeflStored6p_3.strip X (DeflStored6p_3b.hlast flush X) = stripG X (DeflStored6p_3b.hlast flush X))
        by reflexivity.
      pose proof (strip_wrap X _ DX Hl Hh) as Wst.
      rewrite <- ES in D', Ai.
      destruct (DeflStored6p_3b.hlast flush X =? 0); cbv beta iota.
      * destruct (IH _ D' ltac:(rewrite Wst; exact Hw)) as (D1 & W1 & A1).
        split; [exact D1|]. split; [rewrite W1; exact Wst | lia].
      * cbn [fst]. split; [exact D'|]. split; [exact Wst | lia].
Qed.

Lemma upre_of : forall ds XL, DSR0 ds -> DSR0 XL -> cs_avail_in (ds_strm XL) <= cs_avail_in (ds_strm ds) ->
  DeflStored6p_5.UPRE ds XL.
Proof.
  intros ds XL Dd DL AL.
  pose proof (dfacts ds Dd) as (_ & _ & Ewsd & _). pose proof (dfacts XL DL) as (_ & CLl & _).
  pose proof (dc_ilen _ _ _ _ CLl) as Eil.
  dopen Dd. dopen DL.
  unfold DeflStored6p_5.UPRE. rewrite Ewsd.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [exact (u8_in XL DL)|]. split; [exact (u8_win XL DL)|]. repeat split; lia.
Qed.

Lemma mpre_of : forall ds XU, DSR0 ds -> DSR0 XU -> 0 <= ds_wrap XU <= 2 -> DeflStored6p_7.MPRE ds XU.
Proof.
  intros ds XU Dd DU Hw.
  pose proof (dfacts ds Dd) as (_ & _ & Ewsd & _). pose proof (dfacts XU DU) as (_ & CLu & _).
  pose proof (dc_ilen _ _ _ _ CLu) as Eil. pose proof (dc_ad _ _ _ _ CLu) as Had.
  pose proof (dc_ad1 _ _ _ _ CLu) as Had1. pose proof (dc_ti _ _ _ _ CLu) as Hti.
  dopen DU.
  unfold DeflStored6p_7.MPRE. rewrite Ewsd.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [exact (u8_win XU DU)|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [intros _ E1; exact (proj1 (DeflInvFw.adler_ok_canon _) (Had1 E1))|].
  split; [lia|]. split; [lia|]. exact (u8_in XU DU).
Qed.

(* the facts after the loop: deflate_stored_used's input, the early-return tests, the mid part and the fin *)
Lemma post_ok : forall ds flush XL l, DSR0 ds -> 0 <= flush <= 5 -> DSR0 XL -> 0 <= ds_wrap XL <= 2 ->
  cs_avail_in (ds_strm XL) <= cs_avail_in (ds_strm ds) ->
  let lst := negb (l =? 0) in
  let XU := deflate_stored_used XL (cs_avail_in (ds_strm ds)) in
  let YF := DeflStored6p_4.e9_st (DeflStored6p_7.MIDS XU) in
  DeflStored6p_5.UPRE ds XL
  /\ 0 <= ds_strstart XU < 2 ^ 31 /\ 0 <= cs_avail_in (ds_strm XU) < 2 ^ 32 /\ 0 <= ds_block_start XU < 2 ^ 63
  /\ (DeflStored6p_4.e10_ret flush XU lst = false ->
       DeflStored6p_7.MPRE ds XU
       /\ 0 <= ds_bi_valid YF <= 64 /\ 14 <= ds_pending_buf_size YF < 2 ^ 31
       /\ 0 <= ds_block_start YF <= ds_strstart YF /\ ds_strstart YF <= 2 * ds_w_size ds
       /\ 0 <= cs_avail_in (ds_strm YF) < 2 ^ 32
       /\ (forall j, 0 <= j < 2 * ds_w_size ds -> 0 <= arr_get (ds_window YF) j < 256)
       /\ (DeflStored6p_9.FCOND flush YF = true ->
             BINV (ds_lit_bufsize ds * 4) YF /\ ds_pending (DeflStored6p_9.FTSB flush YF) <= ds_lit_bufsize ds * 4
             /\ DeflStored6p_3.fp_pre ds (set_block_start (DeflStored6p_9.FTSB flush YF)
                                        (ds_block_start (DeflStored6p_9.FTSB flush YF) + DeflStored6p_9.FLEN YF)))).
Proof.
  intros ds flush XL l Dd Hfl DL Hw AL. cbv zeta.
  pose proof (dfacts ds Dd) as (_ & CLd & Ewsd & Epbld & _).
  dopen Dd. dopen DL.
  assert (HA0 : 0 <= cs_avail_in (ds_strm ds) < 2 ^ 32) by lia.
  assert (Hrel : cs_avail_in (ds_strm ds) - cs_avail_in (ds_strm XL) <= cs_next_in (ds_strm XL)) by lia.
  destruct (sused_run ws hs PBL ILEN OCAP tot0 _ XL DL HA0 AL Hrel) as (_ & DU & _).
  pose proof (used_wrap XL (cs_avail_in (ds_strm ds))) as WU.
  rewrite ds_used_eq in WU |- *.
  set (XU := used_post (cs_avail_in (ds_strm ds)) XL) in *.
  split; [exact (upre_of ds XL Dd DL AL)|].
  pose proof (dfacts XU DU) as (_ & _ & Ewsu & _). dopen DU.
  split; [lia|]. split; [lia|]. split; [lia|].
  intros _.
  split; [exact (mpre_of ds XU Dd DU ltac:(lia))|].
  rewrite (mids_post XU) by lia.
  change (DeflStored6p_4.e9_st (mid_post XU)) with (hwpost (mid_post XU)).
  destruct (smid_run ws hs PBL ILEN OCAP tot0 XU DU) as (_ & DM & _).
  destruct (sfin_run ws hs PBL ILEN OCAP tot0 flush (mid_post XU) DM Hfl) as (FO & _ & _).
  set (s := mid_post XU) in *.
  unfold fin_ok in FO. cbv zeta in FO. destruct FO as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & FC).
  destruct (hw_fields s) as (Hpbs & Hss & Hwin).
  dopen DM. rewrite Ewsd.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [rewrite Hwin; exact (u8_win s DM)|].
  intros Hc. destruct (fin_names flush (hwpost s) ltac:(lia)) as (EL & EC & ET).
  rewrite EC in Hc. destruct (FC Hc) as (B & Pd & _ & _ & _ & FP).
  rewrite ET, EL, Epbld. split; [exact B|]. split; [exact Pd|].
  exact (fp_pre_of ds _ Epbld ltac:(lia) FP).
Qed.

End Bridge.

(* ------------------------------------------------------------------ *)
(* the bridge                                                          *)
(* ------------------------------------------------------------------ *)

Theorem stored_safe6p_of_dsr0 : forall ws hs PBL ILEN OCAP tot0 ds flush,
  dsr0 ws hs PBL ILEN OCAP tot0 ds -> 0 <= flush <= 5 -> 0 <= ds_wrap ds <= 2 -> DeflStored6p_B.stored_safe6p ds flush.
Proof.
  intros ws hs PBL ILEN OCAP tot0 ds flush Dd Hfl Hw.
  pose proof (dfacts ws hs PBL ILEN OCAP tot0 ds Dd) as (_ & _ & Ewsd & _).
  pose proof (dst_basics ws hs PBL ILEN OCAP tot0 _ (sr_dst _ _ _ _ _ _ _ Dd)) as B. decompose [and] B. clear B.
  assert (EM : wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds)) = MIN (ds_pending_buf_size ds - 5) (ds_w_size ds)).
  { apply wrap32_id. unfold MIN. destruct (Z.ltb_spec (ds_w_size ds) (ds_pending_buf_size ds - 5)); cbv beta iota; lia. }
  assert (HMB : 0 <= wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds)) < 32769).
  { rewrite EM. unfold MIN. destruct (Z.ltb_spec (ds_w_size ds) (ds_pending_buf_size ds - 5)); cbv beta iota; lia. }
  unfold DeflStored6p_B.stored_safe6p. split; [exact HMB|].
  unfold DeflStored6p_B.SPRE. split; [lia|]. split; [lia|].
  split.
  { apply (lpre_of ws hs PBL ILEN OCAP tot0 ds flush Dd _ ds Dd Hw). rewrite Z2Nat.id by lia. lia. }
  generalize (loop_end ws hs PBL ILEN OCAP tot0 ds flush HMB (Z.to_nat (cs_avail_out (ds_strm ds) + 1)) ds Dd Hw).
  generalize (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm ds) + 1)) ds flush
                (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds)))) as r.
  intros [XL l] (DL & WL & AL). cbn [fst snd] in DL, WL, AL |- *.
  exact (post_ok ws hs PBL ILEN OCAP tot0 ds flush XL l Dd Hfl DL ltac:(rewrite WL; exact Hw) AL).
Qed.
