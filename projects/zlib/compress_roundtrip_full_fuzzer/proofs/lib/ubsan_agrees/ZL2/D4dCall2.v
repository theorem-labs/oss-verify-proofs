(** * ZL2.D4dCall2 —        D4d: deflate_run, deflate_body and deflate() against the rank, class-free.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [call_rank]: one deflate() call never raises the work left ([rkC]) or the phase ([rkP]); when it keeps both, it
    wrote at most [mbits f] bits (a marker's); and it answers Z_OK or Z_BUF_ERROR, or Z_STREAM_END only under
    Z_FINISH. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Status.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip plain_halts.ZL2.D4dStored ubsan_agrees.ZL2.D4dCall.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The phase, and a marker's bits *)

Definition rkP (s : DSt) : Z :=
  (if (Z.eqb (d_status s) INIT_STATE) || (Z.eqb (d_status s) GZIP_STATE) then 3
   else if Z.eqb (d_status s) BUSY_STATE then 2 else 0)
  + (if Z.ltb 0 (d_wrap s) then 1 else 0).

Definition mbits (f : Z) : Z := if Z.eqb f Z_PARTIAL_FLUSH then 10
                                else if (Z.eqb f Z_SYNC_FLUSH) || (Z.eqb f Z_FULL_FLUSH) then 42 else 0.

Lemma bwT_send : forall v n b, bwT (bw_send_bits v n b) = bwT b + n.
Proof.
  intros v n [o bf vl]. unfold bwT, bw_send_bits, bw_put_short, bw_put_byte. cbv zeta. cbn [bw_out bw_valid].
  change Buf_size with 16.
  destruct (Z.ltb _ _); cbn [bw_out bw_valid]; [rewrite !zlen_app_; unfold zlen; cbn [length]|]; lia.
Qed.

Lemma bw_send_v : forall v n b, 0 <= n -> 0 <= bw_valid b <= 16 -> bw_valid b + n <= 32 ->
  0 <= bw_valid (bw_send_bits v n b) <= 16.
Proof.
  intros v n [o bf vl] Hn H1 H2. cbn [bw_valid] in H1, H2. unfold bw_send_bits. cbv zeta.
  cbn [bw_valid bw_buf bw_out]. change Buf_size with 16.
  destruct (Z.ltb_spec (16 - n) vl) as [L|L]; cbn [bw_valid]; lia.
Qed.

Lemma eob_len : t_len static_ltree END_BLOCK = 7.
Proof. vm_compute. reflexivity. Qed.

Lemma tr_align_T : forall ts, bwT (ts_bw (tr_align ts)) = bwT (ts_bw ts) + 10
  /\ ts_symnext (tr_align ts) = ts_symnext ts.
Proof.
  intros ts. unfold tr_align. cbn [ts_bw set_bw ts_symnext]. split; [|reflexivity].
  rewrite bwT_flush. unfold send_code. rewrite bwT_send, bwT_send, eob_len. lia.
Qed.

Lemma tr_stored0_T : forall ts, 0 <= bw_valid (ts_bw ts) <= 16 ->
  bwT (ts_bw (tr_stored_block [] 0 0 ts)) <= bwT (ts_bw ts) + 42
  /\ ts_symnext (tr_stored_block [] 0 0 ts) = ts_symnext ts.
Proof.
  intros ts V. split; [|exact (proj1 (tsb_parts [] 0 0 ts))].
  unfold tr_stored_block. cbv zeta. cbn [ts_bw set_bw].
  set (b0 := bw_send_bits (Z.shiftl STORED_BLOCK 1 + 0) 3 (ts_bw ts)).
  assert (T0 : bwT b0 = bwT (ts_bw ts) + 3) by (unfold b0; apply bwT_send).
  assert (V0 : 0 <= bw_valid b0 <= 16) by (unfold b0; apply bw_send_v; lia).
  assert (W : zlen (bw_out (bw_windup b0)) = zlen (bw_out b0)
                + (if Z.ltb 8 (bw_valid b0) then 2 else if Z.ltb 0 (bw_valid b0) then 1 else 0)
              /\ bw_valid (bw_windup b0) = 0).
  { unfold bw_windup, bw_put_short, bw_put_byte. cbv zeta.
    destruct (Z.ltb 8 (bw_valid b0)); [|destruct (Z.ltb 0 (bw_valid b0))]; cbn [bw_out bw_valid];
      rewrite ?zlen_app_; unfold zlen; cbn [length]; split; lia. }
  assert (PS : forall w b, zlen (bw_out (bw_put_short w b)) = zlen (bw_out b) + 2
                           /\ bw_valid (bw_put_short w b) = bw_valid b)
    by (intros w b; unfold bw_put_short, bw_put_byte; cbn [bw_out bw_valid];
        rewrite !zlen_app_; unfold zlen; cbn [length]; split; lia).
  unfold bwT in *. cbn [bw_out bw_valid map]. rewrite zlen_app_.
  rewrite (proj1 (PS _ _)), (proj2 (PS _ _)), (proj1 (PS _ _)), (proj2 (PS _ _)).
  destruct W as (W1 & W2). rewrite W1, W2.
  replace (zlen (@nil Z)) with 0 by reflexivity.
  destruct (Z.ltb_spec 8 (bw_valid b0)); [|destruct (Z.ltb_spec 0 (bw_valid b0))]; lia.
Qed.

(** ** 2. The trailer and the headers *)

Lemma ts_sym_pb : forall v ts, ts_symnext (put_byte v ts) = ts_symnext ts.
Proof. reflexivity. Qed.
Lemma ts_sym_ps : forall v ts, ts_symnext (putShortMSB v ts) = ts_symnext ts.
Proof. reflexivity. Qed.

Lemma trailer_parts : forall s c t, deflate_trailer s = DfRet c t ->
  rkC t = rkC s /\ (rkI s -> rkI t) /\ d_status t = d_status s
  /\ (0 < d_wrap s -> d_wrap t = - d_wrap s) /\ (c = Z_OK \/ c = Z_STREAM_END).
Proof.
  intros s c t E. unfold deflate_trailer in E. cbv zeta in E.
  match type of E with context [flush_pending (setD_ts ?T s)] => set (u := setD_ts T s) in E;
    assert (Su : ts_symnext (d_ts u) = ts_symnext (d_ts s))
      by (unfold u; cbn [d_ts setD_ts]; destruct (Z.eqb (d_wrap s) 2); reflexivity) end.
  destruct (fp_parts u) as (FL & FI & FS & _).
  assert (Wu : d_wrap (flush_pending u) = d_wrap s) by (rewrite fp_wrap; reflexivity).
  assert (Stu : d_status (flush_pending u) = d_status s) by (rewrite fp_status; reflexivity).
  set (s1 := flush_pending u) in *.
  assert (C1 : rkC s1 = rkC s) by (unfold rkC; rewrite FL, FI, FS, Su; reflexivity).
  assert (I1 : rkI s -> rkI s1) by (unfold rkI; rewrite FL, FS, Su; intros H; exact H).
  destruct (Z.ltb_spec 0 (d_wrap s1)) as [Hw|Hw]; injection E as <- <-.
  - split; [exact C1|]. split; [exact I1|]. split; [exact Stu|]. split; [intros _; cbn [d_wrap setD_wrap]; lia|].
    destruct (negb _); [left | right]; reflexivity.
  - split; [exact C1|]. split; [exact I1|]. split; [exact Stu|]. split; [intros H; lia|].
    destruct (negb _); [left | right]; reflexivity.
Qed.

Lemma zlib_header_parts : forall s, rkC (zlib_header s) = rkC s /\ (rkI s -> rkI (zlib_header s))
  /\ d_status (zlib_header s) = BUSY_STATE /\ d_wrap (zlib_header s) = d_wrap s
  /\ (SV s -> SV (zlib_header s)) /\ d_cfg (zlib_header s) = d_cfg s /\ d_ls (zlib_header s) = d_ls s.
Proof.
  intros s. unfold zlib_header. cbv zeta.
  match goal with |- context [setD_ts ?T s] =>
    assert (TT : ts_symnext T = ts_symnext (d_ts s) /\ bw_valid (ts_bw T) = bw_valid (ts_bw (d_ts s)))
      by (repeat match goal with |- context [if ?c then _ else _] => destruct c end; split; reflexivity) end.
  destruct TT as (T1 & T2).
  unfold rkC, rkI, SV. cbn [d_ls d_strm d_ts d_status d_wrap d_cfg setD_status setD_strm setD_ts zs_in setZ_adler].
  rewrite T1, T2. split; [reflexivity|]. split; [intros x; exact x|]. split; [reflexivity|].
  split; [reflexivity|]. split; [intros x; exact x|]. split; reflexivity.
Qed.

Lemma gzip_header_parts : forall s, rkC (gzip_header s) = rkC s /\ (rkI s -> rkI (gzip_header s))
  /\ d_status (gzip_header s) = BUSY_STATE /\ d_wrap (gzip_header s) = d_wrap s
  /\ (SV s -> SV (gzip_header s)) /\ d_cfg (gzip_header s) = d_cfg s /\ d_ls (gzip_header s) = d_ls s.
Proof.
  intros s. unfold gzip_header. cbv zeta.
  unfold rkC, rkI, SV. cbn [d_ls d_strm d_ts d_status d_wrap d_cfg setD_status setD_strm setD_ts zs_in setZ_adler].
  split; [reflexivity|]. split; [intros x; exact x|]. split; [reflexivity|].
  split; [reflexivity|]. split; [intros x; exact x|]. split; reflexivity.
Qed.

(** ** 3. deflate_run *)

Definition CallOK (f : Z) (s t : DSt) (c : Z) : Prop :=
  rkI t /\ rkC t <= rkC s /\ rkP t <= rkP s
  /\ (rkC t = rkC s -> rkP t = rkP s -> rkT t <= rkT s + mbits f)
  /\ (c = Z_OK \/ c = Z_BUF_ERROR \/ (c = Z_STREAM_END /\ f = Z_FINISH)).

Lemma rkP_frame : forall a b, d_status b = d_status a -> d_wrap b = d_wrap a -> rkP b = rkP a.
Proof. intros a b S W. unfold rkP. rewrite S, W. reflexivity. Qed.

Lemma GW_frame : forall a b, d_cfg b = d_cfg a -> d_ls b = d_ls a -> bw_valid (ts_bw (d_ts b)) = bw_valid (ts_bw (d_ts a)) ->
  GW a -> GW b.
Proof. intros a b C L V (H1 & H2 & H3 & H4 & H5). unfold GW, SV in *. rewrite C, L, V. tauto. Qed.

Lemma lf_parts : forall v s, rkC (setD_lastflush v s) = rkC s /\ rkT (setD_lastflush v s) = rkT s
  /\ rkP (setD_lastflush v s) = rkP s /\ (rkI s -> rkI (setD_lastflush v s)).
Proof. intros v s. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros x; exact x. Qed.

Lemma mbits_nn : forall f, 0 <= mbits f.
Proof. intros f. unfold mbits. destruct (Z.eqb _ _); [lia|]. destruct (_ || _); lia. Qed.

(** A state with the work left and the phase of [a], and the bits of [b] *)
Lemma callok_same : forall f s sa t c, rkI t -> rkC t = rkC sa -> rkT t = rkT sa -> rkP t = rkP s ->
  RK s sa -> rkI s -> (c = Z_OK \/ c = Z_BUF_ERROR \/ (c = Z_STREAM_END /\ f = Z_FINISH)) -> CallOK f s t c.
Proof.
  intros f s sa t c It Ct Tt Pt R Is Hc. destruct (R Is) as (_ & Ca & Da).
  split; [exact It|]. split; [lia|]. split; [lia|]. split; [|exact Hc].
  intros Ce _. pose proof (mbits_nn f). destruct Da as [Da|(Ta & _)]; lia.
Qed.


(** The marker's writes in deflate_run's BlockDone arm (Deflate.v's [sc], verbatim) *)
Definition bd_sc (flush : Z) (sb : DSt) : DSt :=
  if Z.eqb flush Z_PARTIAL_FLUSH then setD_ts (tr_align (d_ts sb)) sb
  else if negb (Z.eqb flush Z_BLOCK) then
    let sd := setD_ts (tr_stored_block [] 0 0 (d_ts sb)) sb in
    if Z.eqb flush Z_FULL_FLUSH then
      let le := clear_hash (d_cfg sd) (d_ls sd) in
      setD_ls (if Z.eqb (ls_lookahead le) 0
               then setL_insert 0 (setL_blockstart 0 (setL_strstart 0 le))
               else le) sd
    else sd
  else sb.

Lemma bd_sc_parts : forall f sb, rkI sb -> 0 <= f <= 5 -> f <> Z_NO_FLUSH -> f <> Z_FINISH ->
  rkI (bd_sc f sb) /\ rkC (bd_sc f sb) <= rkC sb /\ rkP (bd_sc f sb) = rkP sb
  /\ (SV sb -> rkT (bd_sc f sb) <= rkT sb + mbits f).
Proof.
  intros f sb (J1 & J2 & J3) Hf N0 N4.
  assert (Hf4 : f = 1 \/ f = 2 \/ f = 3 \/ f = 5) by (unfold Z_NO_FLUSH, Z_FINISH in *; lia).
  unfold bd_sc, rkI, rkC, rkP, rkT, SV. cbv zeta.
  destruct Hf4 as [-> | [-> | [-> | ->]]];
    [replace (mbits 1) with 10 by reflexivity | replace (mbits 2) with 42 by reflexivity
    | replace (mbits 3) with 42 by reflexivity | replace (mbits 5) with 0 by reflexivity].
  - change (Z.eqb 1 Z_PARTIAL_FLUSH) with true. cbv iota. cbn [d_ts d_ls d_strm d_status d_wrap setD_ts].
    rewrite (proj2 (tr_align_T _)). destruct (tr_align_T (d_ts sb)) as (T & _). unfold bwT in *.
    split; [repeat split; lia|]. split; [lia|]. split; [reflexivity|]. intros _. lia.
  - change (Z.eqb 2 Z_PARTIAL_FLUSH) with false. change (negb (Z.eqb 2 Z_BLOCK)) with true.
    change (Z.eqb 2 Z_FULL_FLUSH) with false. cbv iota.
    cbn [d_ts d_ls d_strm d_status d_wrap setD_ts]. rewrite (proj1 (tsb_parts _ _ _ _)).
    split; [repeat split; lia|]. split; [lia|]. split; [reflexivity|].
    intros V. destruct (tr_stored0_T (d_ts sb) V) as (T & _). unfold bwT in *.
    lia.
  - change (Z.eqb 3 Z_PARTIAL_FLUSH) with false. change (negb (Z.eqb 3 Z_BLOCK)) with true.
    change (Z.eqb 3 Z_FULL_FLUSH) with true. cbv iota.
    cbn [d_ts d_ls d_strm d_status d_wrap d_cfg setD_ts setD_ls]. rewrite (proj1 (tsb_parts _ _ _ _)).
    assert (CH : forall g l, ls_lookahead (clear_hash g l) = ls_lookahead l /\ ls_matchavail (clear_hash g l) = ls_matchavail l
                 /\ ls_strstart (clear_hash g l) = ls_strstart l /\ ls_blockstart (clear_hash g l) = ls_blockstart l)
      by (intros g l; unfold clear_hash; cbn [ls_lookahead ls_matchavail ls_strstart ls_blockstart setL_head];
          repeat split; reflexivity).
    destruct (CH (d_cfg sb) (d_ls sb)) as (H1 & H2 & H3 & H4). rewrite H1.
    destruct (Z.eqb_spec (ls_lookahead (d_ls sb)) 0) as [L0|L0];
      cbn [ls_lookahead ls_matchavail ls_strstart ls_blockstart setL_insert setL_blockstart setL_strstart];
      rewrite ?H1, ?H2, ?H3, ?H4;
      (split; [repeat split; lia|]); (split; [lia|]); (split; [reflexivity|]);
      intros V; destruct (tr_stored0_T (d_ts sb) V) as (T & _); unfold bwT in *; lia.
  - change (Z.eqb 5 Z_PARTIAL_FLUSH) with false. change (negb (Z.eqb 5 Z_BLOCK)) with false. cbv iota.
    split; [repeat split; lia|]. split; [lia|]. split; [reflexivity|]. intros _. lia.
Qed.

(** The two returns after a flush_pending, with or without last_flush = -1 *)
Lemma callok_fp : forall f s sa sc t, rkI s -> RK s sa -> SV s ->
  rkI sc -> rkC sc <= rkC sa -> rkP sc = rkP sa -> rkP sa = rkP s -> (SV sa -> rkT sc <= rkT sa + mbits f) ->
  (t = flush_pending sc \/ t = setD_lastflush (-1) (flush_pending sc)) -> CallOK f s t Z_OK.
Proof.
  intros f s sa sc t Is R Vs Ic Cc Pc Pa Tc Ht. destruct (R Is) as (Ia & Ca & Da).
  destruct (fp_parts sc) as (FL & FI & FS & FT & _).
  assert (Cf : rkC (flush_pending sc) = rkC sc) by (unfold rkC; rewrite FL, FI, FS; reflexivity).
  assert (If : rkI (flush_pending sc)) by (unfold rkI in *; rewrite FL, FS; exact Ic).
  assert (Pf : rkP (flush_pending sc) = rkP sc) by (apply rkP_frame; [apply fp_status | apply fp_wrap]).
  assert (X : rkI t /\ rkC t = rkC sc /\ rkT t = rkT sc /\ rkP t = rkP sc).
  { destruct Ht as [-> | ->].
    - split; [exact If|]. split; [exact Cf|]. split; [exact FT | exact Pf].
    - destruct (lf_parts (-1) (flush_pending sc)) as (L1 & L2 & L3 & L4).
      split; [exact (L4 If)|]. split; [lia|]. split; lia. }
  destruct X as (It & Ct & Tt & Pt).
  split; [exact It|]. split; [lia|]. split; [lia|]. split; [|left; reflexivity].
  intros Ce Pe. destruct Da as [Da|(Ta & Va)]; [lia|]. pose proof (Tc (Va Vs)). lia.
Qed.

Lemma callok_lower : forall f s t c, rkI t -> rkC t <= rkC s -> rkP t < rkP s ->
  (c = Z_OK \/ c = Z_BUF_ERROR \/ (c = Z_STREAM_END /\ f = Z_FINISH)) -> CallOK f s t c.
Proof. intros f s t c I C P Hc. split; [exact I|]. split; [exact C|]. split; [lia|]. split; [intros _ E; lia | exact Hc]. Qed.

Lemma rkP_busy_fin : forall s, d_status s = BUSY_STATE ->
  rkP (setD_status FINISH_STATE s) < rkP s /\ rkP (setD_lastflush (-1) (setD_status FINISH_STATE s)) < rkP s.
Proof. intros s H. unfold rkP. cbn [d_status d_wrap setD_status setD_lastflush]. rewrite H. cbn. split; lia. Qed.

Theorem run_rank : forall f s c t, 0 <= f <= 5 -> rkI s -> GW s ->
  (d_status s = FINISH_STATE -> ls_lookahead (d_ls s) = 0 /\ zs_in (d_strm s) = []) ->
  (d_status s = BUSY_STATE \/ d_status s = FINISH_STATE) ->
  deflate_run f s = DfRet c t -> CallOK f s t c.
Proof.
  intros f s c t Hf Is Gs Hfin Hst E. pose proof Gs as (Vs & _).
  unfold deflate_run in E. cbv zeta in E.
  destruct ((negb (Z.eqb (zlen (zs_in (d_strm s))) 0)) || (negb (Z.eqb (ls_lookahead (d_ls s)) 0))
            || (negb (Z.eqb f Z_NO_FLUSH) && negb (Z.eqb (d_status s) FINISH_STATE))) eqn:Ec.
  - (* the compression function runs *)
    assert (Hb : d_status s = BUSY_STATE).
    { destruct Hst as [H|H]; [exact H|]. exfalso. destruct (Hfin H) as (L0 & I0).
      rewrite L0, I0, H in Ec. cbn in Ec. rewrite andb_false_r in Ec. discriminate Ec. }
    destruct (dispatch f s) as [bs sa] eqn:Ed.
    destruct (dispatch_spec f s bs sa Is Gs Ed) as (F & (Sa & Wa)).
    assert (Pa : rkP sa = rkP s) by exact (rkP_frame _ _ Sa Wa).
    destruct F as [(Hbs & R) | (Hf4 & Hbs & R)].
    + destruct (R Is) as (Ia & Ca & Da).
      destruct Hbs as [-> | (-> & N0 & N4)].
      * (* need_more *)
        cbv iota in E. injection E as <- <-.
        destruct (lf_parts (-1) sa) as (L1 & L2 & L3 & L4).
        destruct (Z.eqb (zs_availout (d_strm sa)) 0).
        -- apply (callok_same f s sa _ Z_OK (L4 Ia) L1 L2 ltac:(lia) R Is). left; reflexivity.
        -- apply (callok_same f s sa sa Z_OK Ia eq_refl eq_refl Pa R Is). left; reflexivity.
      * (* a marker: block_done *)
        cbv iota in E.
        match type of E with context [flush_pending ?X] => change X with (bd_sc f sa) in E end.
        destruct (bd_sc_parts f sa Ia Hf N0 N4) as (Ic & Cc & Pc & Tc).
        replace (negb (Z.eqb f Z_FINISH)) with true in E by (symmetry; apply negb_true_iff, Z.eqb_neq; exact N4).
        destruct (Z.eqb (zs_availout (d_strm (flush_pending (bd_sc f sa)))) 0); injection E as <- <-.
        -- exact (callok_fp f s sa (bd_sc f sa) _ Is R Vs Ic Cc Pc Pa Tc (or_intror eq_refl)).
        -- exact (callok_fp f s sa (bd_sc f sa) _ Is R Vs Ic Cc Pc Pa Tc (or_introl eq_refl)).
    + (* the stream's data ends: status becomes FINISH_STATE *)
      destruct (R Is) as (Ia & Ca).
      assert (Hsa : d_status sa = BUSY_STATE) by (rewrite Sa; exact Hb).
      destruct (rkP_busy_fin sa Hsa) as (P1 & P2).
      destruct Hbs as [-> | ->]; cbv iota in E.
      * injection E as <- <-.
        destruct (Z.eqb (zs_availout (d_strm sa)) 0);
          (apply callok_lower; [exact Ia | exact Ca | lia | left; reflexivity]).
      * rewrite Hf4 in E. change (negb (Z.eqb Z_FINISH Z_FINISH)) with false in E. cbv iota in E.
        destruct (Z.leb_spec (d_wrap (setD_status FINISH_STATE sa)) 0) as [W0|W0].
        -- injection E as <- <-. apply callok_lower; [exact Ia | exact Ca | lia | right; right; split; [reflexivity | exact Hf4]].
        -- destruct (trailer_parts _ _ _ E) as (Ct & It & St & Wt & Hc).
           apply callok_lower; [exact (It Ia) | cbn [rkC] in Ct; unfold rkC in *; cbn [d_strm d_ls d_ts setD_status] in Ct; lia
                               | | destruct Hc as [-> | ->]; [left; reflexivity | right; right; split; [reflexivity | exact Hf4]]].
           unfold rkP in *. rewrite St. rewrite (Wt W0). cbn [d_status d_wrap setD_status] in *. rewrite Hsa in *.
           cbn in *. destruct (Z.ltb_spec 0 (- d_wrap sa)); destruct (Z.ltb_spec 0 (d_wrap sa)); lia.
  - (* nothing to compress *)
    destruct (Z.eqb_spec f Z_FINISH) as [Hf4|Hf4].
    + cbn [negb] in E. cbv iota in E.
      assert (Hfs : d_status s = FINISH_STATE).
      { apply orb_false_iff in Ec. destruct Ec as (_ & Ec). rewrite Hf4 in Ec.
        change (negb (Z.eqb Z_FINISH Z_NO_FLUSH)) with true in Ec. cbn [andb] in Ec.
        apply negb_false_iff, Z.eqb_eq in Ec. exact Ec. }
      destruct (Z.leb_spec (d_wrap s) 0) as [W0|W0].
      * injection E as <- <-. apply (callok_same f s s s Z_STREAM_END Is eq_refl eq_refl eq_refl (rk_refl s) Is).
        right; right; split; [reflexivity | exact Hf4].
      * destruct (trailer_parts _ _ _ E) as (Ct & It & St & Wt & Hc).
        apply callok_lower; [exact (It Is) | lia | |
                             destruct Hc as [-> | ->]; [left; reflexivity | right; right; split; [reflexivity | exact Hf4]]].
        unfold rkP. rewrite St, (Wt W0), Hfs. cbn.
        destruct (Z.ltb_spec 0 (- d_wrap s)); destruct (Z.ltb_spec 0 (d_wrap s)); lia.
    + cbn [negb] in E. cbv iota in E. injection E as <- <-.
      apply (callok_same f s s s Z_OK Is eq_refl eq_refl eq_refl (rk_refl s) Is). left; reflexivity.
Qed.

(** ** 4. deflate_body and deflate() *)

Theorem body_rank : forall f s c t, 0 <= f <= 5 -> rkI s -> GW s ->
  (d_status s = FINISH_STATE -> ls_lookahead (d_ls s) = 0) ->
  (d_status s = INIT_STATE \/ d_status s = GZIP_STATE \/ d_status s = BUSY_STATE \/ d_status s = FINISH_STATE) ->
  deflate_body f s = DfRet c t -> CallOK f s t c.
Proof.
  intros f s c t Hf Is Gs Hfin Hst E. unfold deflate_body in E. cbv zeta in E.
  destruct ((Z.eqb (d_status s) FINISH_STATE) && negb (Z.eqb (zlen (zs_in (d_strm s))) 0)) eqn:Eb.
  { injection E as <- <-. apply (callok_same f s s s Z_BUF_ERROR Is eq_refl eq_refl eq_refl (rk_refl s) Is).
    right; left; reflexivity. }
  set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s) in E.
  assert (H0 : rkC s0 = rkC s /\ rkT s0 = rkT s /\ rkP s0 <= rkP s /\ (rkI s -> rkI s0) /\ GW s0
               /\ d_wrap s0 = d_wrap s /\ (d_status s0 = d_status s \/ d_status s0 = BUSY_STATE)
               /\ (d_status s0 <> d_status s -> rkP s0 < rkP s)).
  { unfold s0. destruct ((Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0)) eqn:Ei.
    - apply andb_prop in Ei. destruct Ei as (Ei & Ew). apply Z.eqb_eq in Ei, Ew.
      unfold rkP. cbn [d_status d_wrap setD_status]. rewrite Ei, Ew. cbn.
      split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [intros X; exact X|].
      split; [exact (GW_frame s _ eq_refl eq_refl eq_refl Gs)|]. split; [reflexivity|].
      split; [right; reflexivity | intros _; lia].
    - split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [intros X; exact X|].
      split; [exact Gs|]. split; [reflexivity|]. split; [left; reflexivity | intros N; exfalso; exact (N eq_refl)]. }
  destruct H0 as (C0 & T0 & P0 & I0 & G0 & W0 & S0 & SP0).
  assert (Comb : forall t1 c1, CallOK f s0 t1 c1 -> CallOK f s t1 c1).
  { intros t1 c1 (It & Ct & Pt & Tt & Hc). split; [exact It|]. split; [lia|]. split; [lia|]. split; [|exact Hc].
    intros Ce Pe. destruct S0 as [S0 | S0].
    - assert (Pe0 : rkP s0 = rkP s) by (apply rkP_frame; [exact S0 | exact W0]). pose proof (Tt ltac:(lia) ltac:(lia)). lia.
    - destruct (Z.eq_dec (d_status s0) (d_status s)) as [Q|Q].
      + assert (Pe0 : rkP s0 = rkP s) by (apply rkP_frame; [exact Q | exact W0]). pose proof (Tt ltac:(lia) ltac:(lia)). lia.
      + pose proof (SP0 Q). lia. }
  assert (HdrK : forall h, (h = zlib_header \/ h = gzip_header) -> d_status s0 <> BUSY_STATE -> d_status s0 <> FINISH_STATE ->
            (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (h s0)))))) 0)
             then DfRet Z_OK (setD_lastflush (-1) (flush_pending (h s0)))
             else deflate_run f (flush_pending (h s0))) = DfRet c t -> CallOK f s t c).
  { intros h Hh NB NF E2.
    assert (HP : rkC (h s0) = rkC s0 /\ (rkI s0 -> rkI (h s0)) /\ d_status (h s0) = BUSY_STATE /\ d_wrap (h s0) = d_wrap s0
                 /\ (SV s0 -> SV (h s0)) /\ d_cfg (h s0) = d_cfg s0 /\ d_ls (h s0) = d_ls s0)
      by (destruct Hh as [-> | ->]; [apply zlib_header_parts | apply gzip_header_parts]).
    destruct HP as (Ch & Ih & Sh & Wh & Vh & Cfh & Lh).
    destruct (fp_parts (h s0)) as (FL & FI & FS & FT & FV).
    set (s2 := flush_pending (h s0)) in *.
    assert (C2 : rkC s2 = rkC s0) by (unfold rkC in *; rewrite FL, FI, FS; lia).
    assert (I2 : rkI s2) by (unfold rkI in *; rewrite FL, FS; exact (Ih (I0 Is))).
    assert (P2 : rkP s2 < rkP s0).
    { unfold rkP. assert (St2 : d_status s2 = BUSY_STATE) by (unfold s2; rewrite fp_status; exact Sh).
      assert (Wt2 : d_wrap s2 = d_wrap s0) by (unfold s2; rewrite fp_wrap; exact Wh).
      rewrite St2, Wt2. cbn. destruct (Z.ltb 0 (d_wrap s0)).
      all: destruct ((Z.eqb (d_status s0) INIT_STATE) || (Z.eqb (d_status s0) GZIP_STATE)) eqn:Q; [lia|].
      all: exfalso; apply orb_false_iff in Q; destruct Q as (Q1 & Q2); apply Z.eqb_neq in Q1, Q2;
           destruct S0 as [S0|S0]; [rewrite S0 in *|]; destruct Hst as [H|[H|[H|H]]]; congruence. }
    apply Comb. destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts s2)))) 0)).
    - injection E2 as <- <-. destruct (lf_parts (-1) s2) as (L1 & L2 & L3 & L4).
      apply callok_lower; [exact (L4 I2) | lia | lia | left; reflexivity].
    - assert (G2 : GW s2).
      { destruct (flush_pending_frame (h s0)) as (Lf & Cf & _). fold s2 in Lf, Cf.
        destruct G0 as (V & Ga & Gb & Gc & Gd). unfold GW, SV in *. rewrite Lf, Cf, Lh, Cfh.
        split; [exact (FV (Vh V))|]. tauto. }
      assert (St2 : d_status s2 = BUSY_STATE) by (unfold s2; rewrite fp_status; exact Sh).
      destruct (run_rank f s2 c t Hf I2 G2 ltac:(intros X; rewrite St2 in X; discriminate X) (or_introl St2) E2)
        as (It & Ct & Pt & _ & Hc).
      apply callok_lower; [exact It | lia | lia | exact Hc]. }
  destruct (Z.eqb (d_status s0) INIT_STATE) eqn:Ei.
  { apply Z.eqb_eq in Ei. apply (HdrK zlib_header (or_introl eq_refl)); [rewrite Ei; discriminate | rewrite Ei; discriminate | exact E]. }
  destruct (Z.eqb (d_status s0) GZIP_STATE) eqn:Eg.
  { apply Z.eqb_eq in Eg. apply (HdrK gzip_header (or_intror eq_refl)); [rewrite Eg; discriminate | rewrite Eg; discriminate | exact E]. }
  apply Comb. apply Z.eqb_neq in Ei, Eg.
  apply (run_rank f s0 c t Hf (I0 Is) G0).
  - intros X. destruct S0 as [S0|S0]; [|rewrite S0 in X; discriminate X].
    rewrite S0 in X.
    assert (Ls0 : d_ls s0 = d_ls s)
      by (unfold s0; destruct ((Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0)); reflexivity).
    split; [rewrite Ls0; exact (Hfin X)|].
    apply andb_false_iff in Eb. destruct Eb as [Eb|Eb]; [rewrite X in Eb; discriminate Eb|].
    apply negb_false_iff, Z.eqb_eq in Eb.
    assert (Is0 : zs_in (d_strm s0) = zs_in (d_strm s))
      by (unfold s0; destruct ((Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0)); reflexivity).
    rewrite Is0. destruct (zs_in (d_strm s)) as [|x r]; [reflexivity | unfold zlen in Eb; cbn [length] in Eb; lia].
  - destruct S0 as [S0|S0]; [|left; exact S0]. rewrite S0 in *.
    destruct Hst as [H|[H|[H|H]]]; [congruence | congruence | left; exact H | right; exact H].
  - exact E.
Qed.

Definition rkSt (s : DSt) : Prop :=
  d_status s = INIT_STATE \/ d_status s = GZIP_STATE \/ d_status s = BUSY_STATE \/ d_status s = FINISH_STATE.

Theorem call_rank : forall f t0 c t1, 0 <= f <= 5 -> rkI t0 -> GW t0 -> rkSt t0 ->
  (d_status t0 = FINISH_STATE -> f = Z_FINISH /\ ls_lookahead (d_ls t0) = 0) ->
  deflate f t0 = DfRet c t1 -> CallOK f t0 t1 c.
Proof.
  intros f t0 c t1 Hf Is Gs Hst Hfin E. unfold deflate in E. cbv zeta in E.
  replace ((Z.ltb Z_BLOCK f) || (Z.ltb f 0)) with false in E
    by (symmetry; apply orb_false_iff; split; apply Z.ltb_ge; unfold Z_BLOCK; lia).
  destruct ((Z.eqb (d_status t0) FINISH_STATE) && negb (Z.eqb f Z_FINISH)) eqn:Ef.
  { exfalso. apply andb_prop in Ef. destruct Ef as (E1 & E2). apply Z.eqb_eq in E1.
    apply negb_true_iff, Z.eqb_neq in E2. exact (E2 (proj1 (Hfin E1))). }
  destruct (Z.eqb (zs_availout (d_strm t0)) 0).
  { injection E as <- <-. apply (callok_same f t0 t0 t0 Z_BUF_ERROR Is eq_refl eq_refl eq_refl (rk_refl t0) Is).
    right; left; reflexivity. }
  destruct (lf_parts f t0) as (L1 & L2 & L3 & L4).
  set (s0 := setD_lastflush f t0) in *.
  assert (G0 : GW s0) by exact (GW_frame t0 s0 eq_refl eq_refl eq_refl Gs).
  assert (Comb : forall s1 t2 c2, RK t0 s1 -> rkP s1 = rkP t0 -> CallOK f s1 t2 c2 -> CallOK f t0 t2 c2).
  { intros s1 t2 c2 R P1 (It & Ct & Pt & Tt & Hc). destruct (R Is) as (_ & C1 & D1).
    split; [exact It|]. split; [lia|]. split; [lia|]. split; [|exact Hc].
    intros Ce Pe. destruct D1 as [D1|(T1 & _)]; [lia|]. pose proof (Tt ltac:(lia) ltac:(lia)). lia. }
  assert (B0 : forall s1, RK t0 s1 -> rkP s1 = rkP t0 -> GW s1 -> d_status s1 = d_status t0 ->
               ls_lookahead (d_ls s1) = ls_lookahead (d_ls t0) ->
               deflate_body f s1 = DfRet c t1 -> CallOK f t0 t1 c).
  { intros s1 R P1 G1 S1 La1 Eb. apply (Comb s1); [exact R | exact P1|].
    destruct (R Is) as (I1 & _).
    apply (body_rank f s1 c t1 Hf I1 G1); [intros X; rewrite La1; rewrite S1 in X; exact (proj2 (Hfin X)) | | exact Eb].
    unfold rkSt in Hst. rewrite S1. exact Hst. }
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts s0)))) 0)).
  - destruct (fp_parts s0) as (FL & FI & FS & FT & FV).
    assert (R1 : RK t0 (flush_pending s0)).
    { apply rk_same; unfold rkI, rkC, rkT, rkV in *; rewrite ?FL, ?FI, ?FS, ?FT; try reflexivity;
        [intros X; exact X | intros X; exact (FV X)]. }
    assert (P1 : rkP (flush_pending s0) = rkP t0) by (rewrite (rkP_frame s0 _ (fp_status s0) (fp_wrap s0)); exact L3).
    destruct (Z.eqb (zs_availout (d_strm (flush_pending s0))) 0).
    + injection E as <- <-. destruct (lf_parts (-1) (flush_pending s0)) as (M1 & M2 & M3 & M4).
      destruct (R1 Is) as (I1 & C1 & D1).
      apply (callok_same f t0 (flush_pending s0) _ Z_OK (M4 I1) M1 M2 ltac:(lia) R1 Is). left; reflexivity.
    + apply (B0 (flush_pending s0) R1 P1); [| rewrite fp_status; reflexivity | rewrite FL; reflexivity | exact E].
      destruct G0 as (V & G1 & G2 & G3 & G4). unfold GW, SV in *.
      destruct (flush_pending_frame s0) as (Ls & Cf & _). rewrite Ls, Cf. split; [exact (FV V)|]. tauto.
  - destruct ((Z.eqb (zlen (zs_in (d_strm s0))) 0) && (Z.leb (RANK f) (RANK (d_lastflush t0)))
              && negb (Z.eqb f Z_FINISH)).
    + injection E as <- <-. apply (callok_same f t0 t0 s0 Z_BUF_ERROR (L4 Is) L1 L2 L3 (rk_refl t0) Is).
      right; left; reflexivity.
    + apply (B0 s0); [apply rk_same; [exact L4 | exact L1 | exact L2 | intros X; exact X] | exact L3 | exact G0
                     | reflexivity | reflexivity | exact E].
Qed.
