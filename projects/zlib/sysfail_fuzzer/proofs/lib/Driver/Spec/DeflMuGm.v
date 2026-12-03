(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3
  RefDeflateHdr4 RefDeflateHdr5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvCore DeflInvMain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DeflMuDefs.
Import ListNotations.
Local Open Scope Z_scope.

Definition mu_P (s : deflate_state) : Z := ds_pending s + (ds_bi_valid s + 7) / 8.

 
Definition mu_same (s s' : deflate_state) : Prop :=
  cs_avail_in (ds_strm s') = cs_avail_in (ds_strm s) /\ ds_lookahead s' = ds_lookahead s
  /\ ds_match_available s' = ds_match_available s /\ ds_sym_next s' = ds_sym_next s /\ ds_level s' = ds_level s
  /\ ds_strstart s' = ds_strstart s /\ ds_block_start s' = ds_block_start s /\ ds_lit_bufsize s' = ds_lit_bufsize s
  /\ ds_status s' = ds_status s /\ ds_wrap s' = ds_wrap s.

Lemma mu_same_beta : forall s s', mu_same s s' -> mu_beta s' = mu_beta s /\ mu_blocks s' = mu_blocks s.
Proof.
  intros s s' (A & B & C & D & E & F & G & H & _). unfold mu_blocks, mu_beta. rewrite A, B, C, D, E, F, G, H. split; reflexivity.
Qed.

Lemma mu_run_P : forall s, mu_run s = mu_P s + ds_lit_bufsize s * 4 * mu_blocks s.
Proof. intros s. reflexivity. Qed.

 
Lemma bf_P : forall s, 0 <= ds_bi_valid s <= 16 ->
  mu_P (tr_flush_bits s) = mu_P s /\ 0 <= ds_bi_valid (tr_flush_bits s) < 8 /\ mu_same s (tr_flush_bits s)
  /\ cs_avail_out (ds_strm (tr_flush_bits s)) = cs_avail_out (ds_strm s) /\ ds_pending s <= ds_pending (tr_flush_bits s).
Proof.
  intros s B. unfold mu_P, mu_same, tr_flush_bits, bi_flush. cbv zeta.
  destruct (Z.eqb_spec (ds_bi_valid s) 16) as [E|E].
  - unfold put_short, put_byte. dsr. rewrite E.
    assert (D1 : (16 + 7) / 8 = 2) by reflexivity. assert (D2 : (0 + 7) / 8 = 0) by reflexivity.
    repeat split; lia.
  - destruct (Z.leb_spec 8 (ds_bi_valid s)) as [L|L].
    + unfold put_byte. dsr.
      replace (ds_bi_valid s + 7) with ((ds_bi_valid s - 8 + 7) + 1 * 8) by ring.
      rewrite Z.div_add by lia. repeat split; lia.
    + repeat split; lia.
Qed.

 
Lemma fp_mu : forall s, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_pending s -> ds_pending (tr_flush_bits s) < 2 ^ 32 ->
  0 <= cs_avail_out (ds_strm s) ->
  cs_avail_out (ds_strm s) - cs_avail_out (ds_strm (flush_pending s)) + mu_P (flush_pending s) = mu_P s
  /\ mu_same s (flush_pending s) /\ 0 <= cs_avail_out (ds_strm (flush_pending s)).
Proof.
  intros s B P0 P32 AO.
  destruct (bf_P s B) as (EP & B1 & MS & AO1 & PL).
  rewrite (flush_pending_eq s ltac:(lia)). cbv zeta.
  set (s1 := tr_flush_bits s) in *. clearbody s1.
  unfold fp_len. destruct (Z.ltb_spec (cs_avail_out (ds_strm s1)) (ds_pending s1)) as [LT|GE]; cbv beta iota.
  - destruct (Z.eqb_spec (cs_avail_out (ds_strm s1)) 0) as [Z0|Z0]; cbv beta iota.
    + split; [rewrite AO1, EP; ring|]. split; [exact MS | lia].
    + unfold fp_post. cbv zeta.
      unfold mu_P, mu_same, cs_emit in *. destruct MS as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
      repeat match goal with |- context [if ?c then _ else _] => destruct c end; dsr;
      repeat split; lia.
  - destruct (Z.eqb_spec (ds_pending s1) 0) as [Z0|Z0]; cbv beta iota.
    + split; [rewrite AO1, EP; ring|]. split; [exact MS | lia].
    + unfold fp_post. cbv zeta.
      unfold mu_P, mu_same, cs_emit in *. destruct MS as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
      repeat match goal with |- context [if ?c then _ else _] => destruct c end; dsr;
      repeat split; lia.
Qed.



Definition mu_H (s : deflate_state) : Z :=
  if (ds_status s =? INIT_STATE) || (ds_status s =? GZIP_STATE) then 16 else 0.
Definition mu_T (s : deflate_state) : Z :=
  if (ds_status s =? FINISH_STATE) && (ds_wrap s <=? 0) then 0 else 8.
Definition mu_F (s : deflate_state) : Z :=
  if ds_status s =? FINISH_STATE then 0 else ds_lit_bufsize s * 4.
Definition mu_gm (s : deflate_state) : Z := mu_run s + mu_H s + mu_T s + mu_F s.

Lemma gm_of_P : forall s s', mu_same s s' ->
  mu_gm s' - mu_gm s = mu_P s' - mu_P s.
Proof.
  intros s s' M. pose proof (mu_same_beta s s' M) as [_ EB].
  destruct M as (_ & _ & _ & _ & _ & _ & _ & H8 & H9 & H10).
  unfold mu_gm, mu_H, mu_T, mu_F. rewrite !mu_run_P, EB, H8, H9, H10. lia.
Qed.

Lemma same_refl : forall s, mu_same s s.
Proof. intros s. repeat split. Qed.

Lemma same_trans : forall s1 s2 s3, mu_same s1 s2 -> mu_same s2 s3 -> mu_same s1 s3.
Proof.
  intros s1 s2 s3 (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10) (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
  repeat split; congruence.
Qed.

Lemma slf_same : forall s v, mu_same s (set_last_flush s v) /\ mu_P (set_last_flush s v) = mu_P s
  /\ cs_avail_out (ds_strm (set_last_flush s v)) = cs_avail_out (ds_strm s)
  /\ ds_bi_valid (set_last_flush s v) = ds_bi_valid s /\ ds_pending (set_last_flush s v) = ds_pending s.
Proof. intros s v. unfold mu_same, mu_P. dsr. repeat split. Qed.

Lemma er_same : forall s e, mu_same s (fst (err_return s e)) /\ mu_P (fst (err_return s e)) = mu_P s
  /\ cs_avail_out (ds_strm (fst (err_return s e))) = cs_avail_out (ds_strm s).
Proof. intros s e. unfold err_return, mu_same, mu_P. cbn [fst]. dsr. repeat split. Qed.

 
Lemma pb_pending : forall s c, ds_pending (put_byte s c) = ds_pending s + 1. Proof. reflexivity. Qed.
Lemma pb_bits : forall s c, ds_bi_valid (put_byte s c) = ds_bi_valid s. Proof. reflexivity. Qed.
Lemma pb_strm : forall s c, ds_strm (put_byte s c) = ds_strm s. Proof. reflexivity. Qed.
Lemma pb_look : forall s c, ds_lookahead (put_byte s c) = ds_lookahead s. Proof. reflexivity. Qed.
Lemma pb_ma : forall s c, ds_match_available (put_byte s c) = ds_match_available s. Proof. reflexivity. Qed.
Lemma pb_sym : forall s c, ds_sym_next (put_byte s c) = ds_sym_next s. Proof. reflexivity. Qed.
Lemma pb_level : forall s c, ds_level (put_byte s c) = ds_level s. Proof. reflexivity. Qed.
Lemma pb_strstart : forall s c, ds_strstart (put_byte s c) = ds_strstart s. Proof. reflexivity. Qed.
Lemma pb_bstart : forall s c, ds_block_start (put_byte s c) = ds_block_start s. Proof. reflexivity. Qed.
Lemma pb_lit : forall s c, ds_lit_bufsize (put_byte s c) = ds_lit_bufsize s. Proof. reflexivity. Qed.
Lemma pb_status : forall s c, ds_status (put_byte s c) = ds_status s. Proof. reflexivity. Qed.
Lemma pb_wrap : forall s c, ds_wrap (put_byte s c) = ds_wrap s. Proof. reflexivity. Qed.
Lemma psm_eq : forall s b, putShortMSB s b = put_byte (put_byte s (Z.shiftr b 8)) (Z.land b 255). Proof. reflexivity. Qed.
Lemma ss_strm : forall s v, ds_strm (set_status s v) = ds_strm s. Proof. reflexivity. Qed.
Lemma ss_status : forall s v, ds_status (set_status s v) = v. Proof. reflexivity. Qed.
Lemma ss_pending : forall s v, ds_pending (set_status s v) = ds_pending s. Proof. reflexivity. Qed.
Lemma ss_bits : forall s v, ds_bi_valid (set_status s v) = ds_bi_valid s. Proof. reflexivity. Qed.
Lemma ss_look : forall s v, ds_lookahead (set_status s v) = ds_lookahead s. Proof. reflexivity. Qed.
Lemma ss_ma : forall s v, ds_match_available (set_status s v) = ds_match_available s. Proof. reflexivity. Qed.
Lemma ss_sym : forall s v, ds_sym_next (set_status s v) = ds_sym_next s. Proof. reflexivity. Qed.
Lemma ss_level : forall s v, ds_level (set_status s v) = ds_level s. Proof. reflexivity. Qed.
Lemma ss_strstart : forall s v, ds_strstart (set_status s v) = ds_strstart s. Proof. reflexivity. Qed.
Lemma ss_bstart : forall s v, ds_block_start (set_status s v) = ds_block_start s. Proof. reflexivity. Qed.
Lemma ss_lit : forall s v, ds_lit_bufsize (set_status s v) = ds_lit_bufsize s. Proof. reflexivity. Qed.
Lemma ss_wrap : forall s v, ds_wrap (set_status s v) = ds_wrap s. Proof. reflexivity. Qed.
Lemma st_strm : forall s v, ds_strm (set_strm s v) = v. Proof. reflexivity. Qed.
Lemma st_status : forall s v, ds_status (set_strm s v) = ds_status s. Proof. reflexivity. Qed.
Lemma st_pending : forall s v, ds_pending (set_strm s v) = ds_pending s. Proof. reflexivity. Qed.
Lemma st_bits : forall s v, ds_bi_valid (set_strm s v) = ds_bi_valid s. Proof. reflexivity. Qed.
Lemma st_look : forall s v, ds_lookahead (set_strm s v) = ds_lookahead s. Proof. reflexivity. Qed.
Lemma st_ma : forall s v, ds_match_available (set_strm s v) = ds_match_available s. Proof. reflexivity. Qed.
Lemma st_sym : forall s v, ds_sym_next (set_strm s v) = ds_sym_next s. Proof. reflexivity. Qed.
Lemma st_level : forall s v, ds_level (set_strm s v) = ds_level s. Proof. reflexivity. Qed.
Lemma st_strstart : forall s v, ds_strstart (set_strm s v) = ds_strstart s. Proof. reflexivity. Qed.
Lemma st_bstart : forall s v, ds_block_start (set_strm s v) = ds_block_start s. Proof. reflexivity. Qed.
Lemma st_lit : forall s v, ds_lit_bufsize (set_strm s v) = ds_lit_bufsize s. Proof. reflexivity. Qed.
Lemma st_wrap : forall s v, ds_wrap (set_strm s v) = ds_wrap s. Proof. reflexivity. Qed.
Lemma ca_out : forall c v, cs_avail_out (cset_adler c v) = cs_avail_out c. Proof. reflexivity. Qed.
Lemma ca_in : forall c v, cs_avail_in (cset_adler c v) = cs_avail_in c. Proof. reflexivity. Qed.
Hint Rewrite pb_pending pb_bits pb_strm pb_look pb_ma pb_sym pb_level pb_strstart pb_bstart pb_lit pb_status pb_wrap
  ss_strm ss_status ss_pending ss_bits ss_look ss_ma ss_sym ss_level ss_strstart ss_bstart ss_lit ss_wrap
  st_strm st_status st_pending st_bits st_look st_ma st_sym st_level st_strstart st_bstart st_lit st_wrap
  ca_out ca_in : mufld.

Section Front.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush <= 5.

  #[local] Abbreviation AO s := (cs_avail_out (ds_strm s)).
  #[local] Abbreviation DCORE := (DeflInvCore.dcore ws hs PBL ILEN OCAP tot0).

  Lemma fp_gm : forall s, DCORE s ->
    AO s - AO (flush_pending s) + mu_gm (flush_pending s) = mu_gm s /\ mu_same s (flush_pending s).
  Proof using HPBL.
    intros s D. pose proof (DeflInvCore.dcore_basics ws hs PBL ILEN OCAP tot0 HPBL s D) as BB.
    destruct (bf_P s ltac:(lia)) as (EP & B1 & _ & _ & _). unfold mu_P in EP.
    assert (U1 : (ds_bi_valid s + 7) / 8 < 3) by (apply Z.div_lt_upper_bound; lia).
    assert (U2 : 0 <= (ds_bi_valid (tr_flush_bits s) + 7) / 8) by (apply Z.div_pos; lia).
    destruct (fp_mu s ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (E & M & _).
    pose proof (gm_of_P s (flush_pending s) M) as G. split; [lia | exact M].
  Qed.

   
  Lemma f2_gm : forall s, DCORE s ->
    match f2_spec s flush with
    | F2Ret s2 _ | F2Hdr s2 | F2Fin s2 => AO s - AO s2 + mu_gm s2 = mu_gm s /\ mu_same s s2
    end.
  Proof using HPBL Hflush.
    intros s D. unfold f2_spec. cbv zeta.
    pose proof (DeflInvCore.dcore_set_last_flush ws hs PBL ILEN OCAP tot0 s flush D ltac:(lia)) as D0.
    destruct (slf_same s flush) as (M0 & P0 & A0 & _ & _).
    pose proof (gm_of_P s (set_last_flush s flush) M0) as G0.
    set (s0 := set_last_flush s flush) in *. clearbody s0.
    destruct (negb (ds_pending s0 =? 0)).
    - destruct (fp_gm s0 D0) as (E1 & M1).
      set (s1 := flush_pending s0) in *. clearbody s1.
      destruct (cs_avail_out (ds_strm s1) =? 0); cbv beta iota.
      + destruct (slf_same s1 (-1)) as (M2 & P2 & A2 & _ & _). pose proof (gm_of_P s1 _ M2) as G2.
        split; [lia | exact (same_trans _ _ _ (same_trans _ _ _ M0 M1) M2)].
      + destruct ((ds_status s1 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s1) =? 0)).
        * destruct (er_same s1 Z_BUF_ERROR) as (M2 & P2 & A2). destruct (err_return s1 Z_BUF_ERROR) as [s2 rc] eqn:ER.
          cbn [fst] in *. pose proof (gm_of_P s1 _ M2) as G2.
          split; [lia | exact (same_trans _ _ _ (same_trans _ _ _ M0 M1) M2)].
        * destruct (ds_status s1 =? FINISH_STATE); (split; [lia | exact (same_trans _ _ _ M0 M1)]).
    - destruct ((cs_avail_in (ds_strm s0) =? 0) && (RANK flush <=? RANK (ds_last_flush s)) && negb (flush =? Z_FINISH)).
      + destruct (er_same s0 Z_BUF_ERROR) as (M2 & P2 & A2). destruct (err_return s0 Z_BUF_ERROR) as [s2 rc] eqn:ER.
        cbn [fst] in *. pose proof (gm_of_P s0 _ M2) as G2. cbv beta iota.
        split; [lia | exact (same_trans _ _ _ M0 M2)].
      + cbv beta iota.
        destruct ((ds_status s0 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s0) =? 0)).
        * destruct (er_same s0 Z_BUF_ERROR) as (M2 & P2 & A2). destruct (err_return s0 Z_BUF_ERROR) as [s2 rc] eqn:ER.
          cbn [fst] in *. pose proof (gm_of_P s0 _ M2) as G2.
          split; [lia | exact (same_trans _ _ _ M0 M2)].
        * destruct (ds_status s0 =? FINISH_STATE); (split; [lia | exact M0]).
  Qed.

   
  Lemma hdr_flush : forall s s1, DCORE s -> (ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE) ->
    ds_status s1 = BUSY_STATE -> ds_bi_valid s1 = ds_bi_valid s -> ds_pending s <= ds_pending s1 <= ds_pending s + 16 ->
    cs_avail_out (ds_strm s1) = cs_avail_out (ds_strm s) -> cs_avail_in (ds_strm s1) = cs_avail_in (ds_strm s) ->
    ds_lookahead s1 = ds_lookahead s -> ds_match_available s1 = ds_match_available s -> ds_sym_next s1 = ds_sym_next s ->
    ds_level s1 = ds_level s -> ds_strstart s1 = ds_strstart s -> ds_block_start s1 = ds_block_start s ->
    ds_lit_bufsize s1 = ds_lit_bufsize s -> ds_wrap s1 = ds_wrap s ->
    AO s - AO (flush_pending s1) + mu_gm (flush_pending s1) <= mu_gm s
    /\ ds_status (flush_pending s1) = BUSY_STATE.
  Proof using HPBL.
    intros s s1 D SI SB B1 P1 A1 I1 L1 M1 N1 V1 T1 K1 Z1 W1.
    pose proof (DeflInvCore.dcore_basics ws hs PBL ILEN OCAP tot0 HPBL s D) as BB.
    destruct (bf_P s1 ltac:(lia)) as (EP & BT & _ & _ & _). unfold mu_P in EP.
    assert (U1 : (ds_bi_valid s1 + 7) / 8 < 3) by (apply Z.div_lt_upper_bound; lia).
    assert (U2 : 0 <= (ds_bi_valid (tr_flush_bits s1) + 7) / 8) by (apply Z.div_pos; lia).
    destruct (fp_mu s1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (E & M & _).
    destruct M as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10).
    split; [| rewrite C9; exact SB].
    assert (EB : mu_blocks (flush_pending s1) = mu_blocks s)
      by (unfold mu_blocks, mu_beta; rewrite C1, C2, C3, C4, C5, C6, C7, C8, I1, L1, M1, N1, V1, T1, K1, Z1; reflexivity).
    unfold mu_gm, mu_H, mu_T, mu_F. rewrite !mu_run_P, EB, C8, C9, C10, Z1, W1, SB.
    unfold mu_P in *.
    rewrite B1, A1 in E.
    destruct SI as [SI|SI]; rewrite SI; cbv [INIT_STATE GZIP_STATE BUSY_STATE FINISH_STATE Z.eqb Pos.eqb orb andb]; lia.
  Qed.

   
  Lemma hdr_ret : forall s s2, AO s - AO s2 + mu_gm s2 <= mu_gm s -> ds_status s2 = BUSY_STATE ->
    let '(s', r) := (if negb (ds_pending s2 =? 0) then (set_last_flush s2 (-1), Some Z_OK) else (s2, None)) in
    AO s - AO s' + mu_gm s' <= mu_gm s /\ ds_status s' = BUSY_STATE.
  Proof using.
    intros s s2 E SB. destruct (negb (ds_pending s2 =? 0)); [| split; assumption].
    destruct (slf_same s2 (-1)) as (M & P & A & _ & _). pose proof (gm_of_P s2 _ M) as G.
    split; [lia | rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 M))))))))); exact SB].
  Qed.

  Lemma zh_gm : forall s, DCORE s -> ds_status s = INIT_STATE ->
    let '(s', r) := deflate_zlib_header s in AO s - AO s' + mu_gm s' <= mu_gm s /\ ds_status s' = BUSY_STATE.
  Proof using HPBL.
    intros s D SI. pose proof (DeflInvCore.dcore_basics ws hs PBL ILEN OCAP tot0 HPBL s D) as BB.
    unfold deflate_zlib_header. cbv zeta.
    set (a := putShortMSB s _) in *.
    assert (Ka : ds_status a = ds_status s /\ ds_bi_valid a = ds_bi_valid s /\ ds_pending a = ds_pending s + 2
      /\ ds_strm a = ds_strm s /\ ds_lookahead a = ds_lookahead s /\ ds_match_available a = ds_match_available s
      /\ ds_sym_next a = ds_sym_next s /\ ds_level a = ds_level s /\ ds_strstart a = ds_strstart s
      /\ ds_block_start a = ds_block_start s /\ ds_lit_bufsize a = ds_lit_bufsize s /\ ds_wrap a = ds_wrap s)
      by (clear BB D; subst a; rewrite psm_eq; autorewrite with mufld; repeat split; first [reflexivity | lia]).
    clearbody a.
    match goal with |- context [flush_pending ?X] => set (s1 := X) end.
    assert (K : ds_status s1 = BUSY_STATE /\ ds_bi_valid s1 = ds_bi_valid s /\ ds_pending s <= ds_pending s1 <= ds_pending s + 16
      /\ cs_avail_out (ds_strm s1) = cs_avail_out (ds_strm s) /\ cs_avail_in (ds_strm s1) = cs_avail_in (ds_strm s)
      /\ ds_lookahead s1 = ds_lookahead s /\ ds_match_available s1 = ds_match_available s /\ ds_sym_next s1 = ds_sym_next s
      /\ ds_level s1 = ds_level s /\ ds_strstart s1 = ds_strstart s /\ ds_block_start s1 = ds_block_start s
      /\ ds_lit_bufsize s1 = ds_lit_bufsize s /\ ds_wrap s1 = ds_wrap s).
    { assert (K' : ds_status s1 = BUSY_STATE /\ ds_bi_valid s1 = ds_bi_valid a
        /\ ds_pending a <= ds_pending s1 <= ds_pending a + 4
        /\ cs_avail_out (ds_strm s1) = cs_avail_out (ds_strm a) /\ cs_avail_in (ds_strm s1) = cs_avail_in (ds_strm a)
        /\ ds_lookahead s1 = ds_lookahead a /\ ds_match_available s1 = ds_match_available a /\ ds_sym_next s1 = ds_sym_next a
        /\ ds_level s1 = ds_level a /\ ds_strstart s1 = ds_strstart a /\ ds_block_start s1 = ds_block_start a
        /\ ds_lit_bufsize s1 = ds_lit_bufsize a /\ ds_wrap s1 = ds_wrap a).
      { subst s1. clear BB D Ka.
        destruct (negb (ds_strstart a =? 0)); repeat split;
          first [reflexivity | (rewrite ?psm_eq, ?ss_pending, ?st_pending, ?pb_pending; lia)]. }
      clearbody s1. clear BB D.
      destruct Ka as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
      destruct K' as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13).
      rewrite A4 in B4, B5. repeat split; lia. }
    destruct K as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13).
    destruct (hdr_flush s s1 D (or_introl SI) K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11 K12 K13) as (E & SB).
    clearbody s1. exact (hdr_ret s (flush_pending s1) E SB).
  Qed.

  Lemma gh_gm : forall s, DCORE s -> ds_status s = GZIP_STATE ->
    let '(s', r) := deflate_gzip_header s in AO s - AO s' + mu_gm s' <= mu_gm s /\ ds_status s' = BUSY_STATE.
  Proof using HPBL.
    intros s D SG. pose proof (DeflInvCore.dcore_basics ws hs PBL ILEN OCAP tot0 HPBL s D) as BB.
    unfold deflate_gzip_header. cbv zeta.
    match goal with |- context [flush_pending ?X] => set (s1 := X) end.
    assert (K : ds_status s1 = BUSY_STATE /\ ds_bi_valid s1 = ds_bi_valid s /\ ds_pending s <= ds_pending s1 <= ds_pending s + 16
      /\ cs_avail_out (ds_strm s1) = cs_avail_out (ds_strm s) /\ cs_avail_in (ds_strm s1) = cs_avail_in (ds_strm s)
      /\ ds_lookahead s1 = ds_lookahead s /\ ds_match_available s1 = ds_match_available s /\ ds_sym_next s1 = ds_sym_next s
      /\ ds_level s1 = ds_level s /\ ds_strstart s1 = ds_strstart s /\ ds_block_start s1 = ds_block_start s
      /\ ds_lit_bufsize s1 = ds_lit_bufsize s /\ ds_wrap s1 = ds_wrap s).
    { subst s1. clear BB D. autorewrite with mufld. repeat split; first [reflexivity | lia]. }
    destruct K as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13).
    destruct (hdr_flush s s1 D (or_intror SG) K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11 K12 K13) as (E & SB).
    clearbody s1. exact (hdr_ret s (flush_pending s1) E SB).
  Qed.
End Front.

 
Definition vs (s : deflate_state) : Z := 8 * ds_pending s + ds_bi_valid s.

Lemma mu_P_vs : forall s, mu_P s = (vs s + 7) / 8.
Proof.
  intros s. unfold mu_P, vs. rewrite <- Z.add_assoc, Z.mul_comm, Z.div_add_l by lia. reflexivity.
Qed.

Lemma vs_le : forall s t k, 0 <= k -> vs t <= vs s + 8 * k -> mu_P t <= mu_P s + k.
Proof.
  intros s t k K L. rewrite !mu_P_vs.
  assert (E : (vs s + 8 * k + 7) / 8 = (vs s + 7) / 8 + k)
    by (replace (vs s + 8 * k + 7) with ((vs s + 7) + k * 8) by ring; apply Z.div_add; lia).
  rewrite <- E. apply Z.div_le_mono; lia.
Qed.

Lemma send_bits_vs : forall s v n, 0 <= ds_bi_valid s <= 16 -> 0 <= n <= 16 ->
  vs (send_bits s v n) = vs s + n /\ 0 <= ds_bi_valid (send_bits s v n) <= 16 /\ mu_same s (send_bits s v n)
  /\ cs_avail_out (ds_strm (send_bits s v n)) = cs_avail_out (ds_strm s) /\ ds_pending s <= ds_pending (send_bits s v n).
Proof.
  intros s v n B N. unfold send_bits, put_short, put_byte, vs, mu_same. cbv zeta.
  destruct (Z.ltb_spec (Buf_size - n) (ds_bi_valid s)) as [L|L]; dsr; unfold Buf_size in *; repeat split; lia.
Qed.

Lemma bi_windup_P : forall s, 0 <= ds_bi_valid s <= 16 ->
  mu_P (bi_windup s) = mu_P s /\ ds_bi_valid (bi_windup s) = 0 /\ mu_same s (bi_windup s)
  /\ cs_avail_out (ds_strm (bi_windup s)) = cs_avail_out (ds_strm s) /\ ds_pending s <= ds_pending (bi_windup s).
Proof.
  intros s B. unfold bi_windup, put_short, put_byte, mu_P, mu_same. cbv zeta.
  assert (D0 : (0 + 7) / 8 = 0) by reflexivity.
  destruct (Z.ltb_spec 8 (ds_bi_valid s)) as [L|L]; dsr.
  - assert (D2 : (ds_bi_valid s + 7) / 8 = 2).
    { replace (ds_bi_valid s + 7) with ((ds_bi_valid s - 9) + 2 * 8) by ring.
      rewrite Z.div_add by lia. rewrite Z.div_small by lia. reflexivity. }
    repeat split; lia.
  - destruct (Z.ltb_spec 0 (ds_bi_valid s)) as [L2|L2]; dsr.
    + assert (D1 : (ds_bi_valid s + 7) / 8 = 1).
      { replace (ds_bi_valid s + 7) with ((ds_bi_valid s - 1) + 1 * 8) by ring.
        rewrite Z.div_add by lia. rewrite Z.div_small by lia. reflexivity. }
      repeat split; lia.
    + assert (E0 : ds_bi_valid s = 0) by lia. rewrite E0. repeat split; lia.
Qed.

Lemma end_block_len : arr_get static_ltree_dl END_BLOCK = 7.
Proof. vm_compute. reflexivity. Qed.

Lemma tr_align_P : forall s, 0 <= ds_bi_valid s <= 16 ->
  mu_P (tr_align s) <= mu_P s + 2 /\ 0 <= ds_bi_valid (tr_align s) <= 16 /\ mu_same s (tr_align s)
  /\ cs_avail_out (ds_strm (tr_align s)) = cs_avail_out (ds_strm s) /\ ds_pending s <= ds_pending (tr_align s).
Proof.
  intros s B. unfold tr_align, send_code. cbv zeta. rewrite end_block_len.
  destruct (send_bits_vs s (Z.shiftl STATIC_TREES 1) 3 B ltac:(lia)) as (V1 & B1 & M1 & A1 & P1).
  set (s1 := send_bits s _ 3) in *. clearbody s1.
  destruct (send_bits_vs s1 (arr_get static_ltree_fc END_BLOCK) 7 B1 ltac:(lia)) as (V2 & B2 & M2 & A2 & P2).
  set (s2 := send_bits s1 _ 7) in *. clearbody s2.
  destruct (bf_P s2 B2) as (E3 & B3 & M3 & A3 & P3). change (bi_flush s2) with (tr_flush_bits s2).
  split; [rewrite E3; apply vs_le; lia|].
  split; [lia|]. split; [exact (same_trans _ _ _ (same_trans _ _ _ M1 M2) M3)|]. split; lia.
Qed.

Lemma ps_eq : forall s w, put_short s w = put_byte (put_byte s (Z.land w 255)) (Z.shiftr (wrap16 w) 8).
Proof. reflexivity. Qed.
Lemma tsb0_eq : forall s, tr_stored_block s None 0 0 =
  set_pending (put_short (put_short (bi_windup (send_bits s (Z.shiftl STORED_BLOCK 1 + 0) 3)) (wrap16 0)) (wrap16 (Z.lnot 0)))
    (ds_pending (put_short (put_short (bi_windup (send_bits s (Z.shiftl STORED_BLOCK 1 + 0) 3)) (wrap16 0)) (wrap16 (Z.lnot 0))) + 0).
Proof. reflexivity. Qed.
Lemma spd_pending : forall s v, ds_pending (set_pending s v) = v. Proof. reflexivity. Qed.
Lemma spd_bits : forall s v, ds_bi_valid (set_pending s v) = ds_bi_valid s. Proof. reflexivity. Qed.
Lemma spd_strm : forall s v, ds_strm (set_pending s v) = ds_strm s. Proof. reflexivity. Qed.
Lemma spd_look : forall s v, ds_lookahead (set_pending s v) = ds_lookahead s. Proof. reflexivity. Qed.
Lemma spd_ma : forall s v, ds_match_available (set_pending s v) = ds_match_available s. Proof. reflexivity. Qed.
Lemma spd_sym : forall s v, ds_sym_next (set_pending s v) = ds_sym_next s. Proof. reflexivity. Qed.
Lemma spd_level : forall s v, ds_level (set_pending s v) = ds_level s. Proof. reflexivity. Qed.
Lemma spd_strstart : forall s v, ds_strstart (set_pending s v) = ds_strstart s. Proof. reflexivity. Qed.
Lemma spd_bstart : forall s v, ds_block_start (set_pending s v) = ds_block_start s. Proof. reflexivity. Qed.
Lemma spd_lit : forall s v, ds_lit_bufsize (set_pending s v) = ds_lit_bufsize s. Proof. reflexivity. Qed.
Lemma spd_status : forall s v, ds_status (set_pending s v) = ds_status s. Proof. reflexivity. Qed.
Lemma spd_wrap : forall s v, ds_wrap (set_pending s v) = ds_wrap s. Proof. reflexivity. Qed.
Hint Rewrite spd_pending spd_bits spd_strm spd_look spd_ma spd_sym spd_level spd_strstart spd_bstart spd_lit spd_status
  spd_wrap : mufld.

Lemma tr_stored0_P : forall s, 0 <= ds_bi_valid s <= 16 ->
  mu_P (tr_stored_block s None 0 0) <= mu_P s + 5 /\ ds_bi_valid (tr_stored_block s None 0 0) = 0
  /\ mu_same s (tr_stored_block s None 0 0)
  /\ cs_avail_out (ds_strm (tr_stored_block s None 0 0)) = cs_avail_out (ds_strm s)
  /\ ds_pending s <= ds_pending (tr_stored_block s None 0 0) <= ds_pending s + 8.
Proof.
  intros s B. rewrite tsb0_eq.
  destruct (send_bits_vs s (Z.shiftl STORED_BLOCK 1 + 0) 3 B ltac:(lia)) as (V1 & B1 & M1 & A1 & P1).
  set (s1 := send_bits s _ 3) in *. clearbody s1.
  assert (QV : mu_P s1 <= mu_P s + 1) by (apply vs_le; lia).
  destruct (bi_windup_P s1 B1) as (E2 & B2 & M2 & A2 & P2).
  set (s2 := bi_windup s1) in *. clearbody s2.
  assert (Q1 : 0 <= (ds_bi_valid s1 + 7) / 8) by (apply Z.div_pos; lia).
  assert (QU : (ds_bi_valid s1 + 7) / 8 < 3) by (apply Z.div_lt_upper_bound; lia).
  rewrite !ps_eq. autorewrite with mufld.
  unfold mu_P, mu_same, vs in *. autorewrite with mufld.
  destruct M1 as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10).
  destruct M2 as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10).
  rewrite B2 in *. assert (D0 : (0 + 7) / 8 = 0) by reflexivity. rewrite D0 in *.
  repeat split; first [congruence | lia].
Qed.

Lemma gm_busy : forall s, ds_status s = BUSY_STATE -> mu_gm s = mu_run s + 8 + ds_lit_bufsize s * 4.
Proof. intros s SB. unfold mu_gm, mu_H, mu_T, mu_F. rewrite SB. cbv [BUSY_STATE INIT_STATE GZIP_STATE FINISH_STATE Z.eqb Pos.eqb orb andb]. ring. Qed.

Lemma gm_fin : forall s, ds_status s = FINISH_STATE -> mu_gm s <= mu_run s + 8 /\ (ds_wrap s <= 0 -> mu_gm s = mu_run s).
Proof.
  intros s SF. unfold mu_gm, mu_H, mu_T, mu_F. rewrite SF. cbv [BUSY_STATE INIT_STATE GZIP_STATE FINISH_STATE Z.eqb Pos.eqb orb andb].
  destruct (Z.leb_spec (ds_wrap s) 0); split; intros; lia.
Qed.

Lemma run_same : forall s t, mu_same s t -> mu_run t = mu_run s + (mu_P t - mu_P s).
Proof. intros s t M. destruct (mu_same_beta s t M) as [_ EB]. destruct M as (_&_&_&_&_&_&_&H8&_). rewrite !mu_run_P, EB, H8. ring. Qed.

Lemma blocks_beta0 : forall s t, mu_beta s = 0 -> mu_beta t = 0 -> ds_lit_bufsize t = ds_lit_bufsize s -> mu_blocks t = mu_blocks s.
Proof. intros s t A B L. unfold mu_blocks. rewrite A, B, L. reflexivity. Qed.

Lemma setst_run : forall s v, mu_run (set_status s v) = mu_run s /\ ds_lit_bufsize (set_status s v) = ds_lit_bufsize s
  /\ cs_avail_out (ds_strm (set_status s v)) = cs_avail_out (ds_strm s) /\ ds_status (set_status s v) = v
  /\ ds_wrap (set_status s v) = ds_wrap s.
Proof. intros s v. unfold mu_run, mu_blocks, mu_beta, mu_P. dsr. repeat split. Qed.

 
Lemma full_reset : forall t,
  let u := if ds_lookahead (clear_hash t) =? 0 then set_insert (set_block_start (set_strstart (clear_hash t) 0) 0) 0
           else clear_hash t in
  mu_P u = mu_P t /\ ds_bi_valid u = ds_bi_valid t /\ ds_pending u = ds_pending t /\ ds_status u = ds_status t
  /\ ds_lit_bufsize u = ds_lit_bufsize t /\ cs_avail_out (ds_strm u) = cs_avail_out (ds_strm t) /\ ds_wrap u = ds_wrap t
  /\ cs_avail_in (ds_strm u) = cs_avail_in (ds_strm t) /\ ds_lookahead u = ds_lookahead t
  /\ ds_match_available u = ds_match_available t /\ ds_sym_next u = ds_sym_next t /\ ds_level u = ds_level t
  /\ (ds_strstart u - ds_block_start u = 0 \/ (ds_strstart u = ds_strstart t /\ ds_block_start u = ds_block_start t)).
Proof.
  intros t. cbv zeta. unfold clear_hash, mu_P. cbv zeta. dsr.
  destruct (ds_lookahead t =? 0); dsr; repeat split; auto.
Qed.

 
Definition trailer_pre (s : deflate_state) : deflate_state :=
  let st := ds_strm s in
  if Z.eqb (ds_wrap s) 2 then
    let a := cs_adler st in let t := cs_total_in st in
    let s := put_byte s (Z.land a 255) in
    let s := put_byte s (Z.land (Z.shiftr a 8) 255) in
    let s := put_byte s (Z.land (Z.shiftr a 16) 255) in
    let s := put_byte s (Z.land (Z.shiftr a 24) 255) in
    let s := put_byte s (Z.land t 255) in
    let s := put_byte s (Z.land (Z.shiftr t 8) 255) in
    let s := put_byte s (Z.land (Z.shiftr t 16) 255) in
    put_byte s (Z.land (Z.shiftr t 24) 255)
  else
    let a := cs_adler st in
    let s := putShortMSB s (wrap32 (Z.shiftr a 16)) in
    putShortMSB s (Z.land a 65535).

Lemma gm_setwrap_fin : forall y, ds_status y = FINISH_STATE -> 0 < ds_wrap y ->
  mu_gm (set_wrap y (- ds_wrap y)) = mu_run y /\ cs_avail_out (ds_strm (set_wrap y (- ds_wrap y))) = cs_avail_out (ds_strm y).
Proof.
  intros y SF W. split; [| reflexivity].
  unfold mu_gm, mu_H, mu_T, mu_F, mu_run, mu_blocks, mu_beta, mu_P. dsr. rewrite SF.
  cbv [FINISH_STATE INIT_STATE GZIP_STATE Z.eqb Pos.eqb orb andb].
  replace (- ds_wrap y <=? 0) with true by (symmetry; apply Z.leb_le; lia). ring.
Qed.

Lemma gm_fin_pos : forall s, ds_status s = FINISH_STATE -> 0 < ds_wrap s -> mu_gm s = mu_run s + 8.
Proof.
  intros s SF W. unfold mu_gm, mu_H, mu_T, mu_F. rewrite SF. cbv [FINISH_STATE INIT_STATE GZIP_STATE Z.eqb Pos.eqb orb andb].
  replace (ds_wrap s <=? 0) with false by (symmetry; apply Z.leb_gt; lia). ring.
Qed.

Lemma trailer_eq : forall s, deflate_trailer s =
  (let s1 := flush_pending (trailer_pre s) in
   let s2 := if Z.ltb 0 (ds_wrap s1) then set_wrap s1 (- ds_wrap s1) else s1 in
   (s2, if negb (Z.eqb (ds_pending s2) 0) then Z_OK else Z_STREAM_END)).
Proof. intros s. reflexivity. Qed.

Lemma trailer_pre_facts : forall s, let x := trailer_pre s in
  ds_status x = ds_status s /\ ds_bi_valid x = ds_bi_valid s /\ ds_pending s <= ds_pending x <= ds_pending s + 8
  /\ cs_avail_out (ds_strm x) = cs_avail_out (ds_strm s) /\ cs_avail_in (ds_strm x) = cs_avail_in (ds_strm s)
  /\ ds_lookahead x = ds_lookahead s /\ ds_match_available x = ds_match_available s /\ ds_sym_next x = ds_sym_next s
  /\ ds_level x = ds_level s /\ ds_strstart x = ds_strstart s /\ ds_block_start x = ds_block_start s
  /\ ds_lit_bufsize x = ds_lit_bufsize s /\ ds_wrap x = ds_wrap s.
Proof.
  intros s x. subst x. unfold trailer_pre. cbv zeta.
  destruct (ds_wrap s =? 2); repeat split; first [reflexivity | (rewrite ?psm_eq; rewrite ?pb_pending; lia)].
Qed.

Section Core.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush <= 5.

  #[local] Abbreviation AO s := (cs_avail_out (ds_strm s)).
  #[local] Abbreviation DCORE := (DeflInvCore.dcore ws hs PBL ILEN OCAP tot0).
  #[local] Abbreviation ZB := (DeflInvCore.ZB ws hs PBL ILEN OCAP tot0).

   
  Hypothesis CFUNC_MU : forall s, ZB s -> ds_status s = BUSY_STATE ->
    run_mu_ok run_compress_func s flush
    /\ (snd (run_compress_func s flush) = block_done ->
        mu_beta (fst (run_compress_func s flush)) = 0 /\ cs_avail_in (ds_strm (fst (run_compress_func s flush))) = 0).

   
  Definition mu_mk : Z := if (1 <=? flush) && (flush <=? 3) then 6 else 0.

  Lemma mk_nonneg : 0 <= mu_mk.
  Proof using. unfold mu_mk. destruct ((1 <=? flush) && (flush <=? 3)); lia. Qed.

  Lemma mk_facts : forall s1, 0 <= ds_bi_valid s1 <= 16 -> ds_pending s1 = 0 -> ds_status s1 = BUSY_STATE ->
    ds_lookahead s1 = 0 -> ds_sym_next s1 = 0 -> ds_match_available s1 = 0 -> cs_avail_in (ds_strm s1) = 0 ->
    mu_beta s1 = 0 -> flush <> Z_FINISH -> flush <> Z_NO_FLUSH ->
    let m := (if flush =? Z_PARTIAL_FLUSH then tr_align s1
              else if negb (flush =? Z_BLOCK) then
                if flush =? Z_FULL_FLUSH then
                  if ds_lookahead (clear_hash (tr_stored_block s1 None 0 0)) =? 0
                  then set_insert (set_block_start (set_strstart (clear_hash (tr_stored_block s1 None 0 0)) 0) 0) 0
                  else clear_hash (tr_stored_block s1 None 0 0)
                else tr_stored_block s1 None 0 0
              else s1) in
    mu_P m <= mu_P s1 + mu_mk /\ 0 <= ds_bi_valid m <= 16 /\ ds_pending m <= 8 /\ 0 <= ds_pending m
    /\ ds_status m = BUSY_STATE /\ ds_lit_bufsize m = ds_lit_bufsize s1 /\ AO m = AO s1
    /\ mu_blocks m = mu_blocks s1 /\ mu_beta m = 0.
  Proof using Hflush.
    intros s1 BV1 P1 SB1 L1 SN1 MA1 AI1 BE NF NNF m.
    subst m. unfold mu_mk.
     
    pose proof (tr_align_P s1 BV1) as TA. pose proof (tr_stored0_P s1 BV1) as TS.
    pose proof (full_reset (tr_stored_block s1 None 0 0)) as FR. cbv zeta in FR.
    set (u := if ds_lookahead (clear_hash (tr_stored_block s1 None 0 0)) =? 0 then _ else _) in *.
    clearbody u.
    set (a := tr_align s1) in *. set (t := tr_stored_block s1 None 0 0) in *. clearbody a t.
    destruct TA as (E & B & M & A & PL). destruct (mu_same_beta s1 _ M) as [EB EBL].
    destruct M as (_&_&_&_&_&_&_&H8&H9&_).
    destruct TS as (TE & TB & TM & TA & TPL). destruct (mu_same_beta s1 _ TM) as [TEB TEBL].
    destruct TM as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10).
    destruct FR as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13).
    assert (TP : ds_pending a <= 8).
    { unfold mu_P in E. pose proof (Z.div_pos (ds_bi_valid a + 7) 8 ltac:(lia) ltac:(lia)).
      assert ((ds_bi_valid s1 + 7) / 8 < 3) by (apply Z.div_lt_upper_bound; lia). lia. }
    assert (BT : mu_beta u = 0).
    { unfold mu_beta in *. rewrite R8, R9, R10, R11, R12, C1, C2, C3, C4, C5, AI1, L1, MA1, SN1.
      rewrite AI1, L1, MA1, SN1 in BE. destruct (ds_level s1 =? 0); [| reflexivity].
      destruct R13 as [X|(X1 & X2)]; [lia | rewrite X1, X2, C6, C7; lia]. }
    assert (FC : flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 5) by (unfold Z_FINISH, Z_NO_FLUSH in *; lia).
    destruct FC as [FX|[FX|[FX|FX]]]; rewrite FX; cbv [Z_PARTIAL_FLUSH Z_BLOCK Z_FULL_FLUSH Z.eqb Z.leb Z.compare
      Pos.eqb Pos.compare Pos.compare_cont negb andb]; repeat split;
      first [congruence | (apply blocks_beta0; [exact BE | exact BT | congruence]) | lia].
  Qed.

  Lemma bb_gm : forall s3, ZB s3 -> ds_status s3 = BUSY_STATE ->
    AO s3 - AO (fst (blocks_body s3 flush)) + mu_gm (fst (blocks_body s3 flush)) <= mu_gm s3 + mu_mk.
  Proof using CFUNC_MU HPBL Hflush.
    intros s3 Z3 SB3. pose proof Z3 as (D3 & P03 & PO3). pose proof mk_nonneg as MK.
    destruct (CFUNC_MU s3 Z3 SB3) as (CF & DN).
    destruct (DeflInvCore.cfunc_inv ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                flush ltac:(lia) s3 Z3 SB3 ltac:(lia)) as (_ & CP).
    unfold run_mu_ok in CF. unfold blocks_body.
    destruct (run_compress_func s3 flush) as [s1 bs] eqn:ER. cbn [snd fst] in DN.
    destruct CP as (D1 & SB1 & FL1 & R).
    assert (L13 : ds_lit_bufsize s1 = ds_lit_bufsize s3)
      by (pose proof (DeflInvCore.co_pbl _ _ _ _ _ _ _ D1); pose proof (DeflInvCore.co_pbl _ _ _ _ _ _ _ D3); lia).
    pose proof (gm_busy s3 SB3) as G3.
    pose proof (DeflInvCore.dcore_basics ws hs PBL ILEN OCAP tot0 HPBL s1 D1) as BB1.
    destruct bs; cbn [block_state_eqb orb]; cbv zeta.
    -  
      cbn [mu_fin] in CF. pose proof (gm_busy s1 SB1) as G1.
      destruct (AO s1 =? 0); cbn [fst].
      + destruct (slf_same s1 (-1)) as (M & P & A & _ & _). pose proof (gm_of_P s1 _ M) as G. lia.
      + lia.
    -  
      cbn [mu_fin] in CF. destruct R as (P1 & PO1 & SN1 & L1 & MA1 & NF & NNF). destruct (DN eq_refl) as (BE & AI1).
      assert (BV1 : 0 <= ds_bi_valid s1 <= 16) by (clear - BB1; lia).
      pose proof (mk_facts s1 BV1 P1 SB1 L1 SN1 MA1 AI1 BE NF NNF) as KM. cbv zeta in KM.
      match goal with |- context [flush_pending ?X] => set (m := X) in * end.
      clearbody m.
      destruct KM as (KP & KB & KQ & KQ0 & KS & KL & KA & KMB & KBE).
      assert (U1 : (ds_bi_valid m + 7) / 8 < 3) by (apply Z.div_lt_upper_bound; lia).
      destruct (bf_P m KB) as (EP & BT & _ & _ & _). unfold mu_P in EP.
      assert (U2 : 0 <= (ds_bi_valid (tr_flush_bits m) + 7) / 8) by (apply Z.div_pos; lia).
      destruct (fp_mu m KB KQ0 ltac:(lia) ltac:(lia)) as (E & M & A).
      pose proof (run_same m _ M) as RM.
      assert (RS : mu_run m = mu_run s1 + (mu_P m - mu_P s1)) by (rewrite !mu_run_P, KMB, KL; ring).
      destruct M as (_&_&_&_&_&_&_&H8&H9&_).
      pose proof (gm_busy (flush_pending m) ltac:(rewrite H9; exact KS)) as GF.
      destruct (AO (flush_pending m) =? 0); cbn [fst].
      + destruct (slf_same (flush_pending m) (-1)) as (M2 & P2 & A2 & _ & _). pose proof (gm_of_P _ _ M2) as G2. lia.
      + lia.
    -  
      cbn [mu_fin] in CF. destruct (setst_run s1 FINISH_STATE) as (R1 & R2 & R3 & R4 & R5).
      destruct (gm_fin (set_status s1 FINISH_STATE) R4) as (GF & _).
      destruct (AO (set_status s1 FINISH_STATE) =? 0); cbn [fst].
      + destruct (slf_same (set_status s1 FINISH_STATE) (-1)) as (M2 & P2 & A2 & _ & _). pose proof (gm_of_P _ _ M2) as G2. lia.
      + lia.
    -  
      cbn [mu_fin] in CF. destruct (setst_run s1 FINISH_STATE) as (R1 & R2 & R3 & R4 & R5).
      destruct (gm_fin (set_status s1 FINISH_STATE) R4) as (GF & _). cbn [fst]. lia.
  Qed.

  Lemma gm_init_busy : forall s, ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE ->
    mu_gm (set_status s BUSY_STATE) + 16 = mu_gm s.
  Proof using.
    intros s SI. destruct (setst_run s BUSY_STATE) as (R1 & R2 & R3 & R4 & R5).
    rewrite (gm_busy _ R4), R1, R2. unfold mu_gm, mu_H, mu_T, mu_F.
    destruct SI as [SI|SI]; rewrite SI; cbv [BUSY_STATE INIT_STATE GZIP_STATE FINISH_STATE Z.eqb Pos.eqb orb andb]; ring.
  Qed.

   
  Lemma f3_gm : forall s2, DCORE s2 -> ds_status s2 <> FINISH_STATE ->
    AO s2 - AO (fst (f3_spec s2)) + mu_gm (fst (f3_spec s2)) <= mu_gm s2.
  Proof using HPBL.
    intros s2 D NF. unfold f3_spec. cbv zeta.
    destruct (DeflInvCore.dcore_status4 ws hs PBL ILEN OCAP tot0 s2 D) as [SI|[SG|[SB|SF]]].
    - replace (ds_status s2 =? INIT_STATE) with true by (rewrite SI; reflexivity). cbn [andb].
      destruct (Z.eqb_spec (ds_wrap s2) 0) as [W0|W0].
      + replace (ds_status (set_status s2 BUSY_STATE) =? INIT_STATE) with false by reflexivity. cbv beta iota.
        replace (ds_status (set_status s2 BUSY_STATE) =? GZIP_STATE) with false by reflexivity. cbv beta iota.
        cbn [fst]. pose proof (gm_init_busy s2 (or_introl SI)) as G. destruct (setst_run s2 BUSY_STATE) as (_ & _ & R3 & _). lia.
      + cbv beta iota. replace (ds_status s2 =? INIT_STATE) with true by (rewrite SI; reflexivity). cbv beta iota.
        pose proof (zh_gm ws hs PBL ILEN OCAP tot0 HPBL s2 D SI) as ZH.
        destruct (deflate_zlib_header s2) as [s' r] eqn:EZ. destruct ZH as (ZH & ZS).
        destruct r as [rc|]; cbv beta iota; [cbn [fst]; exact ZH|].
        replace (ds_status s' =? GZIP_STATE) with false by (rewrite ZS; reflexivity). cbn [fst]. exact ZH.
    - replace (ds_status s2 =? INIT_STATE) with false by (rewrite SG; reflexivity). cbn [andb]. cbv beta iota.
      replace (ds_status s2 =? INIT_STATE) with false by (rewrite SG; reflexivity). cbv beta iota.
      replace (ds_status s2 =? GZIP_STATE) with true by (rewrite SG; reflexivity). cbv beta iota.
      pose proof (gh_gm ws hs PBL ILEN OCAP tot0 HPBL s2 D SG) as GH.
      destruct (deflate_gzip_header s2) as [s' r] eqn:EG. destruct GH as (GH & _). cbn [fst]. exact GH.
    - replace (ds_status s2 =? INIT_STATE) with false by (rewrite SB; reflexivity). cbn [andb]. cbv beta iota.
      replace (ds_status s2 =? INIT_STATE) with false by (rewrite SB; reflexivity). cbv beta iota.
      replace (ds_status s2 =? GZIP_STATE) with false by (rewrite SB; reflexivity). cbv beta iota. cbn [fst]. lia.
    - exfalso. exact (NF SF).
  Qed.

   
  Lemma ct_gm : forall s4, 0 <= ds_bi_valid s4 <= 16 -> 0 <= ds_pending s4 <= 2 ^ 20 -> 0 <= AO s4 ->
    (flush = Z_FINISH -> ds_status s4 = FINISH_STATE) ->
    AO s4 - AO (fst (core_tail s4 flush)) + mu_gm (fst (core_tail s4 flush)) <= mu_gm s4.
  Proof using.
    intros s4 B4 P4 A4 SF. unfold core_tail.
    destruct (Z.eqb_spec flush Z_FINISH) as [F|F]; cbn [negb]; cbv beta iota; [| cbn [fst]; lia].
    destruct (Z.leb_spec (ds_wrap s4) 0) as [W|W]; cbv beta iota; [cbn [fst]; lia|].
    specialize (SF F). rewrite trailer_eq. cbv zeta.
    pose proof (trailer_pre_facts s4) as K. set (x := trailer_pre s4) in *. clearbody x.
    destruct K as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13).
    assert (U1 : (ds_bi_valid x + 7) / 8 < 3) by (apply Z.div_lt_upper_bound; lia).
    destruct (bf_P x ltac:(lia)) as (EP & BT & _ & _ & _). unfold mu_P in EP.
    assert (U2 : 0 <= (ds_bi_valid (tr_flush_bits x) + 7) / 8) by (apply Z.div_pos; lia).
    destruct (fp_mu x ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (E & M & A).
    destruct M as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10).
    set (y := flush_pending x) in *. clearbody y.
    assert (WY : 0 < ds_wrap y) by lia.
    assert (SY : ds_status y = FINISH_STATE) by congruence.
    replace (0 <? ds_wrap y) with true by (symmetry; apply Z.ltb_lt; exact WY). cbn [fst].
    destruct (gm_setwrap_fin y SY WY) as (GY & AY).
    pose proof (gm_fin_pos s4 SF ltac:(lia)) as G4.
    assert (BY : mu_blocks y = mu_blocks s4).
    { unfold mu_blocks, mu_beta. rewrite C1, C2, C3, C4, C5, C6, C7, C8, K5, K6, K7, K8, K9, K10, K11, K12. reflexivity. }
    rewrite GY, AY, G4, !mu_run_P, BY, C8, K12. unfold mu_P in *. rewrite K2 in EP. lia.
  Qed.

  

  Theorem core_gm : forall s, DCORE s -> 0 < AO s -> snd (deflate_core s flush) <> Z_STREAM_ERROR ->
    AO s - AO (fst (deflate_core s flush)) + mu_gm (fst (deflate_core s flush)) <= mu_gm s + mu_mk.
  Proof using CFUNC_MU HPBL Hflush.
    intros s D A0 NE. pose proof mk_nonneg as MK. assert (HF : 0 <= flush < 16) by lia.
    revert NE. rewrite deflate_core_front. unfold front_spec.
    pose proof (DeflInvCore.f1_inv ws hs PBL ILEN OCAP tot0 flush HF s D) as F1.
    destruct (f1_spec s flush) as [[s1 rc1]|] eqn:E1.
    - cbn [snd]. intros NE. exfalso. unfold f1_spec in E1.
      destruct (deflateStateCheck s || (Z_BLOCK <? flush) || (flush <? 0)).
      { injection E1 as _ X. subst rc1. exact (NE eq_refl). }
      destruct ((ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH)).
      { unfold err_return in E1. injection E1 as _ X. subst rc1. exact (NE eq_refl). }
      destruct (Z.eqb_spec (AO s) 0) as [Z0|Z0]; [lia | discriminate E1].
    - destruct F1 as (F5 & A0' & SFF).
      destruct (DeflInvCore.f2_inv ws hs PBL ILEN OCAP tot0 HPBL flush HF s D F5 A0') as [_ P2].
      pose proof (f2_gm ws hs PBL ILEN OCAP tot0 HPBL flush Hflush s D) as G2.
      destruct (f2_spec s flush) as [s2 rc2 | s2 | s2] eqn:E2.
      + cbn [fst snd]. intros _. destruct G2 as [G2 _]. lia.
      + destruct P2 as (Z2 & NF2 & A2 & K2). destruct G2 as [G2 _]. pose proof Z2 as (D2 & _ & _).
        pose proof (f3_gm s2 D2 NF2) as G3.
        destruct (DeflInvCore.f3_inv ws hs PBL ILEN OCAP tot0 HPBL s2 Z2 NF2) as (_ & _ & P3).
        destruct (f3_spec s2) as [s3 [rc3|]] eqn:E3; cbn [fst] in G3.
        * cbn [fst snd]. intros _. lia.
        * destruct P3 as (Z3 & SB3 & K3). unfold blocks_or_idle.
          destruct (blocks_cond s3 flush) eqn:BC.
          -- pose proof (bb_gm s3 Z3 SB3) as GB.
             destruct (DeflInvCore.blocks_inv ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds
                         HPBL flush HF s3 Z3 SB3 F5) as (_ & BP).
             destruct (blocks_body s3 flush) as [s4 [rc4|]] eqn:EB; cbn [fst] in GB.
             ++ cbn [fst snd]. intros _. lia.
             ++ destruct BP as (D4 & P4 & PO4 & SN4 & FS4 & NS4 & NNF4).
                pose proof (DeflInvCore.dcore_basics ws hs PBL ILEN OCAP tot0 HPBL s4 D4) as BB4.
                pose proof (ct_gm s4 ltac:(lia) ltac:(lia) ltac:(lia) FS4) as GT. intros _. lia.
          -- unfold blocks_cond in BC. rewrite SB3 in BC.
             destruct (Z.eqb_spec flush Z_NO_FLUSH) as [FN|FN].
             ++ cbn [fst snd]. intros _. lia.
             ++ exfalso. apply orb_false_iff in BC as [_ BC].
                try rewrite (proj2 (Z.eqb_neq flush Z_NO_FLUSH) FN) in BC.
                change (BUSY_STATE =? FINISH_STATE) with false in BC. cbn [negb andb] in BC. discriminate BC.
      + destruct P2 as (Z2 & SF2 & AI2 & A2 & K2). destruct G2 as [G2 _]. pose proof Z2 as (D2 & P02 & PO2).
        pose proof (DeflInvCore.dcore_basics ws hs PBL ILEN OCAP tot0 HPBL s2 D2) as BB2.
        destruct (di_finlook _ _ _ _ (DeflInvCore.co_inv _ _ _ _ _ _ _ D2) SF2) as [L0 _].
        unfold blocks_or_idle.
        replace (blocks_cond s2 flush) with false
          by (unfold blocks_cond; rewrite AI2, L0, SF2; cbn; destruct (negb (flush =? Z_NO_FLUSH)); reflexivity).
        destruct (Z.eqb_spec flush Z_NO_FLUSH) as [FN|FN].
        * cbn [fst snd]. intros _. lia.
        * pose proof (ct_gm s2 ltac:(lia) ltac:(lia) ltac:(lia) (fun _ => SF2)) as GT. intros _. lia.
  Qed.
End Core.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader DeflateGz RefDeflateRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflMuCf.
 
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Gm.
  Let CFUNC_ALL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DeflMuCf.cfunc_mu.

  

  Theorem deflate_gm_mu : forall (z : zstrm) (ds : deflate_state) (inp : list Z) (ao flush : Z), 0 <= flush <= 5 ->
    GzDinvFacts.gz_dinv z ds -> ds_gzhead ds = 0 -> ds_lit_bufsize ds <= ds_w_size ds ->
    RefDeflateRel.zcall_ok (mkZCall inp ao z) -> 0 < ao ->
    zr_rc (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush)) <> Z_STREAM_ERROR ->
    zlength (zr_output (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush)))
    + mu_gm (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush))
    <= mu_gm (set_strm ds (cstrm_of_call (mkZCall inp ao z))) + mu_mk flush.
  Proof using.
    intros z ds inp ao flush HF5 (DI0 & LB & AD & _) G0 LW ZC A0 NE.
    destruct (GzDinvFacts.DI_status ds DI0) as (N1 & N2 & N3 & N4).
    rewrite (ZdDeflGzU.deflate_gm_null GzHeader.gz_header_zero ds (mkZCall inp ao z) flush G0 N1 N2 N3 N4) in NE |- *.
    cbn [snd fst] in NE |- *. unfold zret_of_cs in NE |- *. cbn [zr_rc zr_output] in NE |- *.
    set (s := set_strm ds (cstrm_of_call (mkZCall inp ao z))) in *.
    pose proof (DeflInvCore.dcore_entry (ds_w_size ds) (ds_hash_size ds) (ds_lit_bufsize ds * 4) (zlength inp) ao
                  (zs_total_out z) ds (mkZCall inp ao z) DI0 ZC AD eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as D.
    fold s in D.
    assert (HF : 0 <= flush < 16) by lia.
    destruct (DeflInvCore.core_inv (ds_w_size ds) (ds_hash_size ds) (ds_lit_bufsize ds * 4) (zlength inp) ao (zs_total_out z)
                DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds LB flush HF s D) as (_ & D1 & _).
    pose proof (DeflInvCore.co_call _ _ _ _ _ _ _ D1) as CL1. pose proof (dc_out _ _ _ _ CL1) as OUT1.
    rewrite GzDinvFacts.zlength_cs_output.
    assert (AS : cs_avail_out (ds_strm s) = ao) by reflexivity.
    pose proof (core_gm (ds_w_size ds) (ds_hash_size ds) (ds_lit_bufsize ds * 4) (zlength inp) ao (zs_total_out z) LB flush HF5
                  (CFUNC_ALL (ds_w_size ds) (ds_hash_size ds) (ds_lit_bufsize ds * 4) (zlength inp) ao (zs_total_out z) LB
                     ltac:(lia) flush HF5)
                  s D ltac:(lia) NE) as G.
    lia.
  Qed.
End Gm.
