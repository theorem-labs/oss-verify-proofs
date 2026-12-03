(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflMuHrs to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/DeflInvRle.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvFbo DeflInvTfb RefFlushPend1 RefDeflFastOk DeflInvMain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflFastModel DeflInvStep DeflInvFw DeflInvFast DeflInvHuff.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateInvHash DeflateInvKeep OverlayFBS DeflRoom
  LmatchModel FillWinModel SendModel DeflFastModel DeflRleModel TreesTab RefFlushBlk11 RefFlushPend1 RefDeflFastOk RefDeflHuffOk RefDeflRleOk
  DeflInvTally DeflInvBits DeflInvTfb DeflInvLm DeflInvStep DeflInvFbo DeflInvFw DeflInvFast DeflInvHuff DeflInvRle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvStored RefDeflStored2 RefDeflStored3 RefDeflStored4 RefDeflStored5
  RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DeflMuDefs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

 
Lemma mu_bi_flush_strm : forall s, ds_strm (bi_flush s) = ds_strm s.
Proof. intros s. unfold bi_flush. destruct (ds_bi_valid s =? 16); [reflexivity|]. destruct (8 <=? ds_bi_valid s); reflexivity. Qed.

Lemma mu_fp_post_avail_out : forall t len,
  cs_avail_out (ds_strm (RefFlushPend1.fp_post t len)) = cs_avail_out (ds_strm t) - len.
Proof. intros t len. unfold RefFlushPend1.fp_post. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

Lemma mu_fp_post_pending : forall t len, ds_pending (RefFlushPend1.fp_post t len) = ds_pending t - len.
Proof. intros t len. unfold RefFlushPend1.fp_post. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

Lemma mu_fp_post_bi_valid : forall t len, ds_bi_valid (RefFlushPend1.fp_post t len) = ds_bi_valid t.
Proof. intros t len. unfold RefFlushPend1.fp_post. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

 
Lemma mu_bi_flush_vsize : forall s, 8 * ds_pending (bi_flush s) + ds_bi_valid (bi_flush s) = 8 * ds_pending s + ds_bi_valid s.
Proof.
  intros s. unfold bi_flush. destruct (Z.eqb_spec (ds_bi_valid s) 16) as [E|E].
  - cbn [put_short put_byte ds_pending ds_bi_valid set_bi_valid set_bi_buf set_pending set_pending_buf]. lia.
  - destruct (Z.leb_spec 8 (ds_bi_valid s)); [| lia].
    cbn [put_byte ds_pending ds_bi_valid set_bi_valid set_bi_buf set_pending set_pending_buf]. lia.
Qed.

Lemma mu_bi_flush_pending : forall s, ds_pending s <= ds_pending (bi_flush s).
Proof.
  intros s. unfold bi_flush. destruct (ds_bi_valid s =? 16).
  - cbn [put_short put_byte ds_pending set_bi_valid set_bi_buf set_pending set_pending_buf]. lia.
  - destruct (8 <=? ds_bi_valid s); [| lia]. cbn [put_byte ds_pending set_bi_valid set_bi_buf set_pending set_pending_buf]. lia.
Qed.

Lemma mu_bi_flush_bi_valid : forall s, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_valid (bi_flush s).
Proof.
  intros s B. unfold bi_flush. destruct (Z.eqb_spec (ds_bi_valid s) 16).
  - cbn [put_short put_byte ds_bi_valid set_bi_valid set_bi_buf set_pending set_pending_buf]. lia.
  - destruct (Z.leb_spec 8 (ds_bi_valid s)); [| lia]. cbn [put_byte ds_bi_valid set_bi_valid set_bi_buf set_pending set_pending_buf]. lia.
Qed.

 
Lemma mu_fwzap_eq : forall a b, DeflInvFw.fwzap a = DeflInvFw.fwzap b ->
  cs_avail_out (ds_strm a) = cs_avail_out (ds_strm b) /\ ds_pending a = ds_pending b /\ ds_bi_valid a = ds_bi_valid b
  /\ ds_lit_bufsize a = ds_lit_bufsize b /\ ds_match_available a = ds_match_available b /\ ds_sym_next a = ds_sym_next b
  /\ ds_level a = ds_level b /\ ds_strategy a = ds_strategy b.
Proof.
  intros a b E.
  split; [exact (f_equal (fun x => cs_avail_out (ds_strm x)) E)|]. split; [exact (f_equal ds_pending E)|].
  split; [exact (f_equal ds_bi_valid E)|]. split; [exact (f_equal ds_lit_bufsize E)|].
  split; [exact (f_equal ds_match_available E)|]. split; [exact (f_equal ds_sym_next E)|].
  split; [exact (f_equal ds_level E) | exact (f_equal ds_strategy E)].
Qed.

 
Lemma mu_blocks_drop1 : forall s s', ds_lit_bufsize s' = ds_lit_bufsize s -> 2 <= ds_lit_bufsize s ->
  mu_beta s' = mu_beta s - (ds_lit_bufsize s - 1) -> mu_blocks s' = mu_blocks s - 1.
Proof.
  intros s s' EL L2 EB. unfold mu_blocks. rewrite EL, EB.
  replace (mu_beta s - (ds_lit_bufsize s - 1) + (ds_lit_bufsize s - 2))
    with (mu_beta s + (ds_lit_bufsize s - 2) + (-1) * (ds_lit_bufsize s - 1)) by lia.
  rewrite Z.div_add by lia. lia.
Qed.

Lemma mu_blocks_mono : forall s s', ds_lit_bufsize s' = ds_lit_bufsize s -> 2 <= ds_lit_bufsize s ->
  mu_beta s' <= mu_beta s -> mu_blocks s' <= mu_blocks s.
Proof. intros s s' EL L2 EB. unfold mu_blocks. rewrite EL. apply Z.div_le_mono; lia. Qed.

Lemma mu_blocks_nonneg : forall s, 2 <= ds_lit_bufsize s -> 0 <= mu_beta s -> 0 <= mu_blocks s.
Proof. intros s L2 B. unfold mu_blocks. apply Z.div_pos; lia. Qed.

 
Lemma mu_ep_eq : forall a b, DeflateInvKeep.eproj a = DeflateInvKeep.eproj b ->
  ds_strm a = ds_strm b /\ ds_strstart a = ds_strstart b /\ ds_block_start a = ds_block_start b /\ ds_level a = ds_level b
  /\ ds_lit_bufsize a = ds_lit_bufsize b /\ ds_lookahead a = ds_lookahead b /\ ds_sym_next a = ds_sym_next b
  /\ ds_match_available a = ds_match_available b.
Proof.
  intros a b E.
  split; [exact (f_equal (fun x => ds_strm (fst x)) E)|]. split; [exact (f_equal (fun x => ds_strstart (fst x)) E)|].
  split; [exact (f_equal (fun x => ds_block_start (fst x)) E)|]. split; [exact (f_equal (fun x => ds_level (fst x)) E)|].
  split; [exact (f_equal (fun x => ds_lit_bufsize (fst x)) E)|]. split; [exact (f_equal (fun x => ds_lookahead (fst x)) E)|].
  split; [exact (f_equal (fun x => ds_sym_next (fst x)) E) | exact (f_equal (fun x => ds_match_available (fst x)) E)].
Qed.

Lemma mu_fp_post_keep : forall t len, let t' := RefFlushPend1.fp_post t len in
  cs_avail_in (ds_strm t') = cs_avail_in (ds_strm t) /\ ds_strstart t' = ds_strstart t /\ ds_block_start t' = ds_block_start t
  /\ ds_level t' = ds_level t /\ ds_lit_bufsize t' = ds_lit_bufsize t /\ ds_lookahead t' = ds_lookahead t
  /\ ds_sym_next t' = ds_sym_next t /\ ds_match_available t' = ds_match_available t.
Proof. intros t len. cbv zeta. unfold RefFlushPend1.fp_post. cbv zeta. destruct (_ =? 0); repeat split; reflexivity. Qed.

 
Lemma mu_fp0 : forall t, ds_bi_valid t = 0 -> 0 <= ds_pending t < 2 ^ 32 -> let t' := flush_pending t in
  cs_avail_out (ds_strm t) - cs_avail_out (ds_strm t') + ds_pending t' = ds_pending t /\ ds_bi_valid t' = 0
  /\ (ds_pending t <= cs_avail_out (ds_strm t) -> ds_pending t' = 0)
  /\ cs_avail_in (ds_strm t') = cs_avail_in (ds_strm t) /\ ds_strstart t' = ds_strstart t /\ ds_block_start t' = ds_block_start t
  /\ ds_level t' = ds_level t /\ ds_lit_bufsize t' = ds_lit_bufsize t /\ ds_lookahead t' = ds_lookahead t
  /\ ds_sym_next t' = ds_sym_next t /\ ds_match_available t' = ds_match_available t.
Proof.
  intros t B0 P. cbv zeta.
  assert (TF : tr_flush_bits t = t) by (unfold tr_flush_bits, bi_flush; rewrite B0; reflexivity).
  rewrite (RefFlushPend1.flush_pending_eq t ltac:(rewrite TF; lia)), TF. cbv zeta.
  assert (FL : RefFlushPend1.fp_len t = Z.min (cs_avail_out (ds_strm t)) (ds_pending t))
    by (unfold RefFlushPend1.fp_len; destruct (Z.ltb_spec (cs_avail_out (ds_strm t)) (ds_pending t)); lia).
  destruct (Z.eqb_spec (RefFlushPend1.fp_len t) 0) as [Z0|Z0]; cbv beta iota.
  - split; [lia|]. split; [exact B0|]. split; [lia|].
    repeat split; reflexivity.
  - destruct (mu_fp_post_keep t (RefFlushPend1.fp_len t)) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8).
    rewrite mu_fp_post_avail_out, mu_fp_post_pending, mu_fp_post_bi_valid.
    split; [lia|]. split; [exact B0|]. split; [lia|].
    repeat split; assumption.
Qed.

Lemma mu_awpost : forall t L, let t' := RefDeflStored2.awpost t L in
  cs_avail_out (ds_strm t') = cs_avail_out (ds_strm t) - L /\ cs_avail_in (ds_strm t') = cs_avail_in (ds_strm t)
  /\ ds_strstart t' = ds_strstart t /\ ds_block_start t' = ds_block_start t + L /\ ds_bi_valid t' = ds_bi_valid t
  /\ ds_pending t' = ds_pending t.
Proof. intros t L. cbv zeta. unfold RefDeflStored2.awpost. cbv zeta. repeat split; reflexivity. Qed.

Lemma mu_rbpost : forall t n, 0 < n <= cs_avail_in (ds_strm t) -> let t' := RefDeflStored3.rbpost t n in
  cs_avail_out (ds_strm t') = cs_avail_out (ds_strm t) - n /\ cs_avail_in (ds_strm t') = cs_avail_in (ds_strm t) - n
  /\ ds_strstart t' = ds_strstart t /\ ds_block_start t' = ds_block_start t /\ ds_bi_valid t' = ds_bi_valid t
  /\ ds_pending t' = ds_pending t.
Proof.
  intros t n Hn. cbv zeta. unfold RefDeflStored3.rbpost, read_buf. cbv zeta.
  assert (E0 : (if n <? cs_avail_in (ds_strm t) then n else cs_avail_in (ds_strm t)) = n)
    by (destruct (Z.ltb_spec n (cs_avail_in (ds_strm t))); lia).
  rewrite E0, (proj2 (Z.eqb_neq n 0)) by lia. cbv beta iota.
  destruct (ds_wrap t =? 1); [| destruct (ds_wrap t =? 2)]; repeat split; reflexivity.
Qed.

Lemma mu_hwpost : forall t, let t' := RefDeflStored6.hwpost t in
  ds_strm t' = ds_strm t /\ ds_pending t' = ds_pending t /\ ds_bi_valid t' = ds_bi_valid t /\ ds_bi_buf t' = ds_bi_buf t
  /\ ds_strstart t' = ds_strstart t /\ ds_block_start t' = ds_block_start t /\ ds_level t' = ds_level t
  /\ ds_lit_bufsize t' = ds_lit_bufsize t /\ ds_lookahead t' = ds_lookahead t /\ ds_sym_next t' = ds_sym_next t
  /\ ds_match_available t' = ds_match_available t /\ ds_w_size t' = ds_w_size t /\ ds_pending_buf_size t' = ds_pending_buf_size t.
Proof. intros t. cbv zeta. unfold RefDeflStored6.hwpost. destruct (_ <? _); repeat split; reflexivity. Qed.

 
Lemma mu_mid_post : forall t, 0 <= RefDeflStored9.mid_n t -> let t' := RefDeflStored9.mid_post t in
  ds_strstart t' - ds_block_start t' = ds_strstart t - ds_block_start t + RefDeflStored9.mid_n t /\ ds_bi_valid t' = ds_bi_valid t.
Proof.
  intros t H0. cbv zeta.
  assert (S2 : ds_strstart (RefDeflStored9.mid_s2 t) - ds_block_start (RefDeflStored9.mid_s2 t) = ds_strstart t - ds_block_start t
               /\ ds_bi_valid (RefDeflStored9.mid_s2 t) = ds_bi_valid t).
  { unfold RefDeflStored9.mid_s2. destruct (RefDeflStored9.mid_c t); [|split; reflexivity].
    unfold RefDeflStored7.slide2. cbv zeta.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn; (split; [lia | reflexivity]). }
  assert (NB : RefDeflStored9.mid_n t <= cs_avail_in (ds_strm (RefDeflStored9.mid_s2 t)))
    by (unfold RefDeflStored9.mid_n; destruct (Z.ltb_spec (cs_avail_in (ds_strm (RefDeflStored9.mid_s2 t))) (RefDeflStored9.mid_hv2 t)); lia).
  unfold RefDeflStored9.mid_post. destruct (Z.eqb_spec (RefDeflStored9.mid_n t) 0) as [Z0|Z0]; cbn [negb].
  - rewrite Z0. lia.
  - destruct (DeflInvStored.rbw_shape (RefDeflStored9.mid_s2 t) (RefDeflStored9.mid_n t) ltac:(lia)) as (st' & EQ & _).
    rewrite EQ. cbn. lia.
Qed.

Lemma mu_used_post : forall ain0 t, 0 <= ds_strstart t - ds_block_start t -> let t' := RefDeflStored9.used_post ain0 t in
  0 <= ds_strstart t' - ds_block_start t' <= ds_strstart t - ds_block_start t /\ ds_bi_valid t' = ds_bi_valid t.
Proof.
  intros ain0 t H0. cbv zeta. unfold RefDeflStored9.used_post, RefDeflStored6.hwpost. cbv zeta.
  assert (BU : forall u, ds_bi_valid (RefDeflStored9.upd_used t u) = ds_bi_valid t).
  { intros u. unfold RefDeflStored9.upd_used, RefDeflStored6.upd_big, RefDeflStored6.upd_cp, RefDeflStored6.upd_slide. cbv zeta.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity. }
  destruct (negb (RefDeflStored6.sused ain0 t =? 0)).
  - destruct (_ <? _); cbn [ds_strstart ds_block_start ds_bi_valid set_high_water set_block_start]; (split; [lia | apply BU]).
  - destruct (_ <? _); cbn [ds_strstart ds_block_start ds_bi_valid set_high_water]; (split; [lia | reflexivity]).
Qed.

 
Lemma mu_emit_fields : forall flush h, DeflInvBits.bits_ok h -> 0 <= RefDeflStored8.tlast flush h <= 1 ->
  0 <= RefDeflStored8.tlen h <= 65535 -> ds_pending h = 0 ->
  let s4 := RefDeflStored9.fin_emit flush h in
  cs_avail_out (ds_strm h) - cs_avail_out (ds_strm s4) + ds_pending s4 <= (ds_bi_valid h + 42) / 8 + RefDeflStored8.tlen h
  /\ ds_bi_valid s4 = 0
  /\ cs_avail_in (ds_strm s4) = cs_avail_in (ds_strm h) /\ ds_strstart s4 = ds_strstart h
  /\ ds_block_start s4 = ds_block_start h + RefDeflStored8.tlen h
  /\ ds_level s4 = ds_level h /\ ds_lit_bufsize s4 = ds_lit_bufsize h /\ ds_lookahead s4 = ds_lookahead h
  /\ ds_sym_next s4 = ds_sym_next h /\ ds_match_available s4 = ds_match_available h.
Proof.
  intros flush h BOK LST LEN P0. cbv zeta. unfold RefDeflStored9.fin_emit. cbv zeta.
  remember (RefDeflStored8.tlen h) as len eqn:EL in *.
  remember (RefDeflStored8.tlast flush h) as lst eqn:ELS in *.
  destruct (DeflInvBits.tr_stored_block_bits h (Some (ds_block_start h)) len lst BOK LST ltac:(lia)) as (_ & VB & BV2 & PD2).
  unfold DeflInvBits.bvol in VB. rewrite P0 in VB, PD2.
  destruct (mu_ep_eq _ _ (DeflateInvKeep.ep_tr_stored_block h (Some (ds_block_start h)) len lst))
    as (Est2 & Ess2 & Ebs2 & Elv2 & Elb2 & Elk2 & Esn2 & Ema2).
  remember (tr_stored_block h (Some (ds_block_start h)) len lst) as s2 eqn:E2 in *.
  rewrite BV2 in VB.
  destruct (mu_fp0 (set_block_start s2 (ds_block_start s2 + len)) BV2
              ltac:(cbn [ds_pending set_block_start]; try change (2 ^ 32) with 4294967296; lia))
    as (F1 & F2 & _ & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
  remember (flush_pending (set_block_start s2 (ds_block_start s2 + len))) as s4 eqn:E4 in *.
  cbn [ds_strm ds_pending ds_strstart ds_block_start ds_level ds_lit_bufsize ds_lookahead ds_sym_next ds_match_available
       set_block_start] in F1, F4, F5, F6, F7, F8, F9, F10, F11.
  rewrite Est2 in F1, F4. rewrite Ess2 in F5. rewrite Ebs2 in F6. rewrite Elv2 in F7. rewrite Elb2 in F8. rewrite Elk2 in F9.
  rewrite Esn2 in F10. rewrite Ema2 in F11.
  assert (PDB : ds_pending s2 - len <= (ds_bi_valid h + 42) / 8) by (apply Z.div_le_lower_bound; lia).
  split; [lia|]. split; [exact F2|]. split; [exact F4|]. split; [exact F5|]. split; [lia|].
  repeat split; assumption.
Qed.

Lemma mu_fin_nonneg : forall b s, 128 <= ds_lit_bufsize s <= 32768 -> 0 <= mu_fin b s.
Proof. intros b s L. unfold mu_fin. destruct b; lia. Qed.

 
Lemma mu_fin_close : forall a p b42 b7 len L Q4 Q f, a + p <= b42 + len -> b42 <= b7 + 5 -> 5 + len + L * 4 * Q4 <= L * 4 * Q ->
  0 <= f -> a + (p + L * 4 * Q4) <= b7 + L * 4 * Q + f.
Proof. intros. lia. Qed.

 
Lemma mu_ceil : forall L b, 2 <= L -> 0 <= b -> b <= (L - 1) * ((b + (L - 2)) / (L - 1)).
Proof.
  intros L b HL Hb. pose proof (Z.div_mod (b + (L - 2)) (L - 1) ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound (b + (L - 2)) (L - 1) ltac:(lia)) as M. lia.
Qed.

Lemma mu_pay : forall L b len, 128 <= L -> 0 <= len <= b -> (L - 1 <= len \/ (len = b /\ 0 < b)) ->
  5 + len + L * 4 * ((b - len + (L - 2)) / (L - 1)) <= L * 4 * ((b + (L - 2)) / (L - 1)).
Proof.
  intros L b len HL Hlen H. destruct H as [H | [-> Hb]].
  - set (y := b - len + (L - 2)).
    replace (b + (L - 2)) with (y + len) by (unfold y; lia).
    pose proof (Z.mul_div_le y (L - 1) ltac:(lia)) as M1. pose proof (Z.mul_div_le len (L - 1) ltac:(lia)) as M2.
    assert (Q : y / (L - 1) + len / (L - 1) <= (y + len) / (L - 1)) by (apply Z.div_le_lower_bound; lia).
    assert (K : 1 <= len / (L - 1)) by (apply Z.div_le_lower_bound; lia).
    pose proof (Z.div_mod len (L - 1) ltac:(lia)) as D. pose proof (Z.mod_pos_bound len (L - 1) ltac:(lia)) as R.
    pose proof (Z.mul_le_mono_nonneg_l _ _ (L * 4) ltac:(lia) Q) as Q4.
    pose proof (Z.mul_le_mono_nonneg_l 1 (len / (L - 1)) (3 * L + 1) ltac:(lia) K) as K3.
    lia.
  - replace (b - b + (L - 2)) with (L - 2) by lia. rewrite (Z.div_small (L - 2) (L - 1)) by lia.
    pose proof (mu_ceil L b ltac:(lia) ltac:(lia)) as C.
    assert (K : 1 <= (b + (L - 2)) / (L - 1)) by (apply Z.div_le_lower_bound; lia).
    pose proof (Z.mul_le_mono_nonneg_l 1 ((b + (L - 2)) / (L - 1)) (3 * L + 1) ltac:(lia) K) as K3.
    lia.
Qed.

Section MU.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.

  

  Lemma mu_fbo_cost : forall rm hb fz s last, 0 <= rm -> drunR rm hb fz ws hs PBL ILEN OCAP tot0 s -> (last = 0 \/ last = 1) ->
    let s' := flush_block_only s last in
    cs_avail_out (ds_strm s) - cs_avail_out (ds_strm s') + ds_pending s' + (ds_bi_valid s' + 7) / 8 <= ds_lit_bufsize s * 4.
  Proof using HPBL.
    intros rm hb fz s last Hrm D Hl. cbv zeta.
    destruct (DeflInvFbo.drun_FBS _ _ _ _ _ _ _ _ _ s last Hrm D Hl) as [syms F].
    pose proof D as [P P0 PO0]. pose proof P as [C I CL Ews Ehs Epbl Sst Swr Slz Sfl].
    assert (HL512 : 128 <= ds_lit_bufsize s) by lia.
    assert (LBH : ds_lit_bufsize s <= 2 ^ 15).
    { rewrite (cf_lbs _ C). pose proof (cf_hbits _ C). apply Z.pow_le_mono_r; lia. }
    pose proof (DeflInvMain.tfb_room_holds syms s _ _ _ F HL512) as ROOM. cbv zeta in ROOM. destruct ROOM as (RV & RB1 & RB2 & RB3).
    unfold DeflRoom.vsize in RV. rewrite (cf_bl _ C) in RV.
    pose proof (DeflInvTfb.tfb_fields s (DeflInvFbo.fbo_buf s) (DeflInvFbo.fbo_len s) last) as TF0.
    remember (tr_flush_block s (DeflInvFbo.fbo_buf s) (DeflInvFbo.fbo_len s) last) as s1 eqn:Es1.
    destruct TF0 as (F1 & F2 & F3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F25 & _ & F27 & F28 & _).
    assert (E' : flush_block_only s last = flush_pending (set_block_start s1 (ds_strstart s1))).
    { unfold flush_block_only. fold (DeflInvFbo.fbo_buf s) (DeflInvFbo.fbo_len s). rewrite <- Es1. reflexivity. }
    rewrite E'.
    set (s2 := set_block_start s1 (ds_strstart s1)).
    assert (V2 : 8 * ds_pending (bi_flush s2) + ds_bi_valid (bi_flush s2) + 80 <= 8 * (ds_lit_bufsize s * 4))
      by (rewrite mu_bi_flush_vsize; subst s2; cbn [ds_pending ds_bi_valid set_block_start]; lia).
    assert (A2 : cs_avail_out (ds_strm (bi_flush s2)) = cs_avail_out (ds_strm s))
      by (rewrite mu_bi_flush_strm; subst s2; cbn [ds_strm set_block_start]; rewrite F27; reflexivity).
    pose proof (mu_bi_flush_pending s2) as PN. subst s2. cbn [ds_pending set_block_start] in PN.
    pose proof (mu_bi_flush_bi_valid (set_block_start s1 (ds_strstart s1)) ltac:(cbn [ds_bi_valid set_block_start]; lia)) as BV.
    set (s2 := set_block_start s1 (ds_strstart s1)) in *.
    rewrite RefFlushPend1.flush_pending_eq by (unfold tr_flush_bits; lia).
    unfold tr_flush_bits. set (t := bi_flush s2) in *. cbv zeta.
    destruct (RefFlushPend1.fp_len t =? 0).
    - rewrite A2. Z.div_mod_to_equations. lia.
    - rewrite mu_fp_post_avail_out, mu_fp_post_pending, mu_fp_post_bi_valid, A2. Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma mu_drun_bits : forall rm hb fz s, 0 <= rm -> drunR rm hb fz ws hs PBL ILEN OCAP tot0 s -> 0 <= ds_bi_valid s <= 16.
  Proof using HPBL.
    intros rm hb fz s Hrm D.
    destruct (DeflInvFbo.fbo_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL rm hb fz s 0
                Hrm D ltac:(left; reflexivity)) as (OK & _).
    unfold RefDeflFastOk.fbo_ok in OK. cbv zeta in OK. destruct OK as (_ & _ & ((BV & _) & _) & _). exact BV.
  Qed.

   
  Definition mu_step (s s' : deflate_state) : Prop :=
    cs_avail_out (ds_strm s) - cs_avail_out (ds_strm s') + mu_run s' <= mu_run s.

  Lemma mu_step_refl : forall s, mu_step s s.
  Proof using HPBL. intros s. unfold mu_step. lia. Qed.

  Lemma mu_step_trans : forall a b c, mu_step a b -> mu_step b c -> mu_step a c.
  Proof using HPBL. intros a b c. unfold mu_step. lia. Qed.

   
  Lemma mu_step_frame : forall s s', cs_avail_out (ds_strm s') = cs_avail_out (ds_strm s) -> ds_pending s' = ds_pending s ->
    ds_bi_valid s' = ds_bi_valid s -> ds_lit_bufsize s' = ds_lit_bufsize s -> 2 <= ds_lit_bufsize s ->
    mu_beta s' <= mu_beta s -> mu_step s s'.
  Proof using HPBL.
    intros s s' A P B L L2 M. pose proof (mu_blocks_mono s s' L L2 M) as MB.
    unfold mu_step, mu_run. rewrite A, P, B, L.
    pose proof (Z.mul_le_mono_nonneg_l _ _ (ds_lit_bufsize s * 4) ltac:(lia) MB). lia.
  Qed.

   
  Lemma mu_step_block : forall s, drunR 0 0 true ws hs PBL ILEN OCAP tot0 s -> ds_sym_next s = ds_sym_end s ->
    mu_step s (flush_block_only s 0).
  Proof using HPBL.
    intros s D SE.
    pose proof (mu_fbo_cost 0 0 true s 0 ltac:(lia) D ltac:(left; reflexivity)) as COST. cbv zeta in COST.
    destruct (DeflInvFbo.fbo_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL 0 0 true s 0
                ltac:(lia) D ltac:(left; reflexivity)) as (OK & _ & SN & _ & FR).
    cbv zeta in SN, FR. unfold RefDeflFastOk.fbo_ok in OK. cbv zeta in OK. destruct OK as (_ & _ & (BI & _) & _).
    destruct BI as (BV & _).
    pose proof D as [P P0 PO0]. pose proof P as [C I CL Ews Ehs Epbl Sst Swr Slz Sfl].
    set (s' := flush_block_only s 0) in *.
    assert (EB : mu_beta s' = mu_beta s - (ds_lit_bufsize s - 1)).
    { unfold mu_beta. rewrite (DeflInvFbo.ff_avail_in _ _ FR), (DeflInvFbo.ff_lookahead _ _ FR), (DeflInvFbo.ff_match_available _ _ FR),
        (DeflInvFbo.ff_level _ _ FR), SN, SE, (cf_symend _ C), (proj2 (Z.eqb_neq _ _) Slz), Z.div_mul by lia.
      change (0 / 3) with 0. lia. }
    pose proof (mu_blocks_drop1 s s' (DeflInvFbo.ff_lit_bufsize _ _ FR) ltac:(lia) EB) as DB.
    unfold mu_step, mu_run. rewrite DB, (DeflInvFbo.ff_lit_bufsize _ _ FR), P0.
    replace (ds_lit_bufsize s * 4 * (mu_blocks s - 1)) with (ds_lit_bufsize s * 4 * mu_blocks s - ds_lit_bufsize s * 4) by ring.
    assert (0 <= (ds_bi_valid s + 7) / 8) by (apply Z.div_pos; lia). lia.
  Qed.

   
  Lemma mu_lit_sym : forall x, ds_sym_next (fst (DeflFastModel.lit_core x)) = ds_sym_next x + 3.
  Proof using HPBL. intros x. unfold DeflFastModel.lit_core, tr_tally_lit. cbv zeta. cbn. lia. Qed.

  Lemma mu_hbody : forall s, drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> 1 <= ds_lookahead s -> ~ lz_strat s ->
    mu_step s (fst (DeflInvHuff.hbody s)) /\ snd (DeflInvHuff.hbody s) <> LBreak.
  Proof using HPBL.
    intros s D Hlook NLZ. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    assert (I0 : dinvR 3 0 true (set_match_length s 0)).
    { apply (DeflInvStep.dinv_set_match_length 3 0 true true s 0 I);
        [unfold MAX_MATCH; lia | intros _ _ _; unfold MIN_MATCH; lia | intros _ _ B; exfalso; exact (NLZ B) | intros _ B; exfalso; exact (NLZ B)]. }
    assert (C0 : dcfg (set_match_length s 0)) by (apply DeflInvStep.dcfg_set_match_length; exact C).
    assert (D0 : drunR 3 0 true ws hs PBL ILEN OCAP tot0 (set_match_length s 0))
      by exact (DeflInvFast.drun_lzf _ _ _ _ _ _ _ _ _ _ _ _ _ _ D I0 C0 ltac:(constructor; reflexivity)).
    destruct (DeflInvFast.lit_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL 0 true
                (set_match_length s 0) ltac:(lia) D0 Hlook ltac:(intros B; exfalso; exact (NLZ B))) as [_ LP].
    pose proof (mu_lit_sym (set_match_length s 0)) as SY.
    unfold DeflInvHuff.hbody. destruct (DeflFastModel.lit_core (set_match_length s 0)) as [s1 b]. cbn [fst] in SY.
    destruct LP as (D1 & LF & L1 & S1 & Hb).
    assert (STEP1 : mu_step s s1).
    { apply mu_step_frame; [exact (f_equal cs_avail_out (DeflInvFast.zf_strm _ _ LF)) | exact (DeflInvFast.zf_pending _ _ LF)
                           | exact (DeflInvFast.zf_bi_valid _ _ LF) | exact (DeflInvFast.zf_lbs _ _ LF) | lia |].
      unfold mu_beta. rewrite (DeflInvFast.zf_strm _ _ LF), L1, (DeflInvFast.zf_ma _ _ LF), SY, (DeflInvFast.zf_level _ _ LF).
      cbn [ds_strm ds_lookahead ds_match_available ds_sym_next ds_level set_match_length].
      rewrite (proj2 (Z.eqb_neq _ _) Slz). replace (ds_sym_next s + 3) with (ds_sym_next s + 1 * 3) by lia. rewrite Z.div_add by lia. lia. }
    unfold DeflFastModel.after_tally. destruct b.
    - unfold flush_block. cbv zeta.
      assert (BL : mu_step s1 (flush_block_only s1 0)) by (apply mu_step_block; [exact D1 | apply Z.eqb_eq; symmetry; exact Hb]).
      destruct (cs_avail_out (ds_strm (flush_block_only s1 0)) =? 0); cbn [fst snd];
        (split; [exact (mu_step_trans _ _ _ STEP1 BL) | discriminate]).
    - cbn [fst snd]. split; [exact STEP1 | discriminate].
  Qed.

  Lemma mu_huff_body : forall flush s, drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> ~ lz_strat s ->
    mu_step s (fst (deflate_huff_body s flush))
    /\ (snd (deflate_huff_body s flush) = LBreak -> cs_avail_in (ds_strm (fst (deflate_huff_body s flush))) = 0).
  Proof using HPBL.
    intros flush s D NLZ. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    rewrite DeflInvHuff.deflate_huff_body_eq.
    destruct (Z.eqb_spec (ds_lookahead s) 0) as [Hl|Hl].
    - pose proof (DeflInvFast.drun_dwin _ _ _ _ _ _ _ _ _ D) as W.
      destruct (DeflInvFw.fw_run _ _ _ _ _ _ W ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)) as (W1 & Z1 & L1 & CONS & EX & _).
      cbv zeta in *.
      set (s1 := fill_window s) in *.
      destruct (mu_fwzap_eq s1 s Z1) as (Eao & Epd & Ebv & Elb & Ema & Esn & Elv & Est).
      assert (FS : mu_step s s1).
      { apply mu_step_frame; [exact Eao | exact Epd | exact Ebv | exact Elb | lia |].
        unfold mu_beta. rewrite Ema, Esn, Elv, (proj2 (Z.eqb_neq _ _) Slz). lia. }
      destruct (Z.eqb_spec (ds_lookahead s1) 0) as [E0|E0].
      + destruct (flush =? Z_NO_FLUSH); cbn [fst snd]; split; try exact FS; try discriminate.
        intros _. destruct EX as [X|X]; [exact X | unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in X; lia].
      + pose proof (DeflInvFast.dwin_drun _ _ _ _ _ _ _ _ _ _ D W1 Z1) as D1.
        assert (NLZ1 : ~ lz_strat s1) by (unfold lz_strat in *; rewrite Est; exact NLZ).
        destruct (mu_hbody s1 D1 ltac:(lia) NLZ1) as [ST NB].
        split; [exact (mu_step_trans _ _ _ FS ST) | intros X; exfalso; exact (NB X)].
    - pose proof (di_look _ _ _ _ I) as LK.
      destruct (mu_hbody s D ltac:(lia) NLZ) as [ST NB]. split; [exact ST | intros X; exfalso; exact (NB X)].
  Qed.

  Lemma mu_huff_loop : forall n flush s, 0 <= flush <= 5 -> drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> ~ lz_strat s ->
    DeflInvFast.lzm s < Z.of_nat n ->
    mu_step s (fst (deflate_huff_loop n s flush))
    /\ (snd (deflate_huff_loop n s flush) = None -> cs_avail_in (ds_strm (fst (deflate_huff_loop n s flush))) = 0).
  Proof using HPBL.
    induction n as [|n IH]; intros flush s HF D NLZ HM.
    { exfalso. unfold DeflInvFast.lzm in HM. pose proof (di_look _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))).
      pose proof (dc_ai _ _ _ _ (dp_call _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))). cbn in HM. lia. }
    rewrite DeflInvHuff.deflate_huff_loop_step.
    destruct (mu_huff_body flush s D NLZ) as [ST AI].
    pose proof (DeflInvHuff.htrip_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL flush) as HT.
    try specialize (HT HF).
    destruct (HT s D NLZ) as [_ TP]. clear HT.
    destruct (deflate_huff_body s flush) as [s1 o]. cbn [fst snd] in ST, AI. destruct TP as [[EL ES] TP].
    destruct o as [| |bs].
    - destruct TP as [D1 M1].
      destruct (IH flush s1 HF D1 ltac:(unfold lz_strat in *; rewrite ES; exact NLZ) ltac:(rewrite Nat2Z.inj_succ in HM; lia)) as [ST1 AI1].
      split; [exact (mu_step_trans _ _ _ ST ST1) | exact AI1].
    - cbn [fst snd]. split; [exact ST | intros _; exact (AI eq_refl)].
    - cbn [fst snd]. split; [exact ST | discriminate].
  Qed.

   
  Lemma mu_tail : forall flush s v, flush <> Z_NO_FLUSH -> drunR 3 0 true ws hs PBL ILEN OCAP tot0 s ->
    ds_lookahead s = 0 -> cs_avail_in (ds_strm s) = 0 -> ds_match_available s = 0 -> 0 <= v <= ds_strstart s ->
    let '(s', bs) := deflate_tail (set_insert s v) flush in
    cs_avail_out (ds_strm s) - cs_avail_out (ds_strm s') + mu_run s' <= mu_run s + mu_fin bs s
    /\ (bs = block_done -> mu_beta s' = 0).
  Proof using HPBL.
    intros flush s v HNF D Hlook Hai Hma Hv. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    assert (I1 : dinvR 3 0 true (set_insert s v)) by (apply DeflInvStep.dinv_set_insert; [exact I | exact Hv]).
    assert (C1 : dcfg (set_insert s v)) by (apply DeflInvStep.dcfg_set_insert; exact C).
    assert (D1 : drunR 3 0 true ws hs PBL ILEN OCAP tot0 (set_insert s v))
      by (eapply DeflInvFast.drun_lzf; [exact D | exact I1 | exact C1 | constructor; reflexivity]).
    assert (L2 : 128 <= ds_lit_bufsize s) by lia.
    assert (BS : mu_beta s = ds_sym_next s / 3) by (unfold mu_beta; rewrite Hai, Hlook, Hma, (proj2 (Z.eqb_neq _ _) Slz); lia).
    assert (MR0 : 0 <= mu_run s).
    { unfold mu_run. assert (0 <= ds_sym_next s) by (destruct (di_syms _ _ _ _ I) as (sy & Dy & _); rewrite (sy_next _ _ Dy); lia).
      assert (0 <= mu_blocks s) by (apply mu_blocks_nonneg; [lia | rewrite BS; apply Z.div_pos; lia]).
      assert (0 <= (ds_bi_valid s + 7) / 8) by (apply Z.div_pos; [pose proof (mu_drun_bits 3 0 true s ltac:(lia) D); lia | lia]).
      pose proof (Z.mul_nonneg_nonneg (ds_lit_bufsize s * 4) (mu_blocks s) ltac:(lia) ltac:(lia)). lia. }
     
    assert (AFTER : forall last, (last = 0 \/ last = 1) ->
              let s2 := flush_block_only (set_insert s v) last in
              mu_beta s2 = 0 /\ mu_blocks s2 = 0 /\ ds_lit_bufsize s2 = ds_lit_bufsize s
              /\ cs_avail_out (ds_strm s) - cs_avail_out (ds_strm s2) + mu_run s2 <= ds_lit_bufsize s * 4).
    { intros last HL. cbv zeta.
      pose proof (mu_fbo_cost 3 0 true (set_insert s v) last ltac:(lia) D1 HL) as COST. cbv zeta in COST.
      destruct (DeflInvFbo.fbo_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL 3 0 true
                  (set_insert s v) last ltac:(lia) D1 HL) as (_ & _ & SN & _ & FR). cbv zeta in SN, FR.
      set (s2 := flush_block_only (set_insert s v) last) in *.
      assert (B2 : mu_beta s2 = 0).
      { unfold mu_beta. rewrite (DeflInvFbo.ff_avail_in _ _ FR), (DeflInvFbo.ff_lookahead _ _ FR), (DeflInvFbo.ff_match_available _ _ FR),
          (DeflInvFbo.ff_level _ _ FR), SN. cbn [ds_strm ds_lookahead ds_match_available ds_level set_insert].
        rewrite Hai, Hlook, Hma, (proj2 (Z.eqb_neq _ _) Slz). reflexivity. }
      assert (LB2 : ds_lit_bufsize s2 = ds_lit_bufsize s) by (rewrite (DeflInvFbo.ff_lit_bufsize _ _ FR); reflexivity).
      assert (K2 : mu_blocks s2 = 0) by (unfold mu_blocks; rewrite B2, LB2; apply Z.div_small; lia).
      split; [exact B2|]. split; [exact K2|]. split; [exact LB2|].
      unfold mu_run. rewrite K2. cbn [ds_strm ds_lit_bufsize set_insert] in COST. lia. }
    unfold deflate_tail, flush_block. cbv zeta.
    destruct (Z.eqb_spec flush Z_FINISH) as [HFi|HFi].
    -  
      destruct (AFTER 1 ltac:(right; reflexivity)) as (_ & _ & _ & A1). cbv zeta in A1.
      destruct (cs_avail_out (ds_strm (flush_block_only (set_insert s v) 1)) =? 0); cbn [negb Z.eqb];
        [destruct (negb (ds_pending (flush_block_only (set_insert s v) 1) =? 0) || negb (ds_wrap (flush_block_only (set_insert s v) 1) =? 0)) |];
        (split; [unfold mu_fin; lia | discriminate]).
    - destruct (Z.eqb_spec (ds_sym_next (set_insert s v)) 0) as [Z0|Z0]; cbn [negb].
      +  
        split; [unfold mu_run, mu_blocks, mu_beta, mu_fin; cbn [ds_strm ds_pending ds_bi_valid ds_lit_bufsize ds_lookahead ds_match_available ds_sym_next ds_level ds_strstart ds_block_start set_insert]; lia|].
        intros _. unfold mu_beta. cbn [ds_strm ds_lookahead ds_match_available ds_sym_next ds_level set_insert] in *.
        rewrite Hai, Hlook, Hma, Z0, (proj2 (Z.eqb_neq _ _) Slz). reflexivity.
      +  
        cbn [ds_sym_next set_insert] in Z0.
        destruct (AFTER 0 ltac:(left; reflexivity)) as (B2 & _ & _ & A0). cbv zeta in A0.
        assert (K1 : 1 <= mu_blocks s).
        { destruct (di_syms _ _ _ _ I) as (sy & Dy & _). pose proof (sy_next _ _ Dy) as Y.
          destruct sy as [|x sy]; [cbn in Y; lia|]. cbn [length] in Y.
          unfold mu_blocks. rewrite BS. apply Z.div_le_lower_bound; [lia|]. rewrite Y. rewrite Nat2Z.inj_succ.
          replace (3 * Z.succ (Z.of_nat (length sy))) with (Z.of_nat (length sy) * 3 + 3) by lia.
          rewrite Z.div_add_l by lia. change (3 / 3) with 1. lia. }
        assert (MR1 : ds_lit_bufsize s * 4 <= mu_run s).
        { unfold mu_run. pose proof (Z.mul_le_mono_nonneg_l 1 (mu_blocks s) (ds_lit_bufsize s * 4) ltac:(lia) K1).
          assert (0 <= (ds_bi_valid s + 7) / 8) by (apply Z.div_pos; [pose proof (mu_drun_bits 3 0 true s ltac:(lia) D); lia | lia]). lia. }
        destruct (cs_avail_out (ds_strm (flush_block_only (set_insert s v) 0)) =? 0); cbn [negb Z.eqb];
          (split; [unfold mu_fin; lia | intros _; exact B2]).
  Qed.

  Lemma mu_huff_all : forall flush s, 0 <= flush <= 5 -> drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> ds_strategy s = Z_HUFFMAN_ONLY ->
    let '(s', bs) := deflate_huff s flush in
    cs_avail_out (ds_strm s) - cs_avail_out (ds_strm s') + mu_run s' <= mu_run s + mu_fin bs s /\ (bs = block_done -> mu_beta s' = 0).
  Proof using HPBL.
    intros flush s HF D Hsg. unfold deflate_huff.
    assert (NLZ : ~ lz_strat s) by (unfold lz_strat; rewrite Hsg; intros [A _]; exact (A eq_refl)).
    pose proof D as [[C I CL _ _ Epbl _ _ _ _] _ _].
    assert (HM : DeflInvFast.lzm s < Z.of_nat (lz_fuel s)).
    { unfold lz_fuel, DeflInvFast.lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL). rewrite Z2Nat.id by lia. lia. }
    destruct (mu_huff_loop (lz_fuel s) flush s HF D NLZ HM) as [ST AI].
    pose proof (DeflInvHuff.hloop_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL flush) as HLR.
    try specialize (HLR HF).
    destruct (HLR (lz_fuel s) s D NLZ HM) as [_ LP]. clear HLR.
    destruct (deflate_huff_loop (lz_fuel s) s flush) as [s1 r]. cbn [fst snd] in ST, AI. destruct LP as (EL & ES & LP).
    destruct r as [bs|].
    - destruct LP as (-> & _ & _). cbn [mu_fin]. split; [unfold mu_step in ST; lia | discriminate].
    - destruct LP as (D1 & L1 & NF).
      pose proof D1 as [[C1 I1 _ _ _ Epbl1 _ _ _ _] _ _].
      assert (MA : ds_match_available s1 = 0).
      { destruct (Z.eq_dec (ds_match_available s1) 0) as [E|E]; [exact E|]. exfalso.
        destruct (di_maslow _ _ _ _ I1 E) as [_ LZ1]. unfold lz_strat in *. rewrite ES in LZ1. exact (NLZ LZ1). }
      pose proof (di_str _ _ _ _ I1) as STR.
      pose proof (mu_tail flush s1 0 NF D1 L1 (AI eq_refl) MA ltac:(lia)) as T. cbv zeta.
      destruct (deflate_tail (set_insert s1 0) flush) as [s2 bs]. destruct T as [T1 T2].
      assert (LBE : mu_fin bs s1 = mu_fin bs s) by (unfold mu_fin; destruct bs; lia).
      split; [unfold mu_step in ST; lia | exact T2].
  Qed.

  Theorem huff_mu : forall flush s, 0 <= flush <= 5 -> drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> ds_strategy s = Z_HUFFMAN_ONLY ->
    ds_lit_bufsize s <= ds_w_size s -> run_mu_ok deflate_huff s flush.
  Proof using HPBL.
    intros flush s HF D Hsg _. pose proof (mu_huff_all flush s HF D Hsg) as X. unfold run_mu_ok.
    destruct (deflate_huff s flush) as [s' bs]. exact (proj1 X).
  Qed.

  Theorem huff_done : forall flush s, 0 <= flush <= 5 -> drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> ds_strategy s = Z_HUFFMAN_ONLY ->
    ds_lit_bufsize s <= ds_w_size s -> snd (deflate_huff s flush) = block_done -> mu_beta (fst (deflate_huff s flush)) = 0.
  Proof using HPBL.
    intros flush s HF D Hsg _. pose proof (mu_huff_all flush s HF D Hsg) as X.
    destruct (deflate_huff s flush) as [s' bs]. exact (proj2 X).
  Qed.

   
  Lemma mu_td_fields : forall x d l, let x' := fst (tr_tally_dist x d l) in
    ds_strm x' = ds_strm x /\ ds_pending x' = ds_pending x /\ ds_bi_valid x' = ds_bi_valid x /\ ds_lit_bufsize x' = ds_lit_bufsize x
    /\ ds_match_available x' = ds_match_available x /\ ds_level x' = ds_level x /\ ds_sym_next x' = ds_sym_next x + 3
    /\ ds_sym_end x' = ds_sym_end x /\ snd (tr_tally_dist x d l) = (ds_sym_next x' =? ds_sym_end x').
  Proof using HPBL. intros x d l. cbv zeta. unfold tr_tally_dist. cbv zeta. cbn. repeat split; try reflexivity. lia. Qed.

  Lemma mu_rtally : forall s2, drunR 3 0 true ws hs PBL ILEN OCAP tot0 s2 -> MIN_MATCH <= ds_match_length s2 ->
    ds_match_length s2 <= ds_lookahead s2 -> ~ lz_strat s2 ->
    drunR (if snd (rtally_core s2) then 0 else 3) 0 true ws hs PBL ILEN OCAP tot0 (rtally_out s2).
  Proof using HPBL.
    intros s2 D Hml Hmll NLZ. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    pose proof (dcfg_sizes s2 C) as (Sw & Sh & Sl & Shl).
    pose proof (di_str _ _ _ _ I) as Istr. pose proof (di_sl _ _ _ _ I) as Isl. pose proof (di_ml _ _ _ _ I) as Iml. pose proof (di_ma _ _ _ _ I) as Ima.
    pose proof (dc_ai _ _ _ _ CL) as AI0.
    assert (KML : MIN_LOOKAHEAD = 262) by reflexivity. assert (KMM : MIN_MATCH = 3) by reflexivity. assert (KXM : MAX_MATCH = 258) by reflexivity.
    unfold rtally_out, rtally_core.
    pose proof (dinv_tally_dist 0 true s2 C I Slz P0 Sst 1 (ds_match_length s2 - MIN_MATCH) ltac:(lia) ltac:(lia)) as TD.
    pose proof (dcfg_tally_dist s2 1 (ds_match_length s2 - MIN_MATCH) C) as C3.
    destruct (tr_tally_dist s2 1 (ds_match_length s2 - MIN_MATCH)) as [s3 bflush]. cbn [fst snd] in *.
    destruct TD as (I3 & (syms & D0 & D3) & Hb & P1 & P2 & P3 & K3).
    pose proof (kp_sn_fields _ _ _ K3) as SF. destruct SF.
    pose proof (di_syms _ _ _ _ I) as (sy0 & Dy0 & COV0). rewrite (dsyms_unique _ _ _ Dy0 D0) in COV0. specialize (COV0 Slz).
    assert (ZC : zcovS (syms ++ [(1, ds_match_length s2 - MIN_MATCH)]) = zcovS syms + ds_match_length s2) by (rewrite zcovS_app1; cbn [Z.eqb]; lia).
    assert (Hrm : 0 <= (if bflush then 0 else 3)) by (destruct bflush; lia).
    assert (I6 : dinvR (if bflush then 0 else 3) 0 true
                   (set_match_length (set_strstart (set_lookahead s3 (ds_lookahead s2 - ds_match_length s2)) (ds_strstart s2 + ds_match_length s2)) 0)).
    { apply (dinv_set_match_length _ 0 true true); dsr; [| lia | intros _ _ B; exfalso; exact (NLZ ltac:(unfold lz_strat; rewrite <- sn_strategy; exact B)) | intros _ _ B; exfalso; exact (NLZ ltac:(unfold lz_strat; rewrite <- sn_strategy; exact B)) | intros _ B; exfalso; exact (NLZ ltac:(unfold lz_strat; rewrite <- sn_strategy; exact B))].
      apply (dinv_set_strstart _ 0 true 0); dsr; rewrite ?sn_strstart, ?sn_w_size, ?sn_block_start, ?sn_match_available, ?sn_level, ?sn_strategy; try lia.
      - apply dinv_set_lookahead; [exact I3 | lia | rewrite sn_strstart, sn_w_size; lia | rewrite sn_level; intros _ _ B; exfalso; exact (NLZ ltac:(unfold lz_strat; rewrite <- sn_strategy; exact B)) | rewrite sn_wrap; intros W; exfalso; lia | rewrite sn_level; intros L0; exfalso; exact (Slz L0) | rewrite sn_lookahead; lia].
      - intros _. eexists. split; [eapply dsyms_keep; [exact D3 | dsr; reflexivity ..]|]. rewrite ZC. lia.
      - intros _ _ B. exfalso. exact (NLZ ltac:(unfold lz_strat; rewrite <- sn_strategy; exact B)). }
    assert (C6 : dcfg (set_match_length (set_strstart (set_lookahead s3 (ds_lookahead s2 - ds_match_length s2)) (ds_strstart s2 + ds_match_length s2)) 0)).
    { apply dcfg_set_match_length, dcfg_set_strstart, dcfg_set_lookahead. exact C3. }
    eapply drun_relift; [exact D | exact I6 | exact C6 | dsr; assumption ..].
  Qed.

   
  Lemma mu_lit_step : forall s2, drunR 3 0 true ws hs PBL ILEN OCAP tot0 s2 -> 1 <= ds_lookahead s2 -> ~ lz_strat s2 ->
    mu_step s2 (fst (after_tally (fst (lit_core s2)) (snd (lit_core s2))))
    /\ snd (after_tally (fst (lit_core s2)) (snd (lit_core s2))) <> LBreak.
  Proof using HPBL.
    intros s D Hlook NLZ. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    destruct (DeflInvFast.lit_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL 0 true
                s ltac:(lia) D Hlook ltac:(intros B; exfalso; exact (NLZ B))) as [_ LP].
    pose proof (mu_lit_sym s) as SY.
    destruct (lit_core s) as [s1 b]. cbn [fst snd] in SY |- *.
    destruct LP as (D1 & LF & L1 & S1 & Hb).
    assert (STEP1 : mu_step s s1).
    { apply mu_step_frame; [exact (f_equal cs_avail_out (DeflInvFast.zf_strm _ _ LF)) | exact (DeflInvFast.zf_pending _ _ LF)
                           | exact (DeflInvFast.zf_bi_valid _ _ LF) | exact (DeflInvFast.zf_lbs _ _ LF) | lia |].
      unfold mu_beta. rewrite (DeflInvFast.zf_strm _ _ LF), L1, (DeflInvFast.zf_ma _ _ LF), SY, (DeflInvFast.zf_level _ _ LF).
      rewrite (proj2 (Z.eqb_neq _ _) Slz). replace (ds_sym_next s + 3) with (ds_sym_next s + 1 * 3) by lia. rewrite Z.div_add by lia. lia. }
    unfold after_tally. destruct b.
    - unfold flush_block. cbv zeta.
      assert (BL : mu_step s1 (flush_block_only s1 0)) by (apply mu_step_block; [exact D1 | apply Z.eqb_eq; symmetry; exact Hb]).
      destruct (cs_avail_out (ds_strm (flush_block_only s1 0)) =? 0); cbn [fst snd];
        (split; [exact (mu_step_trans _ _ _ STEP1 BL) | discriminate]).
    - cbn [fst snd]. split; [exact STEP1 | discriminate].
  Qed.

  Lemma mu_rtally_frame : forall s2, drunR 3 0 true ws hs PBL ILEN OCAP tot0 s2 -> MIN_MATCH <= ds_match_length s2 ->
    mu_step s2 (rtally_out s2).
  Proof using HPBL.
    intros s2 D M. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    pose proof (mu_td_fields s2 1 (ds_match_length s2 - MIN_MATCH)) as TF. cbv zeta in TF.
    unfold rtally_out, rtally_core.
    destruct (tr_tally_dist s2 1 (ds_match_length s2 - MIN_MATCH)) as [s3 b]. cbn [fst snd] in TF |- *.
    destruct TF as (Tst & Tpd & Tbv & Tlb & Tma & Tlv & Tsn & _ & _).
    apply mu_step_frame; cbn [ds_strm ds_pending ds_bi_valid ds_lit_bufsize set_match_length set_strstart set_lookahead];
      [rewrite Tst; reflexivity | exact Tpd | exact Tbv | exact Tlb | lia |].
    unfold mu_beta. cbn [ds_strm ds_lookahead ds_match_available ds_sym_next ds_level set_match_length set_strstart set_lookahead].
    rewrite Tst, Tma, Tsn, Tlv.
    rewrite (proj2 (Z.eqb_neq _ _) Slz). replace (ds_sym_next s2 + 3) with (ds_sym_next s2 + 1 * 3) by lia. rewrite Z.div_add by lia.
    unfold MIN_MATCH in M. lia.
  Qed.

  Lemma mu_rtally_step : forall s2, drunR 3 0 true ws hs PBL ILEN OCAP tot0 s2 -> MIN_MATCH <= ds_match_length s2 ->
    ds_match_length s2 <= ds_lookahead s2 -> ~ lz_strat s2 ->
    mu_step s2 (fst (after_tally (rtally_out s2) (snd (rtally_core s2)))) /\ snd (after_tally (rtally_out s2) (snd (rtally_core s2))) <> LBreak.
  Proof using HPBL.
    intros s2 D M Hmll NLZ.
    pose proof (mu_rtally s2 D M Hmll NLZ) as D6.
    pose proof (mu_rtally_frame s2 D M) as S26.
    assert (SE : snd (rtally_core s2) = true -> ds_sym_next (rtally_out s2) = ds_sym_end (rtally_out s2)).
    { pose proof (mu_td_fields s2 1 (ds_match_length s2 - MIN_MATCH)) as TF. cbv zeta in TF.
      unfold rtally_out, rtally_core.
      destruct (tr_tally_dist s2 1 (ds_match_length s2 - MIN_MATCH)) as [s3 b]. cbn [fst snd] in TF |- *.
      destruct TF as (_ & _ & _ & _ & _ & _ & _ & _ & Tfl). intros Hb. rewrite Hb in Tfl.
      cbn [ds_sym_next ds_sym_end set_match_length set_strstart set_lookahead]. apply Z.eqb_eq. exact (eq_sym Tfl). }
    unfold after_tally. destruct (snd (rtally_core s2)).
    - unfold flush_block. cbv zeta.
      assert (BL : mu_step (rtally_out s2) (flush_block_only (rtally_out s2) 0)) by (apply mu_step_block; [exact D6 | exact (SE eq_refl)]).
      destruct (cs_avail_out (ds_strm (flush_block_only (rtally_out s2) 0)) =? 0); cbn [fst snd];
        (split; [exact (mu_step_trans _ _ _ S26 BL) | discriminate]).
    - cbn [fst snd]. split; [exact S26 | discriminate].
  Qed.

  Lemma mu_rbody : forall s, drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> 1 <= ds_lookahead s -> ~ lz_strat s ->
    mu_step s (fst (rbody_spec s)) /\ snd (rbody_spec s) <> LBreak.
  Proof using HPBL.
    intros s D Hlook NLZ. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    pose proof (di_look _ _ _ _ I) as Ilook.
    destruct (rscan_shape s ltac:(lia)) as (v & E & Hv & Hvl & Hvs).
    assert (I2 : dinvR 3 0 true (set_match_length s v)).
    { apply (dinv_set_match_length 3 0 true true s v I); [exact Hv | intros _ _ B; exfalso; exact (NLZ B) | intros _ _ B; exfalso; exact (NLZ B) | intros _ B; exfalso; exact (NLZ B)]. }
    assert (C2 : dcfg (set_match_length s v)) by (apply dcfg_set_match_length; exact C).
    assert (D2 : drunR 3 0 true ws hs PBL ILEN OCAP tot0 (set_match_length s v))
      by exact (DeflInvFast.drun_lzf _ _ _ _ _ _ _ _ _ _ _ _ _ _ D I2 C2 ltac:(constructor; reflexivity)).
    unfold rbody_spec, rdispatch. rewrite E.
    assert (S02 : mu_step s (set_match_length s v)) by (apply mu_step_frame; [reflexivity .. | lia | unfold mu_beta; cbn [ds_strm ds_lookahead ds_match_available ds_sym_next ds_level ds_strstart ds_block_start set_match_length]; lia]).
    assert (NLZ2 : ~ lz_strat (set_match_length s v)) by (unfold lz_strat in *; exact NLZ).
    destruct (Z.leb_spec MIN_MATCH (ds_match_length (set_match_length s v))) as [M|M].
    - destruct (mu_rtally_step (set_match_length s v) D2 M ltac:(cbn [ds_match_length ds_lookahead set_match_length]; lia) NLZ2) as [ST NB].
      split; [exact (mu_step_trans _ _ _ S02 ST) | exact NB].
    - destruct (mu_lit_step (set_match_length s v) D2 ltac:(cbn [ds_lookahead set_match_length]; lia) NLZ2) as [ST NB].
      split; [exact (mu_step_trans _ _ _ S02 ST) | exact NB].
  Qed.

  Lemma mu_rle_body : forall flush s, drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> ~ lz_strat s ->
    mu_step s (fst (deflate_rle_body s flush))
    /\ (snd (deflate_rle_body s flush) = LBreak -> cs_avail_in (ds_strm (fst (deflate_rle_body s flush))) = 0).
  Proof using HPBL.
    intros flush s D NLZ. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    pose proof (di_look _ _ _ _ I) as LK.
    rewrite deflate_rle_body_eq.
    destruct (Z.leb_spec (ds_lookahead s) MAX_MATCH) as [Hl|Hl].
    - pose proof (DeflInvFast.drun_dwin _ _ _ _ _ _ _ _ _ D) as W.
      destruct (DeflInvFw.fw_run _ _ _ _ _ _ W ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia)) as (W1 & Z1 & L1 & CONS & EX & _).
      cbv zeta in *.
      set (s1 := fill_window s) in *.
      destruct (mu_fwzap_eq s1 s Z1) as (Eao & Epd & Ebv & Elb & Ema & Esn & Elv & Est).
      assert (FS : mu_step s s1).
      { apply mu_step_frame; [exact Eao | exact Epd | exact Ebv | exact Elb | lia |].
        unfold mu_beta. rewrite Ema, Esn, Elv, (proj2 (Z.eqb_neq _ _) Slz). lia. }
      destruct (Z.leb (ds_lookahead s1) MAX_MATCH && Z.eqb flush Z_NO_FLUSH).
      + cbn [fst snd]. split; [exact FS | discriminate].
      + destruct (Z.eqb_spec (ds_lookahead s1) 0) as [E0|E0].
        * cbn [fst snd]. split; [exact FS|]. intros _.
          destruct EX as [X|X]; [exact X | unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in X; lia].
        * pose proof (DeflInvFast.dwin_drun _ _ _ _ _ _ _ _ _ _ D W1 Z1) as D1.
          pose proof (di_look _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D1))) as LK1.
          assert (NLZ1 : ~ lz_strat s1) by (unfold lz_strat in *; rewrite Est; exact NLZ).
          destruct (mu_rbody s1 D1 ltac:(lia) NLZ1) as [ST NB].
          split; [exact (mu_step_trans _ _ _ FS ST) | intros X; exfalso; exact (NB X)].
    - destruct (mu_rbody s D ltac:(unfold MAX_MATCH in Hl; lia) NLZ) as [ST NB].
      split; [exact ST | intros X; exfalso; exact (NB X)].
  Qed.

  Lemma mu_rle_loop : forall n flush s, 0 <= flush <= 5 -> drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> ~ lz_strat s ->
    DeflInvFast.lzm s < Z.of_nat n ->
    mu_step s (fst (deflate_rle_loop n s flush))
    /\ (snd (deflate_rle_loop n s flush) = None -> cs_avail_in (ds_strm (fst (deflate_rle_loop n s flush))) = 0).
  Proof using HPBL.
    induction n as [|n IH]; intros flush s HF D NLZ HM.
    { exfalso. unfold DeflInvFast.lzm in HM. pose proof (di_look _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))).
      pose proof (dc_ai _ _ _ _ (dp_call _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))). cbn in HM. lia. }
    rewrite deflate_rle_loop_step.
    destruct (mu_rle_body flush s D NLZ) as [ST AI].
    pose proof (DeflInvRle.rtrip_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL flush) as HT.
    try specialize (HT HF).
    destruct (HT s D NLZ) as [_ TP]. clear HT.
    destruct (deflate_rle_body s flush) as [s1 o]. cbn [fst snd] in ST, AI. destruct TP as [[EL ES] TP].
    destruct o as [| |bs].
    - destruct TP as [D1 M1].
      destruct (IH flush s1 HF D1 ltac:(unfold lz_strat in *; rewrite ES; exact NLZ) ltac:(rewrite Nat2Z.inj_succ in HM; lia)) as [ST1 AI1].
      split; [exact (mu_step_trans _ _ _ ST ST1) | exact AI1].
    - cbn [fst snd]. split; [exact ST | intros _; exact (AI eq_refl)].
    - cbn [fst snd]. split; [exact ST | discriminate].
  Qed.

  Lemma mu_rle_all : forall flush s, 0 <= flush <= 5 -> drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> ds_strategy s = Z_RLE ->
    let '(s', bs) := deflate_rle s flush in
    cs_avail_out (ds_strm s) - cs_avail_out (ds_strm s') + mu_run s' <= mu_run s + mu_fin bs s /\ (bs = block_done -> mu_beta s' = 0).
  Proof using HPBL.
    intros flush s HF D Hsg. unfold deflate_rle.
    assert (NLZ : ~ lz_strat s) by (unfold lz_strat; rewrite Hsg; intros [_ A]; exact (A eq_refl)).
    pose proof D as [[C I CL _ _ Epbl _ _ _ _] _ _].
    assert (HM : DeflInvFast.lzm s < Z.of_nat (lz_fuel s)).
    { unfold lz_fuel, DeflInvFast.lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL). rewrite Z2Nat.id by lia. lia. }
    destruct (mu_rle_loop (lz_fuel s) flush s HF D NLZ HM) as [ST AI].
    pose proof (DeflInvRle.rloop_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL flush) as HLR.
    try specialize (HLR HF).
    destruct (HLR (lz_fuel s) s D NLZ HM) as [_ LP]. clear HLR.
    destruct (deflate_rle_loop (lz_fuel s) s flush) as [s1 r]. cbn [fst snd] in ST, AI. destruct LP as (EL & ES & LP).
    destruct r as [bs|].
    - destruct LP as (-> & _ & _). cbn [mu_fin]. split; [unfold mu_step in ST; lia | discriminate].
    - destruct LP as (D1 & L1 & NF).
      pose proof D1 as [[C1 I1 _ _ _ Epbl1 _ _ _ _] _ _].
      assert (MA : ds_match_available s1 = 0).
      { destruct (Z.eq_dec (ds_match_available s1) 0) as [E|E]; [exact E|]. exfalso.
        destruct (di_maslow _ _ _ _ I1 E) as [_ LZ1]. unfold lz_strat in *. rewrite ES in LZ1. exact (NLZ LZ1). }
      pose proof (di_str _ _ _ _ I1) as STR.
      pose proof (mu_tail flush s1 0 NF D1 L1 (AI eq_refl) MA ltac:(lia)) as T. cbv zeta.
      destruct (deflate_tail (set_insert s1 0) flush) as [s2 bs]. destruct T as [T1 T2].
      assert (LBE : mu_fin bs s1 = mu_fin bs s) by (unfold mu_fin; destruct bs; lia).
      split; [unfold mu_step in ST; lia | exact T2].
  Qed.

  Theorem rle_mu : forall flush s, 0 <= flush <= 5 -> drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> ds_strategy s = Z_RLE ->
    ds_lit_bufsize s <= ds_w_size s -> run_mu_ok deflate_rle s flush.
  Proof using HPBL.
    intros flush s HF D Hsg _. pose proof (mu_rle_all flush s HF D Hsg) as X. unfold run_mu_ok.
    destruct (deflate_rle s flush) as [s' bs]. exact (proj1 X).
  Qed.

  Theorem rle_done : forall flush s, 0 <= flush <= 5 -> drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> ds_strategy s = Z_RLE ->
    ds_lit_bufsize s <= ds_w_size s -> snd (deflate_rle s flush) = block_done -> mu_beta (fst (deflate_rle s flush)) = 0.
  Proof using HPBL.
    intros flush s HF D Hsg _. pose proof (mu_rle_all flush s HF D Hsg) as X.
    destruct (deflate_rle s flush) as [s' bs]. exact (proj2 X).
  Qed.

   
  #[local] Abbreviation DSR0 := (DeflInvStored.dsr0 ws hs PBL ILEN OCAP tot0).

  Lemma st_lbs : forall s, DeflInvStored.dst ws hs PBL ILEN OCAP tot0 s ->
    128 <= ds_lit_bufsize s <= 32768 /\ ds_lit_bufsize s * 4 = PBL /\ ds_pending_buf_size s = ds_lit_bufsize s * 4.
  Proof using HPBL.
    intros s T. pose proof (DeflInvStored.st_cfg _ _ _ _ _ _ _ T) as C. pose proof (DeflInvStored.st_pbl _ _ _ _ _ _ _ T) as E.
    pose proof (cf_hbits _ C) as HB. pose proof (cf_lbs _ C) as LB. pose proof (cf_pbs _ C) as PB.
    assert (U : 2 ^ (ds_hash_bits s - 1) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
    change (2 ^ 15) with 32768 in U. lia.
  Qed.

   
  Lemma st_beta : forall s, DeflInvStored.dst ws hs PBL ILEN OCAP tot0 s ->
    mu_beta s = cs_avail_in (ds_strm s) + (ds_strstart s - ds_block_start s).
  Proof using HPBL.
    intros s T. pose proof (DeflInvStored.st_inv _ _ _ _ _ _ _ T) as I. pose proof (DeflInvStored.st_lv _ _ _ _ _ _ _ T) as LV.
    assert (MA : ds_match_available s = 0).
    { destruct (Z.eq_dec (ds_match_available s) 0) as [E|E]; [exact E|]. destruct (di_maslow _ _ _ _ I E). lia. }
    unfold mu_beta. rewrite (di_look0 _ _ _ _ I LV), (di_sn0 _ _ _ _ I LV), MA, LV. cbn [Z.eqb]. change (0 / 3) with 0. lia.
  Qed.

  Lemma st_strip : forall s last, DSR0 s -> RefDeflStored2.hdrb s <= cs_avail_out (ds_strm s) -> 0 <= last <= 1 ->
    let s' := DeflInvStored.stripG s last in
    cs_avail_out (ds_strm s) - cs_avail_out (ds_strm s') + (ds_bi_valid s' + 7) / 8
      <= (ds_bi_valid s + 7) / 8 + 5 + RefDeflStored2.slen s
    /\ cs_avail_in (ds_strm s') + (ds_strstart s' - ds_block_start s')
       = cs_avail_in (ds_strm s) + (ds_strstart s - ds_block_start s) - RefDeflStored2.slen s
    /\ 0 <= RefDeflStored2.slen s <= cs_avail_in (ds_strm s) + (ds_strstart s - ds_block_start s).
  Proof using HPBL.
    intros s last D HH HL. cbv zeta.
    pose proof (DeflInvStored.sr_dst _ _ _ _ _ _ _ D) as T. pose proof (DeflInvStored.st_inv _ _ _ _ _ _ _ T) as I.
    pose proof (DeflInvStored.sr_pend _ _ _ _ _ _ _ D) as P0.
    pose proof (DeflInvStored.dsr0_wf _ _ _ _ _ _ _ D) as (WF & _ & _ & _). unfold RefDeflStored2.tripA_wf in WF.
    destruct WF as (BV0 & AOR & AIR & BSR & SSR).
    pose proof (RefDeflStored2.slen_range s ltac:(unfold RefDeflStored2.sleft; lia) ltac:(lia) HH) as (SL1 & SL2 & _).
    pose proof (RefDeflStored2.sL1_range s ltac:(unfold RefDeflStored2.sleft; lia) ltac:(lia)) as (R1 & R2 & R3).
    assert (SLB : RefDeflStored2.slen s <= RefDeflStored2.sleft s + cs_avail_in (ds_strm s)).
    { destruct (Z.ltb_spec (RefDeflStored2.sleft s + cs_avail_in (ds_strm s)) MAX_STORED) as [M|M];
        [rewrite (R2 M) in SL1 | rewrite (R3 M) in SL1]; lia. }
    unfold RefDeflStored2.sleft in SLB.
    pose proof (DeflInvStored.tsb0_facts s last (di_cty _ _ _ _ I) (di_bv _ _ _ _ I) (di_bb _ _ _ _ I) (di_pend _ _ _ _ I) HL) as T1.
    cbv zeta in T1. destruct T1 as (CT1 & E1 & BV1 & _ & PD1 & PD1').
    destruct (mu_ep_eq _ _ E1) as (Est1 & Ess1 & Ebs1 & _).
    pose proof (DeflInvStored.hdr4_facts (tr_stored_block s None 0 last) (RefDeflStored2.slen s) CT1) as T2. cbv zeta in T2.
    destruct T2 as (_ & E2 & BV2 & _ & PD2 & ST2 & _).
    destruct (mu_ep_eq _ _ E2) as (_ & Ess2 & Ebs2 & _).
    unfold DeflInvStored.stripG. cbv zeta.
    rewrite P0 in PD1, PD1'.
    assert (HP : ds_pending (tr_stored_block s None 0 last) <= RefDeflStored2.hdrb s)
      by (unfold RefDeflStored2.hdrb; change (2 ^ 3) with 8; apply Z.div_le_lower_bound; lia).
    assert (PB : ds_pending (tr_stored_block s None 0 last) <= (ds_bi_valid s + 7) / 8 + 5).
    { pose proof (Z.div_mod (ds_bi_valid s + 7) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (ds_bi_valid s + 7) 8 ltac:(lia)). lia. }
    destruct (mu_fp0 (RefDeflStored2.hdr4 (tr_stored_block s None 0 last) (RefDeflStored2.slen s))
                ltac:(rewrite BV2; exact BV1) ltac:(rewrite PD2; try change (2 ^ 32) with 4294967296; lia))
      as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    specialize (F3 ltac:(rewrite PD2, ST2, Est1; lia)).
    rewrite ST2, Est1, PD2 in F1. rewrite ST2, Est1 in F4. rewrite Ess2, Ess1 in F5. rewrite Ebs2, Ebs1 in F6.
    remember (flush_pending (RefDeflStored2.hdr4 (tr_stored_block s None 0 last) (RefDeflStored2.slen s))) as s3 eqn:E3 in *.
    destruct (Z.eqb_spec (RefDeflStored2.sleft s) 0) as [L0|L0]; cbn [negb]; unfold RefDeflStored2.sleft in L0.
    - destruct (Z.eqb_spec (RefDeflStored2.slen s) 0) as [N0|N0]; cbn [negb].
      + rewrite F2. change ((0 + 7) / 8) with 0. lia.
      + destruct (mu_rbpost s3 (RefDeflStored2.slen s) ltac:(lia)) as (G1 & G2 & G3 & G4 & G5 & _).
        rewrite G1, G2, G3, G4, G5, F2. change ((0 + 7) / 8) with 0. lia.
    - unfold RefDeflStored3.sL.
      destruct (Z.ltb_spec (RefDeflStored2.slen s) (RefDeflStored2.sleft s)) as [LT|GE]; cbv beta iota; unfold RefDeflStored2.sleft in *.
      + replace (RefDeflStored2.slen s - RefDeflStored2.slen s) with 0 by lia. cbn [Z.eqb negb].
        destruct (mu_awpost s3 (RefDeflStored2.slen s)) as (A1 & A2 & A3 & A4 & A5 & _).
        rewrite A1, A2, A3, A4, A5, F2. change ((0 + 7) / 8) with 0. lia.
      + destruct (mu_awpost s3 (ds_strstart s - ds_block_start s)) as (A1 & A2 & A3 & A4 & A5 & _).
        destruct (Z.eqb_spec (RefDeflStored2.slen s - (ds_strstart s - ds_block_start s)) 0) as [N0|N0]; cbn [negb].
        * rewrite A1, A2, A3, A4, A5, F2. change ((0 + 7) / 8) with 0. lia.
        * destruct (mu_rbpost (RefDeflStored2.awpost s3 (ds_strstart s - ds_block_start s))
                      (RefDeflStored2.slen s - (ds_strstart s - ds_block_start s)) ltac:(rewrite A2; lia)) as (G1 & G2 & G3 & G4 & G5 & _).
          rewrite G1, G2, G3, G4, G5, A1, A2, A3, A4, A5, F2. change ((0 + 7) / 8) with 0. lia.
  Qed.

  Lemma st_run : forall x, DSR0 x -> mu_run x = (ds_bi_valid x + 7) / 8 + ds_lit_bufsize x * 4 * mu_blocks x.
  Proof using HPBL. intros x Dx. unfold mu_run. rewrite (DeflInvStored.sr_pend _ _ _ _ _ _ _ Dx). lia. Qed.

  Lemma st_strip_mu : forall s last, DSR0 s -> RefDeflStored2.hdrb s <= cs_avail_out (ds_strm s) -> 0 <= last <= 1 ->
    let s' := DeflInvStored.stripG s last in
    DSR0 s' /\ ds_lit_bufsize s' = ds_lit_bufsize s
    /\ ((ds_lit_bufsize s - 1 <= RefDeflStored2.slen s \/ (RefDeflStored2.slen s = mu_beta s /\ 0 < mu_beta s)) -> mu_step s s')
    /\ (RefDeflStored2.slen s = mu_beta s -> cs_avail_out (ds_strm s) - cs_avail_out (ds_strm s') + mu_run s' <= mu_run s + 5).
  Proof using HPBL.
    intros s last D HH HL. cbv zeta.
    destruct (DeflInvStored.strip_run ws hs PBL ILEN OCAP tot0 s last D HH HL) as (_ & D' & _ & _).
    pose proof (st_strip s last D HH HL) as X. cbv zeta in X. destruct X as (X1 & X2 & X3).
    remember (DeflInvStored.stripG s last) as s' eqn:ES in *.
    pose proof (DeflInvStored.sr_dst _ _ _ _ _ _ _ D) as T. pose proof (DeflInvStored.sr_dst _ _ _ _ _ _ _ D') as T'.
    destruct (st_lbs s T) as (LB & EL & _). destruct (st_lbs s' T') as (_ & EL' & _).
    assert (ELB : ds_lit_bufsize s' = ds_lit_bufsize s) by lia.
    rewrite <- (st_beta s T) in X2, X3. rewrite <- (st_beta s' T') in X2.
    split; [exact D'|]. split; [exact ELB|]. split.
    - intros C. unfold mu_step. rewrite (st_run s D), (st_run s' D'). unfold mu_blocks. rewrite ELB, X2.
      pose proof (mu_pay (ds_lit_bufsize s) (mu_beta s) (RefDeflStored2.slen s) ltac:(lia) ltac:(lia) C) as PY.
      lia.
    - intros E. rewrite (st_run s D), (st_run s' D'). unfold mu_blocks. rewrite ELB, X2, E.
      replace (mu_beta s - mu_beta s + (ds_lit_bufsize s - 2)) with (ds_lit_bufsize s - 2) by lia.
      rewrite (Z.div_small (ds_lit_bufsize s - 2) (ds_lit_bufsize s - 1)) by lia.
      pose proof (mu_ceil (ds_lit_bufsize s) (mu_beta s) ltac:(lia) ltac:(lia)) as CE.
      assert (Q : 0 <= (mu_beta s + (ds_lit_bufsize s - 2)) / (ds_lit_bufsize s - 1)) by (apply Z.div_pos; lia).
      pose proof (Z.mul_le_mono_nonneg_r (ds_lit_bufsize s - 1) (ds_lit_bufsize s * 4) _ Q ltac:(lia)) as Q4.
      lia.
  Qed.

   
  Lemma st_loopA : forall fuel flush mb s, flush <> Z_FINISH -> ds_lit_bufsize s <= mb -> DSR0 s ->
    let '(s', last) := deflate_stored_loop fuel s flush mb in
    DSR0 s' /\ last = 0 /\ ds_lit_bufsize s' = ds_lit_bufsize s /\ cs_avail_in (ds_strm s') <= cs_avail_in (ds_strm s) /\ mu_step s s'.
  Proof using HPBL.
    induction fuel as [|f IH]; intros flush mb s HF MB D.
    { cbn [deflate_stored_loop]. split; [exact D|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia | apply mu_step_refl]. }
    pose proof (DeflInvStored.dsr0_wf _ _ _ _ _ _ _ D) as (WF & BS & SS & _). unfold RefDeflStored2.tripA_wf in WF.
    rewrite (RefDeflStored3.loopA_model flush mb f s HF BS SS).
    destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (RefDeflStored2.hdrb s)) as [H1|H1].
    { split; [exact D|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia | apply mu_step_refl]. }
    destruct (RefDeflStored2.sbrk flush mb s) eqn:BR.
    { split; [exact D|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia | apply mu_step_refl]. }
    rewrite DeflInvStored.tripA_eqG.
    pose proof (st_strip_mu s 0 D H1 ltac:(lia)) as X. cbv zeta in X. destruct X as (D1 & LB1 & M1 & _).
    pose proof (DeflInvStored.strip_run ws hs PBL ILEN OCAP tot0 s 0 D H1 ltac:(lia)) as (_ & _ & _ & AI1).
    assert (C : ds_lit_bufsize s - 1 <= RefDeflStored2.slen s \/ (RefDeflStored2.slen s = mu_beta s /\ 0 < mu_beta s)).
    { unfold RefDeflStored2.sbrk in BR. destruct (Z.ltb_spec (RefDeflStored2.slen s) mb) as [LT|GE]; [| left; lia].
      right. try rewrite (proj2 (Z.ltb_lt _ _) LT) in BR. cbn [andb] in BR.
      apply Bool.orb_false_iff in BR as [BR BR3]. apply Bool.negb_false_iff in BR3.
      apply Bool.orb_false_iff in BR as [BR1 _].
      apply RefDeflStored2.sall_spec in BR3. unfold RefDeflStored2.sleft in BR3.
      rewrite (st_beta s (DeflInvStored.sr_dst _ _ _ _ _ _ _ D)).
      destruct (Z.eqb_spec (RefDeflStored2.slen s) 0) as [Z0|Z0]; [| lia].
      exfalso. apply Bool.andb_false_iff in BR1 as [B|B].
      - try rewrite (proj2 (Z.eqb_eq _ _) Z0) in B. discriminate B.
      - rewrite (proj2 (Z.eqb_neq flush Z_FINISH) HF) in B. cbn in B. discriminate B. }
    specialize (M1 C).
    pose proof (IH flush mb (DeflInvStored.stripG s 0) HF ltac:(rewrite LB1; exact MB) D1) as R.
    destruct (deflate_stored_loop f (DeflInvStored.stripG s 0) flush mb) as [s' last].
    destruct R as (D' & L' & LB' & AI' & M').
    split; [exact D'|]. split; [exact L'|]. split; [congruence|]. split; [lia | exact (mu_step_trans _ _ _ M1 M')].
  Qed.

   
  Lemma st_loopB : forall fuel mb s, ds_lit_bufsize s <= mb -> DSR0 s ->
    let '(s', last) := deflate_stored_loop fuel s Z_FINISH mb in
    DSR0 s' /\ (last = 0 \/ last = 1) /\ ds_lit_bufsize s' = ds_lit_bufsize s /\ cs_avail_in (ds_strm s') <= cs_avail_in (ds_strm s)
    /\ cs_avail_out (ds_strm s) - cs_avail_out (ds_strm s') + mu_run s' <= mu_run s + (if last =? 0 then 0 else ds_lit_bufsize s * 4).
  Proof using HPBL.
    induction fuel as [|f IH]; intros mb s MB D.
    { cbn [deflate_stored_loop Z.eqb]. split; [exact D|]. split; [left; reflexivity|]. split; [reflexivity|]. split; lia. }
    pose proof (DeflInvStored.dsr0_wf _ _ _ _ _ _ _ D) as (WF & BS & SS & _). unfold RefDeflStored2.tripA_wf in WF.
    pose proof (st_lbs s (DeflInvStored.sr_dst _ _ _ _ _ _ _ D)) as (LB & _).
    rewrite (RefDeflStored5.loopB_model mb f s BS SS).
    destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (RefDeflStored2.hdrb s)) as [H1|H1].
    { cbn [Z.eqb]. split; [exact D|]. split; [left; reflexivity|]. split; [reflexivity|]. split; lia. }
    destruct (RefDeflStored4.sbrkB mb s) eqn:BR.
    { cbn [Z.eqb]. split; [exact D|]. split; [left; reflexivity|]. split; [reflexivity|]. split; lia. }
    rewrite DeflInvStored.tripB_eqG.
    destruct (RefDeflStored2.sall s) eqn:SA.
    - assert (SLs : RefDeflStored4.slast s = 1) by (unfold RefDeflStored4.slast; rewrite SA; reflexivity).
      rewrite SLs. cbn [Z.eqb].
      pose proof (st_strip_mu s 1 D H1 ltac:(lia)) as X. cbv zeta in X. destruct X as (D1 & LB1 & _ & M5).
      pose proof (DeflInvStored.strip_run ws hs PBL ILEN OCAP tot0 s 1 D H1 ltac:(lia)) as (_ & _ & _ & AI1).
      apply RefDeflStored2.sall_spec in SA. unfold RefDeflStored2.sleft in SA.
      specialize (M5 ltac:(rewrite (st_beta s (DeflInvStored.sr_dst _ _ _ _ _ _ _ D)); lia)).
      split; [exact D1|]. split; [right; reflexivity|]. split; [exact LB1|]. split; [exact AI1|]. lia.
    - assert (SLs : RefDeflStored4.slast s = 0) by (unfold RefDeflStored4.slast; rewrite SA; reflexivity).
      rewrite SLs. cbn [Z.eqb].
      unfold RefDeflStored4.sbrkB in BR. rewrite SA in BR. cbn [negb] in BR. rewrite Bool.andb_true_r in BR. apply Z.ltb_ge in BR.
      pose proof (st_strip_mu s 0 D H1 ltac:(lia)) as X. cbv zeta in X. destruct X as (D1 & LB1 & M1 & _).
      pose proof (DeflInvStored.strip_run ws hs PBL ILEN OCAP tot0 s 0 D H1 ltac:(lia)) as (_ & _ & _ & AI1).
      assert (C : ds_lit_bufsize s - 1 <= RefDeflStored2.slen s \/ (RefDeflStored2.slen s = mu_beta s /\ 0 < mu_beta s))
        by (left; lia).
      specialize (M1 C).
      pose proof (IH mb (DeflInvStored.stripG s 0) ltac:(rewrite LB1; exact MB) D1) as R.
      destruct (deflate_stored_loop f (DeflInvStored.stripG s 0) Z_FINISH mb) as [s' last].
      destruct R as (D' & L' & LB' & AI' & M').
      split; [exact D'|]. split; [exact L'|]. split; [congruence|]. split; [lia|].
      unfold mu_step in M1. rewrite LB1 in M'. lia.
  Qed.

   
  Lemma st_fin : forall flush t, DSR0 t -> ds_lit_bufsize t <= ds_w_size t ->
    let '(t', bs) := deflate_stored_fin t flush in
    cs_avail_out (ds_strm t) - cs_avail_out (ds_strm t') + mu_run t' <= mu_run t + mu_fin bs t /\ bs <> block_done.
  Proof using HPBL.
    intros flush t D LW.
    pose proof (DeflInvStored.sr_dst _ _ _ _ _ _ _ D) as T. pose proof (DeflInvStored.st_inv _ _ _ _ _ _ _ T) as I.
    pose proof (DeflInvStored.sr_pend _ _ _ _ _ _ _ D) as P0.
    pose proof (DeflInvStored.dsr0_wf _ _ _ _ _ _ _ D) as (WF & BS & SS & AO0). unfold RefDeflStored2.tripA_wf in WF.
    destruct WF as (BV0 & AOR & AIR & _ & SSR).
    destruct (st_lbs t T) as (LB & _ & PBS).
    pose proof (st_beta t T) as BT.
    pose proof (DeflInvStored.st_lv _ _ _ _ _ _ _ T) as LV.
    pose proof (di_look0 _ _ _ _ I LV) as LK0. pose proof (di_sn0 _ _ _ _ I LV) as SN0.
    assert (MA0 : ds_match_available t = 0).
    { destruct (Z.eq_dec (ds_match_available t) 0) as [E|E]; [exact E|]. destruct (di_maslow _ _ _ _ I E). lia. }
    assert (RUN : mu_run t = (ds_bi_valid t + 7) / 8 + ds_lit_bufsize t * 4
                    * ((cs_avail_in (ds_strm t) + (ds_strstart t - ds_block_start t) + (ds_lit_bufsize t - 2)) / (ds_lit_bufsize t - 1)))
      by (unfold mu_run, mu_blocks; rewrite P0, BT; lia).
    destruct (mu_hwpost t) as (Hst & Hpd & Hbv & Hbb & Hss & Hbs & Hlv & Hlb & Hlk & Hsn & Hma & Hws & Hpbs).
    rewrite (RefDeflStored9.ds_fin_eq flush t ltac:(rewrite Hbs, Hss; lia) ltac:(rewrite Hss; try change (2 ^ 32) with 4294967296; lia)).
    remember (RefDeflStored6.hwpost t) as h eqn:EH in *.
    destruct (RefDeflStored8.tcond1 h || RefDeflStored8.tcond2 flush h) eqn:TC; cbv beta iota.
    2: { split; [| discriminate]. cbn [mu_fin].
         assert (MH : mu_run h = mu_run t)
           by (unfold mu_run, mu_blocks, mu_beta; rewrite Hst, Hpd, Hbv, Hss, Hbs, Hlv, Hlb, Hlk, Hsn, Hma; reflexivity).
         rewrite MH, Hst. lia. }
    apply Bool.orb_true_iff in TC.
    assert (TL : RefDeflStored8.tleft h = ds_strstart t - ds_block_start t) by (unfold RefDeflStored8.tleft; rewrite Hss, Hbs; reflexivity).
    assert (HD : 5 <= RefDeflStored2.hdrb h <= 7) by (apply RefDeflStored2.hdrb_range; rewrite Hbv; lia).
    assert (THV : ds_lit_bufsize t <= RefDeflStored8.thave h <= 65535).
    { unfold RefDeflStored8.thave, MIN, MAX_STORED. rewrite Hpbs, PBS.
      destruct (Z.ltb_spec 65535 (ds_lit_bufsize t * 4 - RefDeflStored2.hdrb h)); lia. }
    assert (LEN : RefDeflStored8.tlen h = Z.min (ds_strstart t - ds_block_start t) (RefDeflStored8.thave h)).
    { unfold RefDeflStored8.tlen, MIN. rewrite TL.
      destruct (Z.ltb_spec (RefDeflStored8.thave h) (ds_strstart t - ds_block_start t)); lia. }
    assert (LST : 0 <= RefDeflStored8.tlast flush h <= 1) by (unfold RefDeflStored8.tlast; destruct (_ && _ && _); lia).
    assert (BOK : DeflInvBits.bits_ok h).
    { constructor; rewrite ?Hbv, ?Hbb, ?Hpd; [exact (di_bv _ _ _ _ I) | exact (di_bb _ _ _ _ I) | exact (di_pend _ _ _ _ I)]. }
    pose proof (mu_emit_fields flush h BOK LST ltac:(lia) ltac:(rewrite Hpd; exact P0)) as EM. cbv zeta in EM.
    remember (RefDeflStored9.fin_emit flush h) as s4 eqn:E4 in *.
    destruct EM as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10).
    rewrite Hst, Hbv in M1. rewrite Hst in M3. rewrite Hss in M4. rewrite Hbs in M5. rewrite Hlv, LV in M6. rewrite Hlb in M7.
    rewrite Hlk, LK0 in M8. rewrite Hsn, SN0 in M9. rewrite Hma, MA0 in M10.
    assert (R4 : mu_run s4 = ds_pending s4 + ds_lit_bufsize t * 4
                   * ((cs_avail_in (ds_strm t) + (ds_strstart t - ds_block_start t) - RefDeflStored8.tlen h + (ds_lit_bufsize t - 2))
                      / (ds_lit_bufsize t - 1))).
    { assert (EB : mu_beta s4 = cs_avail_in (ds_strm t) + (ds_strstart t - ds_block_start t) - RefDeflStored8.tlen h).
      { unfold mu_beta. rewrite M3, M4, M5, M6, M8, M9, M10. cbn [Z.eqb]. change (0 / 3) with 0. lia. }
      unfold mu_run, mu_blocks. rewrite M2, M7, EB. change ((0 + 7) / 8) with 0. lia. }
    assert (PB : (ds_bi_valid t + 42) / 8 <= (ds_bi_valid t + 7) / 8 + 5).
    { pose proof (Z.div_mod (ds_bi_valid t + 7) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (ds_bi_valid t + 7) 8 ltac:(lia)).
      pose proof (Z.mul_div_le (ds_bi_valid t + 42) 8 ltac:(lia)). lia. }
    pose proof (mu_fin_nonneg (if negb (RefDeflStored8.tlast flush h =? 0) then finish_started else need_more) t LB) as F0.
    assert (TLR : 0 <= RefDeflStored8.tlen h <= cs_avail_in (ds_strm t) + (ds_strstart t - ds_block_start t))
      by (rewrite LEN; clear - THV BS AIR LB; lia).
    destruct TC as [T1 | T2].
    -  
      unfold RefDeflStored8.tcond1 in T1. apply Z.leb_le in T1. rewrite TL in T1.
      assert (TMB : ds_lit_bufsize t <= RefDeflStored8.tmb h).
      { unfold RefDeflStored8.tmb, MIN. rewrite Hws. clear - THV LW.
        destruct (Z.ltb_spec (ds_w_size t) (RefDeflStored8.thave h)); lia. }
      split; [| destruct (negb (RefDeflStored8.tlast flush h =? 0)); discriminate].
      rewrite R4, RUN.
      assert (C : ds_lit_bufsize t - 1 <= RefDeflStored8.tlen h \/ (RefDeflStored8.tlen h = cs_avail_in (ds_strm t)
                    + (ds_strstart t - ds_block_start t) /\ 0 < cs_avail_in (ds_strm t) + (ds_strstart t - ds_block_start t)))
        by (left; rewrite LEN; clear - TMB T1 THV; lia).
      pose proof (mu_pay (ds_lit_bufsize t) (cs_avail_in (ds_strm t) + (ds_strstart t - ds_block_start t)) (RefDeflStored8.tlen h)
                    (proj1 LB) TLR C) as PY.
      exact (mu_fin_close _ _ _ _ _ _ _ _ _ M1 PB PY F0).
    -  
      unfold RefDeflStored8.tcond2 in T2. repeat rewrite Bool.andb_true_iff in T2. destruct T2 as (((TA & _) & TC2) & TD).
      assert (AIh : cs_avail_in (ds_strm h) = 0) by (apply Z.eqb_eq; exact TC2).
      apply Z.leb_le in TD. rewrite TL in TD, TA.
      assert (LEQ : RefDeflStored8.tlen h = ds_strstart t - ds_block_start t) by (rewrite LEN; apply Z.min_l; exact TD).
      rewrite Hst in AIh.
      destruct (Z.eqb_spec (ds_strstart t - ds_block_start t) 0) as [Z0|Z0].
      +  
        try rewrite (proj2 (Z.eqb_eq _ _) Z0) in TA. cbn [negb orb] in TA. apply Z.eqb_eq in TA.
        assert (LS : RefDeflStored8.tlast flush h = 1).
        { unfold RefDeflStored8.tlast. rewrite (proj2 (Z.eqb_eq _ _) TA), TC2.
          rewrite (proj2 (Z.eqb_eq (RefDeflStored8.tlen h) (RefDeflStored8.tleft h)) ltac:(rewrite TL; exact LEQ)). reflexivity. }
        rewrite LS. cbn [Z.eqb negb]. split; [| discriminate].
        rewrite R4, RUN. cbn [mu_fin]. rewrite LEQ, AIh, Z0.
        rewrite (Z.div_small (0 + 0 - 0 + (ds_lit_bufsize t - 2)) (ds_lit_bufsize t - 1)) by (clear - LB; lia).
        rewrite (Z.div_small (0 + 0 + (ds_lit_bufsize t - 2)) (ds_lit_bufsize t - 1)) by (clear - LB; lia).
        rewrite LEQ, Z0 in M1. clear - M1 PB LB. lia.
      + split; [| destruct (negb (RefDeflStored8.tlast flush h =? 0)); discriminate].
        rewrite R4, RUN.
        assert (C : ds_lit_bufsize t - 1 <= RefDeflStored8.tlen h \/ (RefDeflStored8.tlen h = cs_avail_in (ds_strm t)
                      + (ds_strstart t - ds_block_start t) /\ 0 < cs_avail_in (ds_strm t) + (ds_strstart t - ds_block_start t)))
          by (right; rewrite LEQ, AIh; clear - Z0 BS; lia).
        pose proof (mu_pay (ds_lit_bufsize t) (cs_avail_in (ds_strm t) + (ds_strstart t - ds_block_start t)) (RefDeflStored8.tlen h)
                      (proj1 LB) TLR C) as PY.
        exact (mu_fin_close _ _ _ _ _ _ _ _ _ M1 PB PY F0).
  Qed.

  Lemma mu_stored_all : forall flush s, 0 <= flush <= 5 -> DSR0 s -> ds_lit_bufsize s <= ds_w_size s ->
    let '(s', bs) := deflate_stored s flush in
    cs_avail_out (ds_strm s) - cs_avail_out (ds_strm s') + mu_run s' <= mu_run s + mu_fin bs s
    /\ (bs = block_done -> mu_beta s' = 0 /\ cs_avail_in (ds_strm s') = 0).
  Proof using HPBL.
    intros flush s HF D LW.
    pose proof (DeflInvStored.sr_dst _ _ _ _ _ _ _ D) as T.
    pose proof (DeflInvStored.st_cfg _ _ _ _ _ _ _ T) as C.
    pose proof (DeflInvStored.dsr0_wf _ _ _ _ _ _ _ D) as (WF & BS & SS & AO0). unfold RefDeflStored2.tripA_wf in WF.
    destruct WF as (BV0 & AOR & AIR & _ & _).
    destruct (st_lbs s T) as (LB & EL & PBS).
    pose proof (DeflInvStored.st_call _ _ _ _ _ _ _ T) as CL0.
    pose proof (dc_in _ _ _ _ CL0) as IN0. pose proof (dc_ni _ _ _ _ CL0) as NI0. pose proof (dc_ai _ _ _ _ CL0) as AI0.
    pose proof (dc_ilen32 _ _ _ _ CL0) as IL0.
    pose proof (cf_wbits _ C) as WB. pose proof (cf_wsize _ C) as WS.
    assert (W15 : ds_w_size s <= 32768) by (rewrite WS; change 32768 with (2 ^ 15); apply Z.pow_le_mono_r; lia).
    unfold deflate_stored. cbv zeta.
    assert (MB : ds_lit_bufsize s <= wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))).
    { unfold MIN. rewrite PBS.
      destruct (Z.ltb_spec (ds_w_size s) (ds_lit_bufsize s * 4 - 5));
        rewrite wrap32_id by (try change (2 ^ 32) with 4294967296; lia); lia. }
    remember (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))) as mb eqn:EMB in *.
    assert (LOOP : let '(s1, last) := deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush mb in
        DSR0 s1 /\ (last = 0 \/ last = 1) /\ ds_lit_bufsize s1 = ds_lit_bufsize s /\ cs_avail_in (ds_strm s1) <= cs_avail_in (ds_strm s)
        /\ cs_avail_out (ds_strm s) - cs_avail_out (ds_strm s1) + mu_run s1 <= mu_run s + (if last =? 0 then 0 else ds_lit_bufsize s * 4)).
    { destruct (Z.eq_dec flush Z_FINISH) as [EF|NF].
      - rewrite EF. exact (st_loopB _ mb s MB D).
      - pose proof (st_loopA (Z.to_nat (cs_avail_out (ds_strm s) + 1)) flush mb s NF MB D) as X.
        destruct (deflate_stored_loop _ s flush mb) as [s1 last]. destruct X as (D1 & -> & LB1 & AI1 & M1).
        split; [exact D1|]. split; [left; reflexivity|]. split; [exact LB1|]. split; [exact AI1|].
        cbn [Z.eqb]. unfold mu_step in M1. lia. }
    destruct (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush mb) as [s1 last].
    destruct LOOP as (D1 & LL & LB1 & AI1 & M1).
    pose proof (DeflInvStored.sr_dst _ _ _ _ _ _ _ D1) as T1.
    pose proof (DeflInvStored.st_call _ _ _ _ _ _ _ T1) as CL1.
    pose proof (dc_in _ _ _ _ CL1) as IN1. pose proof (dc_ni _ _ _ _ CL1) as NI1.
    pose proof (DeflInvStored.dsr0_wf _ _ _ _ _ _ _ D1) as (_ & BS1 & SS1 & _).
    destruct (st_lbs s1 T1) as (LBs1 & EL1 & _).
    rewrite RefDeflStored9.ds_used_eq.
    destruct (DeflInvStored.sused_run ws hs PBL ILEN OCAP tot0 (cs_avail_in (ds_strm s)) s1 D1
                ltac:(try change (2 ^ 32) with 4294967296; lia) AI1 ltac:(lia)) as (_ & D2 & E2).
    destruct (mu_used_post (cs_avail_in (ds_strm s)) s1 ltac:(lia)) as (U1 & U2).
    remember (RefDeflStored9.used_post (cs_avail_in (ds_strm s)) s1) as s2 eqn:ES2 in *.
    pose proof (DeflInvStored.sr_dst _ _ _ _ _ _ _ D2) as T2.
    destruct (st_lbs s2 T2) as (_ & EL2 & _).
    assert (A21 : cs_avail_out (ds_strm s2) = cs_avail_out (ds_strm s1)) by (rewrite E2; reflexivity).
    assert (I21 : cs_avail_in (ds_strm s2) = cs_avail_in (ds_strm s1)) by (rewrite E2; reflexivity).
    assert (M2 : cs_avail_out (ds_strm s1) - cs_avail_out (ds_strm s2) + mu_run s2 <= mu_run s1).
    { assert (E21 : ds_lit_bufsize s2 = ds_lit_bufsize s1) by lia.
      assert (MBL : mu_blocks s2 <= mu_blocks s1)
        by (apply mu_blocks_mono; [exact E21 | lia | rewrite (st_beta s1 T1), (st_beta s2 T2); lia]).
      rewrite (st_run s1 D1), (st_run s2 D2), U2, E21.
      pose proof (Z.mul_le_mono_nonneg_l _ _ (ds_lit_bufsize s1 * 4) ltac:(lia) MBL). lia. }
    destruct (Z.eqb_spec last 0) as [L0|L0]; cbn [negb].
    2: { split; [| discriminate]. cbn [mu_fin]. destruct LL as [LL|LL]; [contradiction|]. subst last. cbn [Z.eqb] in M1. lia. }
    subst last. cbn [Z.eqb] in M1.
    destruct (negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH) && (cs_avail_in (ds_strm s2) =? 0)
              && (ds_strstart s2 =? ds_block_start s2)) eqn:BD; cbv beta iota.
    -  
      split; [cbn [mu_fin]; lia|]. intros _.
      apply Bool.andb_true_iff in BD as [BD BD4]. apply Bool.andb_true_iff in BD as [_ BD3].
      apply Z.eqb_eq in BD4, BD3. rewrite (st_beta s2 T2). split; lia.
    -  
      destruct (DeflInvStored.smid_run ws hs PBL ILEN OCAP tot0 s2 D2) as (_ & D3 & HV & HV2 & AIP & AO3 & AI3 & NR & _).
      rewrite (RefDeflStored9.mid_eq flush s2 HV HV2 AIP).
      destruct (mu_mid_post s2 ltac:(lia)) as (MP1 & MP2).
      pose proof (DeflInvStored.sr_dst _ _ _ _ _ _ _ D3) as T3.
      destruct (st_lbs _ T3) as (_ & EL3 & _).
      assert (LW3 : ds_lit_bufsize (RefDeflStored9.mid_post s2) <= ds_w_size (RefDeflStored9.mid_post s2)).
      { pose proof (DeflInvStored.st_ws _ _ _ _ _ _ _ T3). pose proof (DeflInvStored.st_ws _ _ _ _ _ _ _ T). lia. }
      pose proof (st_fin flush (RefDeflStored9.mid_post s2) D3 LW3) as F.
      remember (RefDeflStored9.mid_post s2) as m eqn:EM in *.
      destruct (deflate_stored_fin m flush) as [s' bs]. destruct F as (F1 & F2).
      assert (MM : mu_run m = mu_run s2).
      { rewrite (st_run m D3), (st_run s2 D2), MP2. unfold mu_blocks. rewrite (st_beta m T3), (st_beta s2 T2), AI3.
        replace (ds_lit_bufsize m) with (ds_lit_bufsize s2) by lia.
        replace (cs_avail_in (ds_strm s2) - RefDeflStored9.mid_n s2 + (ds_strstart m - ds_block_start m))
          with (cs_avail_in (ds_strm s2) + (ds_strstart s2 - ds_block_start s2)) by lia.
        reflexivity. }
      assert (FE : mu_fin bs m = mu_fin bs s) by (unfold mu_fin; destruct bs; lia).
      split; [lia | intros E; exfalso; exact (F2 E)].
  Qed.

  Theorem stored_mu : forall flush s, 0 <= flush <= 5 -> DeflInvStored.dsr0 ws hs PBL ILEN OCAP tot0 s ->
    ds_lit_bufsize s <= ds_w_size s -> run_mu_ok deflate_stored s flush.
  Proof using HPBL.
    intros flush s HF D LW. pose proof (mu_stored_all flush s HF D LW) as X. unfold run_mu_ok.
    destruct (deflate_stored s flush) as [s' bs]. exact (proj1 X).
  Qed.

  Theorem stored_done : forall flush s, 0 <= flush <= 5 -> DeflInvStored.dsr0 ws hs PBL ILEN OCAP tot0 s ->
    ds_lit_bufsize s <= ds_w_size s -> snd (deflate_stored s flush) = block_done ->
    mu_beta (fst (deflate_stored s flush)) = 0 /\ cs_avail_in (ds_strm (fst (deflate_stored s flush))) = 0.
  Proof using HPBL.
    intros flush s HF D LW. pose proof (mu_stored_all flush s HF D LW) as X.
    destruct (deflate_stored s flush) as [s' bs]. exact (proj2 X).
  Qed.
End MU.
