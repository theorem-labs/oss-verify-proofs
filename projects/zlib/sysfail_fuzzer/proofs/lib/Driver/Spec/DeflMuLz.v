(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflMuLz to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/DeflInvFast.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateInv DeflateInvKeep DeflInvTally DeflInvStep DeflInvTfb DeflInvFbo DeflInvFw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflInvFast DeflInvMain BoundArith BoundInv DeflRoom.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflFastModel FillWinModel OverlayFBS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvSlow2 DeflSlowModel DeflRleModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DeflMuDefs.
Local Open Scope Z_scope.

 

Definition Qm (s : deflate_state) : Z := Mloc s + ds_lit_bufsize s * 4 * mu_blocks s.

Lemma lzmu_blocks_mono : forall s s', ds_lit_bufsize s' = ds_lit_bufsize s -> 2 <= ds_lit_bufsize s ->
  mu_beta s' <= mu_beta s -> mu_blocks s' <= mu_blocks s.
Proof. intros s s' E L B. unfold mu_blocks. rewrite E. apply Z.div_le_mono; lia. Qed.

Lemma lzmu_blocks_drop : forall s s', ds_lit_bufsize s' = ds_lit_bufsize s -> 2 <= ds_lit_bufsize s ->
  mu_beta s = mu_beta s' + (ds_lit_bufsize s - 1) -> mu_blocks s = mu_blocks s' + 1.
Proof.
  intros s s' E L B. unfold mu_blocks. rewrite E, B.
  replace (mu_beta s' + (ds_lit_bufsize s - 1) + (ds_lit_bufsize s - 2))
    with ((mu_beta s' + (ds_lit_bufsize s - 2)) + 1 * (ds_lit_bufsize s - 1)) by ring.
  rewrite Z.div_add by lia. reflexivity.
Qed.

Lemma lzmu_Qm_le : forall s s', ds_lit_bufsize s' = ds_lit_bufsize s -> 2 <= ds_lit_bufsize s ->
  Mloc s' <= Mloc s -> mu_beta s' <= mu_beta s -> Qm s' <= Qm s.
Proof.
  intros s s' E L M B. unfold Qm. rewrite E. pose proof (lzmu_blocks_mono s s' E L B) as K.
  apply Z.add_le_mono; [exact M | apply Z.mul_le_mono_nonneg_l; lia].
Qed.

 
Lemma lzmu_Qm_block : forall s s', ds_lit_bufsize s' = ds_lit_bufsize s -> 2 <= ds_lit_bufsize s ->
  Mloc s' <= zlength (cs_out_rev (ds_strm s)) + ds_lit_bufsize s * 4 ->
  zlength (cs_out_rev (ds_strm s)) <= Mloc s ->
  mu_beta s = mu_beta s' + (ds_lit_bufsize s - 1) -> Qm s' <= Qm s.
Proof.
  intros s s' E L M M0 B. unfold Qm. rewrite E, (lzmu_blocks_drop s s' E L B), Z.mul_add_distr_l. lia.
Qed.

 
Lemma lzmu_Qm_final : forall s s', ds_lit_bufsize s' = ds_lit_bufsize s -> 2 <= ds_lit_bufsize s ->
  Mloc s' <= zlength (cs_out_rev (ds_strm s)) + ds_lit_bufsize s * 4 ->
  zlength (cs_out_rev (ds_strm s)) <= Mloc s -> mu_beta s' <= mu_beta s ->
  Qm s' <= Qm s + ds_lit_bufsize s * 4.
Proof.
  intros s s' E L M M0 B. unfold Qm. rewrite E. pose proof (lzmu_blocks_mono s s' E L B) as K.
  assert (K2 : ds_lit_bufsize s * 4 * mu_blocks s' <= ds_lit_bufsize s * 4 * mu_blocks s)
    by (apply Z.mul_le_mono_nonneg_l; lia).
  lia.
Qed.

Lemma lzmu_Mloc_ge_out : forall s, 0 <= ds_pending s -> 0 <= ds_bi_valid s -> zlength (cs_out_rev (ds_strm s)) <= Mloc s.
Proof. intros s A B. unfold Mloc. pose proof (cdiv8_le (ds_bi_valid s) B) as (C & _). lia. Qed.

 
Lemma lzmu_of_Qm : forall ILEN OCAP tot0 s s1 bs, dcall ILEN OCAP tot0 s -> dcall ILEN OCAP tot0 s1 ->
  Qm s1 <= Qm s + mu_fin bs s ->
  cs_avail_out (ds_strm s) - cs_avail_out (ds_strm s1) + mu_run s1 <= mu_run s + mu_fin bs s.
Proof.
  intros ILEN OCAP tot0 s s1 bs C0 C1 Q. pose proof (dc_out _ _ _ _ C0) as O0. pose proof (dc_out _ _ _ _ C1) as O1.
  unfold Qm, Mloc, cdiv8 in Q. unfold mu_run. lia.
Qed.

 

Lemma lzmu_fast_insert_sym : forall n s, ds_sym_next (deflate_fast_insert n s) = ds_sym_next s.
Proof.
  induction n as [|n IH]; intros s; [reflexivity|].
  rewrite deflate_fast_insert_step. cbv zeta.
  assert (E : ds_sym_next (istep s) = ds_sym_next s).
  { unfold istep. cbv zeta.
    destruct (insert_string_norm (set_strstart s (ds_strstart s + 1)) (ds_strstart s + 1)) as (h & pv & hd & E).
    rewrite E. reflexivity. }
  destruct (negb (ds_match_length (istep s) =? 0)); [rewrite IH|]; exact E.
Qed.

Lemma lzmu_fast_disp_sym : forall s, MIN_MATCH <= ds_match_length s -> ds_sym_next (fst (fast_disp s)) = ds_sym_next s + 3.
Proof.
  intros s Hm. unfold fast_disp. rewrite (proj2 (Z.leb_le _ _) Hm).
  pose proof (tally_dist_fields s (wrap32 (ds_strstart s - ds_match_start s)) (ds_match_length s - MIN_MATCH)) as TF.
  cbv zeta in TF. destruct TF as (T1 & _).
  destruct (tr_tally_dist s (wrap32 (ds_strstart s - ds_match_start s)) (ds_match_length s - MIN_MATCH)) as [s0 b].
  cbn [fst] in T1 |- *. cbv zeta. cbn [fst].
  match goal with |- context [if ?c then _ else _] => destruct c end;
    DeflateInv.dsr; [rewrite lzmu_fast_insert_sym; DeflateInv.dsr|]; lia.
Qed.

Lemma lzmu_lit_core_sym : forall s, ds_sym_next (fst (lit_core s)) = ds_sym_next s + 3.
Proof.
  intros s. unfold lit_core.
  pose proof (tally_lit_fields s (arr_get (ds_window s) (ds_strstart s))) as TF. cbv zeta in TF. destruct TF as (T1 & _).
  destruct (tr_tally_lit s (arr_get (ds_window s) (ds_strstart s))) as [s1 b]. cbn [fst] in T1 |- *. DeflateInv.dsr. lia.
Qed.

Lemma lzmu_p1_front_sym : forall s, ds_sym_next (p1_front s) = ds_sym_next s.
Proof.
  intros s. unfold p1_front.
  destruct (MIN_MATCH <=? ds_lookahead s); cbv beta iota.
  - destruct (insert_string_norm s (ds_strstart s)) as (h & pv & hd & E).
    destruct (insert_string s (ds_strstart s)) as [s2 hh]. cbn [fst] in E. subst s2. cbv beta iota.
    match goal with |- context [if ?c then _ else _] => destruct c end; [| reflexivity].
    destruct (longest_match_shape (set_head (set_prev (set_ins_h s h) pv) hd) hh) as [v Ev].
    destruct (longest_match (set_head (set_prev (set_ins_h s h) pv) hd) hh) as [s3 ml]. cbn [fst] in Ev. subst s3. reflexivity.
  - match goal with |- context [if ?c then _ else _] => destruct c end; [| reflexivity].
    destruct (longest_match_shape s NIL) as [v Ev].
    destruct (longest_match s NIL) as [s3 ml]. cbn [fst] in Ev. subst s3. reflexivity.
Qed.

 
Lemma lzmu_fw_Qm : forall s s', fwzap s' = fwzap s ->
  ds_lookahead s' + cs_avail_in (ds_strm s') = ds_lookahead s + cs_avail_in (ds_strm s) -> ds_level s <> 0 ->
  Qm s' = Qm s /\ mu_beta s' = mu_beta s.
Proof.
  intros s s' HZ CONS LZ.
  assert (G : forall (g : deflate_state -> Z), (forall x, g (fwzap x) = g x) -> g s' = g s).
  { intros g Hg. rewrite <- (Hg s'), HZ, Hg. reflexivity. }
  assert (SN : ds_sym_next s' = ds_sym_next s) by (apply G; intros x; reflexivity).
  assert (MA : ds_match_available s' = ds_match_available s) by (apply G; intros x; reflexivity).
  assert (BV : ds_bi_valid s' = ds_bi_valid s) by (apply G; intros x; reflexivity).
  assert (B : mu_beta s' = mu_beta s).
  { unfold mu_beta. rewrite SN, MA, (fw_level _ _ HZ), (proj2 (Z.eqb_neq _ _) LZ). lia. }
  assert (M : Mloc s' = Mloc s) by (unfold Mloc; rewrite (fw_cs_out_rev _ _ HZ), (fw_pending _ _ HZ), BV; reflexivity).
  split; [| exact B]. unfold Qm, mu_blocks. rewrite M, B, (fw_lit_bufsize _ _ HZ). reflexivity.
Qed.

 
Lemma lzmu_tail_cases : forall s flush,
  let '(s', bs) := deflate_tail s flush in
  (flush = Z_FINISH /\ s' = flush_block_only s 1 /\ (bs = finish_started \/ bs = finish_done))
  \/ (flush <> Z_FINISH /\ ds_sym_next s = 0 /\ s' = s /\ bs = block_done)
  \/ (flush <> Z_FINISH /\ ds_sym_next s <> 0 /\ s' = flush_block_only s 0 /\ (bs = need_more \/ bs = block_done)).
Proof.
  intros s flush. unfold deflate_tail, flush_block. cbv zeta.
  destruct (Z.eqb_spec flush Z_FINISH) as [HF|HF]; cbv beta iota.
  - destruct (cs_avail_out (ds_strm (flush_block_only s 1)) =? 0); cbv beta iota.
    + destruct (orb (negb (ds_pending (flush_block_only s 1) =? 0)) (negb (ds_wrap (flush_block_only s 1) =? 0))); cbv beta iota.
      * left. split; [exact HF|]. split; [reflexivity|]. left; reflexivity.
      * left. split; [exact HF|]. split; [reflexivity|]. right; reflexivity.
    + left. split; [exact HF|]. split; [reflexivity|]. right; reflexivity.
  - destruct (Z.eqb_spec (ds_sym_next s) 0) as [Z0|Z0]; cbv beta iota delta [negb].
    + right; left. split; [exact HF|]. split; [exact Z0|]. split; reflexivity.
    + destruct (cs_avail_out (ds_strm (flush_block_only s 0)) =? 0); cbv beta iota.
      * right; right. split; [exact HF|]. split; [exact Z0|]. split; [reflexivity|]. left; reflexivity.
      * right; right. split; [exact HF|]. split; [exact Z0|]. split; [reflexivity|]. right; reflexivity.
Qed.

 
Lemma lzmu_after_eq : forall (b : bool) s,
  (if b then match flush_block s 0 with (s7, Some bs) => (s7, LRet bs) | (s7, None) => (s7, LCont) end else (s, LCont))
  = after_tally s b.
Proof. reflexivity. Qed.

Lemma lzmu_sym3 : forall rm hb fz s, dinvR rm hb fz s -> exists k, ds_sym_next s = 3 * k /\ 0 <= k.
Proof.
  intros rm hb fz s I. destruct (di_syms _ _ _ _ I) as (syms & Dy & _). pose proof (sy_next _ _ Dy) as E.
  exists (Z.of_nat (length syms)). split; [exact E | lia].
Qed.

 
Lemma lzmu_slow_insert_keep : forall (A : Type) (g : deflate_state -> A),
  (forall x a, g (set_strstart x a) = g x) -> (forall x a, g (set_prev_length x a) = g x) ->
  (forall x h pv hd, g (set_head (set_prev (set_ins_h x h) pv) hd) = g x) ->
  forall n s mi, g (deflate_slow_insert n s mi) = g s.
Proof.
  intros A g E1 E2 E3. induction n as [|n IH]; intros s mi; [reflexivity|].
  cbn [deflate_slow_insert]. cbv zeta.
  set (S1 := set_strstart s (ds_strstart s + 1)).
  assert (G1 : g S1 = g s) by apply E1.
  assert (G2 : g (if ds_strstart S1 <=? mi then fst (insert_string S1 (ds_strstart S1)) else S1) = g s).
  { destruct (ds_strstart S1 <=? mi); [| exact G1].
    destruct (insert_string_norm S1 (ds_strstart S1)) as (h & pv & hd & E). rewrite E, E3. exact G1. }
  set (S2 := if ds_strstart S1 <=? mi then fst (insert_string S1 (ds_strstart S1)) else S1) in *.
  assert (G3 : g (set_prev_length S2 (ds_prev_length S2 - 1)) = g s) by (rewrite E2; exact G2).
  match goal with |- context [if ?c then _ else _] => destruct c end; [rewrite IH|]; exact G3.
Qed.

Ltac lzmu_keep := apply lzmu_slow_insert_keep; intros; reflexivity.

Section MU.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.

   
  Lemma lzmu_fbo_mloc : forall rm hb fz s last, 0 <= rm -> drunR rm hb fz ws hs PBL ILEN OCAP tot0 s -> (last = 0 \/ last = 1) ->
    Mloc (flush_block_only s last) + 10 <= zlength (cs_out_rev (ds_strm s)) + ds_lit_bufsize s * 4.
  Proof.
    intros rm hb fz s last Hrm D Hl.
    destruct (drun_FBS _ _ _ _ _ _ _ _ _ s last Hrm D Hl) as [syms F].
    pose proof D as [P P0 PO0]. pose proof P as [C I CL Ews Ehs Epbl Sst Swr Slz Sfl].
    pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl).
    pose proof (tfb_room_holds syms s _ _ _ F ltac:(lia)) as ROOM. cbv zeta in ROOM. destruct ROOM as (RV & RB1 & RB2 & RB3).
    unfold vsize in RV. rewrite (cf_bl _ C) in RV.
    pose proof (tfb_fields s (fbo_buf s) (fbo_len s) last) as TF0.
    remember (tr_flush_block s (fbo_buf s) (fbo_len s) last) as s1 eqn:Es1.
    destruct TF0 as (F1 & F2 & F3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F25 & _ & F27 & F28 & _).
    assert (E' : flush_block_only s last = flush_pending (set_block_start s1 (ds_strstart s1))).
    { unfold flush_block_only. fold (fbo_buf s) (fbo_len s). rewrite <- Es1. reflexivity. }
    rewrite E'.
    set (s2 := set_block_start s1 (ds_strstart s1)).
    assert (M2 : Mloc s2 = Mloc s1 /\ ds_bi_valid s2 = ds_bi_valid s1 /\ ds_pending s2 = ds_pending s1 /\ ds_strm s2 = ds_strm s1)
      by (subst s2; unfold Mloc; DeflateInv.dsr; repeat split; reflexivity).
    destruct M2 as (M2 & B2 & Pd2 & St2).
    assert (AO : 0 <= cs_avail_out (ds_strm s2)) by (rewrite St2, F27; DeflateInv.dsr; exact (dc_ao _ _ _ _ CL)).
    destruct (bi_flush_M s2 ltac:(rewrite B2; lia)) as (X & _ & Xb & Xp).
    pose proof (cdiv8_le (ds_bi_valid (bi_flush s2)) ltac:(lia)) as C1. pose proof (cdiv8_le (ds_bi_valid s1) ltac:(lia)) as C2.
    rewrite Pd2 in X, Xp. rewrite B2 in X.
    destruct (flush_pending_M s2 ltac:(rewrite B2; lia) ltac:(lia) AO) as (M3 & N3 & A3 & B3).
    rewrite M3, M2. unfold Mloc. rewrite F27. DeflateInv.dsr. lia.
  Qed.

   
  Lemma lzmu_after : forall s (b : bool), drunR (if b then 0 else 3) 0 true ws hs PBL ILEN OCAP tot0 s ->
    b = (ds_sym_next s =? ds_sym_end s) ->
    Qm (fst (after_tally s b)) <= Qm s /\ snd (after_tally s b) <> LBreak.
  Proof.
    intros s b D Hb. pose proof D as [P P0 PO0]. pose proof P as [C I CL Ews Ehs Epbl Sst Swr Slz Sfl].
    pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl).
    destruct b.
    - assert (FE : fst (after_tally s true) = flush_block_only s 0 /\ snd (after_tally s true) <> LBreak).
      { unfold after_tally, flush_block. cbv zeta.
        destruct (cs_avail_out (ds_strm (flush_block_only s 0)) =? 0); cbv beta iota delta [fst snd];
          (split; [reflexivity | discriminate]). }
      destruct FE as [FE1 FE2]. rewrite FE1. split; [| exact FE2].
      destruct (fbo_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL 0 0 true s 0 ltac:(lia) D ltac:(left; reflexivity))
        as (_ & P1 & SN & BS & FR).
      pose proof (lzmu_fbo_mloc 0 0 true s 0 ltac:(lia) D ltac:(left; reflexivity)) as ML.
      symmetry in Hb. apply Z.eqb_eq in Hb.
      apply (lzmu_Qm_block s (flush_block_only s 0)).
      + exact (ff_lit_bufsize _ _ FR).
      + lia.
      + lia.
      + apply lzmu_Mloc_ge_out; [exact (di_pend _ _ _ _ I) | exact (proj1 (di_bv _ _ _ _ I))].
      + unfold mu_beta. rewrite (ff_avail_in _ _ FR), (ff_lookahead _ _ FR), (ff_match_available _ _ FR), (ff_level _ _ FR), SN.
        rewrite Hb, (cf_symend _ C), Z.div_mul by lia. rewrite (proj2 (Z.eqb_neq _ _) Slz).
        change (0 / 3) with 0. lia.
    - unfold after_tally. cbv beta iota delta [fst snd]. split; [lia | discriminate].
  Qed.

   
  Lemma lzmu_disp : forall s, drunR 3 1 false ws hs PBL ILEN OCAP tot0 s -> 1 <= ds_lookahead s ->
    (MIN_MATCH <= ds_match_length s ->
     1 <= ds_strstart s - ds_match_start s <= ds_w_size s - MIN_LOOKAHEAD /\ ds_match_length s <= ds_lookahead s) ->
    (MIN_LOOKAHEAD <= ds_lookahead s \/ ds_strstart s + ds_lookahead s <= 2 * ds_w_size s - 2) ->
    1 <= ds_level s <= 3 -> lz_strat s ->
    Qm (fst (dispatch_spec s)) <= Qm s /\ snd (dispatch_spec s) <> LBreak.
  Proof.
    intros s D Hlook Hvalid G Hlv Hst. rewrite dispatch_spec_eq'.
    pose proof D as [P P0 PO0]. pose proof P as [C I CL Ews Ehs Epbl Sst Swr Slz Sfl].
    pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl).
    destruct (Z.leb_spec MIN_MATCH (ds_match_length s)) as [Hm|Hm].
    - destruct (Hvalid Hm) as [V1 V2].
      destruct (match_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL s D Hm V1 V2 G Hlv Hst) as [_ POST].
      pose proof (lzmu_fast_disp_sym s Hm) as FF.
      destruct (fast_disp s) as [s' b]. cbn [fst] in FF.
      destruct POST as (D' & LF & L' & S' & Hb).
      destruct (lzmu_after s' b D' Hb) as [A1 A2]. split; [| exact A2].
      enough (Qm s' <= Qm s) by lia.
      apply lzmu_Qm_le.
      + exact (zf_lbs _ _ LF).
      + lia.
      + rewrite (Mloc_frame s s' (zf_strm _ _ LF) (zf_pending _ _ LF) (zf_bi_valid _ _ LF)). lia.
      + unfold mu_beta. rewrite (zf_strm _ _ LF), (zf_ma _ _ LF), (zf_level _ _ LF), L', FF.
        rewrite (proj2 (Z.eqb_neq _ _) Slz).
        replace (ds_sym_next s + 3) with (ds_sym_next s + 1 * 3) by ring. rewrite Z.div_add by lia.
        unfold MIN_MATCH in Hm. lia.
    - destruct (lit_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL 1 false s ltac:(lia) D Hlook
                  ltac:(intros _; split; [exact Hlv | lia])) as [_ POST].
      assert (EL : fast_disp s = lit_core s).
      { unfold fast_disp, lit_core. rewrite (proj2 (Z.leb_gt _ _) Hm). cbv beta iota.
        destruct (tr_tally_lit s (arr_get (ds_window s) (ds_strstart s))) as [s1 b]. cbv zeta. DeflateInv.dsr. reflexivity. }
      rewrite EL.
      pose proof (lzmu_lit_core_sym s) as FF.
      destruct (lit_core s) as [s' b]. cbn [fst] in FF.
      destruct POST as (D' & LF & L' & S' & Hb).
      destruct (lzmu_after s' b D' Hb) as [A1 A2]. split; [| exact A2].
      enough (Qm s' <= Qm s) by lia.
      apply lzmu_Qm_le.
      + exact (zf_lbs _ _ LF).
      + lia.
      + rewrite (Mloc_frame s s' (zf_strm _ _ LF) (zf_pending _ _ LF) (zf_bi_valid _ _ LF)). lia.
      + unfold mu_beta. rewrite (zf_strm _ _ LF), (zf_ma _ _ LF), (zf_level _ _ LF), L', FF.
        rewrite (proj2 (Z.eqb_neq _ _) Slz).
        replace (ds_sym_next s + 3) with (ds_sym_next s + 1 * 3) by ring. rewrite Z.div_add by lia. lia.
  Qed.

   
  Lemma lzmu_p1 : forall s, drun ws hs PBL ILEN OCAP tot0 s -> 1 <= ds_lookahead s ->
    ds_strstart s + MIN_LOOKAHEAD <= 2 * ds_w_size s ->
    (MIN_LOOKAHEAD <= ds_lookahead s \/ ds_strstart s + ds_lookahead s <= 2 * ds_w_size s - 2) ->
    1 <= ds_level s <= 3 -> lz_strat s ->
    Qm (fst (p1_spec s)) <= Qm s /\ snd (p1_spec s) <> LBreak.
  Proof.
    intros s D Hlook Hstr G Hlv Hst. rewrite p1_spec_front.
    pose proof (p1_front_run ws hs PBL ILEN OCAP tot0 s D Hlook Hstr Hlv Hst) as FR. cbv zeta in FR.
    destruct FR as (D4 & LF4 & L4 & S4 & W4 & St4 & V4).
    pose proof (lzmu_p1_front_sym s) as SN4.
    pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    assert (Q4 : Qm (p1_front s) = Qm s).
    { unfold Qm. rewrite (Mloc_frame s (p1_front s) St4 (zf_pending _ _ LF4) (zf_bi_valid _ _ LF4)), (zf_lbs _ _ LF4).
      unfold mu_blocks, mu_beta. rewrite St4, L4, SN4, (zf_ma _ _ LF4), (zf_level _ _ LF4), (zf_lbs _ _ LF4).
      rewrite (proj2 (Z.eqb_neq _ _) Slz). reflexivity. }
    destruct (lzmu_disp (p1_front s) D4 ltac:(lia) V4 ltac:(rewrite L4, S4, W4; exact G)
                ltac:(rewrite (zf_level _ _ LF4); exact Hlv) ltac:(unfold lz_strat; rewrite (zf_strategy _ _ LF4); exact Hst))
      as [A B].
    split; [lia | exact B].
  Qed.

   
  Lemma lzmu_fast_trip : forall flush s, drun ws hs PBL ILEN OCAP tot0 s -> 1 <= ds_level s <= 3 -> lz_strat s ->
    let '(s1, o) := deflate_fast_body s flush in
    Qm s1 <= Qm s /\ (o = LBreak -> cs_avail_in (ds_strm s1) = 0).
  Proof.
    intros flush s D Hlv Hst. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    assert (KML : MIN_LOOKAHEAD = 262) by reflexivity.
    pose proof (di_look _ _ _ _ I) as L0. pose proof (di_sl _ _ _ _ I) as SL0. pose proof (dcfg_sizes s C) as (Sw & _).
    rewrite deflate_fast_body_eq.
    destruct (Z.ltb_spec (ds_lookahead s) MIN_LOOKAHEAD) as [Hl|Hl].
    - pose proof (drun_dwin ws hs PBL ILEN OCAP tot0 3 true s D) as W.
      destruct (fw_run _ _ _ _ _ _ W Hl) as (W1 & Z1 & L1 & CONS & EX & ST1 & BS1 & MS1 & NI1 & NB1).
      remember (fill_window s) as s1 eqn:Es1.
      pose proof (dwin_drun ws hs PBL ILEN OCAP tot0 3 true s s1 D W1 Z1) as D1.
      pose proof D1 as [[C1 I1 _ _ _ _ _ _ _ _] _ _].
      pose proof (dw_ws _ _ _ _ _ _ W1) as Ews1. pose proof (di_look _ _ _ _ I1) as L1'.
      destruct (lzmu_fw_Qm s s1 Z1 CONS Slz) as [Q1 _].
      cbv beta iota zeta.
      destruct (andb (ds_lookahead s1 <? MIN_LOOKAHEAD) (flush =? Z_NO_FLUSH)); cbv beta iota.
      { split; [lia | discriminate]. }
      destruct (Z.eqb_spec (ds_lookahead s1) 0) as [E0|E0]; cbv beta iota.
      { split; [lia|]. intros _. destruct EX as [X|X]; [exact X | lia]. }
      destruct (lzmu_p1 s1 D1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite (fw_level _ _ Z1); exact Hlv)
                  ltac:(unfold lz_strat; rewrite (fw_strategy _ _ Z1); exact Hst)) as [PM PB].
      destruct (p1_spec s1) as [sx ox]. cbn [fst snd] in PM, PB. split; [lia | intros X; exfalso; exact (PB X)].
    - cbv beta iota.
      destruct (lzmu_p1 s D ltac:(lia) ltac:(lia) ltac:(left; lia) Hlv Hst) as [PM PB].
      destruct (p1_spec s) as [sx ox]. cbn [fst snd] in PM, PB. split; [lia | intros X; exfalso; exact (PB X)].
  Qed.

   
  Lemma lzmu_fast_loop : forall flush n s, drun ws hs PBL ILEN OCAP tot0 s -> 1 <= ds_level s <= 3 -> lz_strat s ->
    lzm s < Z.of_nat n ->
    let '(s', r) := deflate_fast_loop n s flush in
    Qm s' <= Qm s /\ (r = None -> cs_avail_in (ds_strm s') = 0).
  Proof.
    intros flush. induction n as [|n IH]; intros s D Hlv Hst HM.
    { exfalso. unfold lzm in HM. pose proof (di_look _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))).
      pose proof (dc_ai _ _ _ _ (dp_call _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))). cbn in HM. lia. }
    rewrite deflate_fast_loop_step.
    destruct (trip_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL flush s D Hlv Hst) as [_ TP].
    pose proof (lzmu_fast_trip flush s D Hlv Hst) as TM.
    destruct (deflate_fast_body s flush) as [s1 o]. destruct TP as [[EL ES] TP]. destruct TM as [TM1 TM2].
    destruct o as [| |bs]; cbv beta iota.
    - destruct TP as [D1 M1].
      pose proof (IH s1 D1 ltac:(rewrite EL; exact Hlv) ltac:(unfold lz_strat; rewrite ES; exact Hst)
                    ltac:(rewrite Nat2Z.inj_succ in HM; lia)) as LP.
      destruct (deflate_fast_loop n s1 flush) as [s' r]. destruct LP as [LP1 LP2]. split; [lia | exact LP2].
    - split; [exact TM1 | intros _; exact (TM2 eq_refl)].
    - split; [exact TM1 | intros X; discriminate X].
  Qed.

   
  Lemma lzmu_tail : forall flush rm s v, 0 <= rm -> drunR rm 0 true ws hs PBL ILEN OCAP tot0 s -> ds_lookahead s = 0 ->
    ds_match_available s = 0 -> cs_avail_in (ds_strm s) = 0 -> 0 <= v <= ds_strstart s ->
    let '(s', bs) := deflate_tail (set_insert s v) flush in
    Qm s' <= Qm s + mu_fin bs s /\ (bs = block_done -> mu_beta s' = 0).
  Proof.
    intros flush rm s v Hrm D Hlook Hma Hai Hv. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl).
    assert (I1 : dinvR rm 0 true (set_insert s v)) by (apply dinv_set_insert; [exact I | exact Hv]).
    assert (C1 : dcfg (set_insert s v)) by (apply dcfg_set_insert; exact C).
    assert (D1 : drunR rm 0 true ws hs PBL ILEN OCAP tot0 (set_insert s v)).
    { eapply drun_lzf; [exact D | exact I1 | exact C1 | constructor; DeflateInv.dsr; reflexivity]. }
    assert (Q1 : Qm (set_insert s v) = Qm s) by (unfold Qm, Mloc, mu_blocks, mu_beta; DeflateInv.dsr; reflexivity).
    destruct (lzmu_sym3 _ _ _ _ I) as (k & K3 & K0).
    pose proof (di_room _ _ _ _ I) as RM. rewrite (cf_symend _ C) in RM.
    assert (B1 : mu_beta (set_insert s v) = k).
    { unfold mu_beta. DeflateInv.dsr. rewrite Hlook, Hma, Hai, K3, (proj2 (Z.eqb_neq _ _) Slz).
      replace (3 * k) with (k * 3) by ring. rewrite Z.div_mul by lia. lia. }
    assert (LB1 : ds_lit_bufsize (set_insert s v) = ds_lit_bufsize s) by (DeflateInv.dsr; reflexivity).
    assert (SN1 : ds_sym_next (set_insert s v) = ds_sym_next s) by (DeflateInv.dsr; reflexivity).
    assert (O1 : zlength (cs_out_rev (ds_strm (set_insert s v))) = zlength (cs_out_rev (ds_strm s))) by (DeflateInv.dsr; reflexivity).
    assert (MG : zlength (cs_out_rev (ds_strm s)) <= Mloc s)
      by (apply lzmu_Mloc_ge_out; [exact (di_pend _ _ _ _ I) | exact (proj1 (di_bv _ _ _ _ I))]).
    assert (ML1 : Mloc (set_insert s v) = Mloc s) by (unfold Mloc; DeflateInv.dsr; reflexivity).
    pose proof (lzmu_tail_cases (set_insert s v) flush) as TC.
    remember (set_insert s v) as s1 eqn:Es1.
    assert (MS1 : zlength (cs_out_rev (ds_strm s1)) <= Mloc s1) by lia.
    assert (LZ1 : ds_level s1 <> 0) by (rewrite Es1; DeflateInv.dsr; exact Slz).
    destruct (deflate_tail s1 flush) as [s' bs].
    destruct TC as [(HF & -> & HB) | [(HF & Z0 & -> & ->) | (HF & Z0 & -> & HB)]].
    -  
      pose proof (lzmu_fbo_mloc rm 0 true s1 1 Hrm D1 ltac:(right; reflexivity)) as ML.
      destruct (fbo_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL rm 0 true s1 1 Hrm D1 ltac:(right; reflexivity))
        as (_ & P2 & SN2 & BS2 & FR).
      assert (QF : Qm (flush_block_only s1 1) <= Qm s1 + ds_lit_bufsize s1 * 4).
      { apply lzmu_Qm_final.
        - exact (ff_lit_bufsize _ _ FR).
        - lia.
        - lia.
        - exact MS1.
        - unfold mu_beta. rewrite (ff_avail_in _ _ FR), (ff_lookahead _ _ FR), (ff_match_available _ _ FR), (ff_level _ _ FR), SN2.
          rewrite SN1, K3, (proj2 (Z.eqb_neq _ _) LZ1). replace (3 * k) with (k * 3) by ring. rewrite Z.div_mul by lia.
          change (0 / 3) with 0. lia. }
      split.
      + destruct HB as [-> | ->]; cbn [mu_fin]; lia.
      + intros X. destruct HB as [-> | ->]; discriminate X.
    -  
      split; [cbn [mu_fin]; lia|]. intros _. rewrite B1. rewrite SN1, K3 in Z0. lia.
    -  
      pose proof (lzmu_fbo_mloc rm 0 true s1 0 Hrm D1 ltac:(left; reflexivity)) as ML.
      destruct (fbo_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL rm 0 true s1 0 Hrm D1 ltac:(left; reflexivity))
        as (_ & P2 & SN2 & BS2 & FR).
      assert (BF : mu_beta (flush_block_only s1 0) = 0).
      { unfold mu_beta. rewrite (ff_avail_in _ _ FR), (ff_lookahead _ _ FR), (ff_match_available _ _ FR), (ff_level _ _ FR), SN2.
        rewrite Es1. DeflateInv.dsr. rewrite Hlook, Hma, Hai, (proj2 (Z.eqb_neq _ _) Slz). change (0 / 3) with 0. lia. }
      rewrite SN1, K3 in Z0.
      assert (KB : 1 <= k <= ds_lit_bufsize s - 1) by lia.
      assert (NB1 : mu_blocks s1 = 1).
      { unfold mu_blocks. rewrite B1, LB1. symmetry. apply Z.div_unique with (k - 1); lia. }
      assert (NBF : mu_blocks (flush_block_only s1 0) = 0).
      { unfold mu_blocks. rewrite BF, (ff_lit_bufsize _ _ FR), LB1. apply Z.div_small. lia. }
      assert (QF : Qm (flush_block_only s1 0) <= Qm s1).
      { unfold Qm. rewrite NB1, NBF, (ff_lit_bufsize _ _ FR). lia. }
      split.
      + destruct HB as [-> | ->]; cbn [mu_fin]; lia.
      + intros _. exact BF.
  Qed.

  Lemma lzmu_fast_q : forall flush s, drun ws hs PBL ILEN OCAP tot0 s -> 1 <= ds_level s <= 3 -> lz_strat s ->
    let '(s1, bs) := deflate_fast s flush in
    Qm s1 <= Qm s + mu_fin bs s /\ (bs = block_done -> mu_beta s1 = 0).
  Proof.
    intros flush s D Hlv Hst.
    pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    unfold deflate_fast.
    assert (HN : lzm s < Z.of_nat (lz_fuel s)).
    { unfold lz_fuel, lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL). rewrite Z2Nat.id by lia. lia. }
    destruct (loop_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL flush (lz_fuel s) s D Hlv Hst HN) as [_ LP].
    pose proof (lzmu_fast_loop flush (lz_fuel s) s D Hlv Hst HN) as LM.
    destruct (deflate_fast_loop (lz_fuel s) s flush) as [s1 r]. destruct LP as (EL & ES & LP). destruct LM as [LM1 LM2].
    destruct r as [bs|]; cbv beta iota zeta.
    - destruct LP as (-> & _ & _). split; [cbn [mu_fin]; lia | intros X; discriminate X].
    - destruct LP as (D1 & L1 & NF). pose proof (LM2 eq_refl) as AI1.
      pose proof D1 as [[C1 I1 CL1 Ews1 Ehs1 Epbl1 Sst1 Swr1 Slz1 Sfl1] P01 PO01].
      assert (MA1 : ds_match_available s1 = 0).
      { pose proof (di_maslow _ _ _ _ I1) as X.
        destruct (Z.eq_dec (ds_match_available s1) 0) as [E|E]; [exact E | exfalso; pose proof (X E) as [Y _]; rewrite EL in Y; lia]. }
      pose proof (di_str _ _ _ _ I1) as STR1.
      pose proof (lzmu_tail flush 3 s1 (if ds_strstart s1 <? MIN_MATCH - 1 then ds_strstart s1 else MIN_MATCH - 1) ltac:(lia) D1 L1 MA1 AI1
                    ltac:(unfold MIN_MATCH; destruct (Z.ltb_spec (ds_strstart s1) (3 - 1)); lia)) as TM.
      destruct (deflate_tail (set_insert s1 (if ds_strstart s1 <? MIN_MATCH - 1 then ds_strstart s1 else MIN_MATCH - 1)) flush) as [s2 bs].
      destruct TM as [TM1 TM2].
      assert (LBE : ds_lit_bufsize s1 = ds_lit_bufsize s) by lia.
      split; [| exact TM2].
      destruct bs; cbn [mu_fin] in *; lia.
  Qed.

  Theorem fast_mu : forall flush s, 0 <= flush <= 5 -> drun ws hs PBL ILEN OCAP tot0 s -> 1 <= ds_level s <= 3 -> lz_strat s ->
    ds_lit_bufsize s <= ds_w_size s -> run_mu_ok deflate_fast s flush.
  Proof.
    intros flush s HF D Hlv Hst _. unfold run_mu_ok.
    pose proof (lzmu_fast_q flush s D Hlv Hst) as FQ.
    destruct (fast_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL flush s D Hlv Hst) as [_ BP].
    destruct (deflate_fast s flush) as [s1 bs].
    destruct FQ as [FQ1 _]. destruct BP as (P1 & _).
    exact (lzmu_of_Qm ILEN OCAP tot0 s s1 bs (dp_call _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))
             (dp_call _ _ _ _ _ _ _ _ _ _ P1) FQ1).
  Qed.

  Theorem fast_done : forall flush s, 0 <= flush <= 5 -> drun ws hs PBL ILEN OCAP tot0 s -> 1 <= ds_level s <= 3 -> lz_strat s ->
    ds_lit_bufsize s <= ds_w_size s ->
    snd (deflate_fast s flush) = block_done -> mu_beta (fst (deflate_fast s flush)) = 0.
  Proof.
    intros flush s HF D Hlv Hst _.
    pose proof (lzmu_fast_q flush s D Hlv Hst) as FQ.
    destruct (deflate_fast s flush) as [s1 bs]. cbn [fst snd]. exact (proj2 FQ).
  Qed.

   

   
  Lemma lzmu_sdisp_m : forall s, drunR 3 1 false ws hs PBL ILEN OCAP tot0 s -> 1 <= ds_lookahead s ->
    (MIN_MATCH <= ds_prev_length s ->
     1 <= ds_strstart s /\ 1 <= wrap32 (ds_strstart s - 1 - ds_prev_match s) <= ds_w_size s - MIN_LOOKAHEAD
     /\ ds_prev_length s <= ds_lookahead s + 1) ->
    4 <= ds_level s -> lz_strat s ->
    MIN_MATCH <= ds_prev_length s -> ds_match_length s <= ds_prev_length s ->
    Qm (fst (DeflSlowModel.sdispatch s)) <= Qm s /\ snd (DeflSlowModel.sdispatch s) <> LBreak.
  Proof.
    intros s D Hlook Hp Hlv Hst CM1 CM2.
    pose proof D as [P P0 PO0]. pose proof P as [C I CL Ews Ehs Epbl Sst Swr Slz Sfl].
    pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl). pose proof (di_ma _ _ _ _ I) as MA01.
    unfold DeflSlowModel.sdispatch.
    rewrite (proj2 (Z.leb_le _ _) CM1), (proj2 (Z.leb_le _ _) CM2). cbv beta iota delta [andb].
    destruct (Hp CM1) as (V1 & V2 & V3).
    pose proof (DeflInvSlow2.smatch_mid_run ws hs PBL ILEN OCAP tot0 s D CM1 CM2 V1 V2 V3 Hlv Hst) as SM.
    pose proof (tally_dist_fields s (wrap32 (ds_strstart s - 1 - ds_prev_match s)) (ds_prev_length s - MIN_MATCH)) as TF.
    cbv zeta in TF. destruct TF as (T1 & _ & _ & _ & _ & T6 & _ & _ & _ & T10 & T11).
    pose proof (tally_dist_T s (wrap32 (ds_strstart s - 1 - ds_prev_match s)) (ds_prev_length s - MIN_MATCH)) as TT.
    cbv zeta in TT. destruct TT as (U1 & U2 & _ & U4).
    cbv zeta in SM |- *.
    destruct (tr_tally_dist s (wrap32 (ds_strstart s - 1 - ds_prev_match s)) (ds_prev_length s - MIN_MATCH)) as [s5 bflush].
    cbn [fst snd] in T1, T6, T10, T11, U1, U2, U4. cbv beta iota.
    destruct SM as (D11 & L11 & St11 & Lv11 & Sg11).
    rewrite lzmu_after_eq.
    match goal with |- context [after_tally ?X bflush] => remember X as s11 eqn:E11 end.
    try rewrite <- E11 in D11. try rewrite <- E11 in L11. try rewrite <- E11 in St11. try rewrite <- E11 in Lv11.
    assert (SN11 : ds_sym_next s11 = ds_sym_next s + 3).
    { rewrite E11. DeflateInv.dsr. rewrite (lzmu_slow_insert_keep _ ds_sym_next) by (intros; reflexivity). DeflateInv.dsr. lia. }
    assert (SE11 : ds_sym_end s11 = ds_sym_end s).
    { rewrite E11. DeflateInv.dsr. rewrite (lzmu_slow_insert_keep _ ds_sym_end) by (intros; reflexivity). DeflateInv.dsr. lia. }
    assert (LB11 : ds_lit_bufsize s11 = ds_lit_bufsize s).
    { rewrite E11. DeflateInv.dsr. rewrite (lzmu_slow_insert_keep _ ds_lit_bufsize) by (intros; reflexivity). DeflateInv.dsr. lia. }
    assert (PD11 : ds_pending s11 = ds_pending s).
    { rewrite E11. DeflateInv.dsr. rewrite (lzmu_slow_insert_keep _ ds_pending) by (intros; reflexivity). DeflateInv.dsr. lia. }
    assert (BV11 : ds_bi_valid s11 = ds_bi_valid s).
    { rewrite E11. DeflateInv.dsr. rewrite (lzmu_slow_insert_keep _ ds_bi_valid) by (intros; reflexivity). DeflateInv.dsr. lia. }
    assert (MA11 : ds_match_available s11 = 0) by (rewrite E11; DeflateInv.dsr; reflexivity).
    assert (Hb : bflush = (ds_sym_next s11 =? ds_sym_end s11)) by (rewrite T11, SN11, SE11; f_equal; lia).
    destruct (lzmu_after s11 bflush D11 Hb) as [A1 A2]. split; [| exact A2].
    eapply Z.le_trans; [exact A1|].
    apply lzmu_Qm_le.
    - exact LB11.
    - lia.
    - rewrite (Mloc_frame s s11 St11 PD11 BV11). lia.
    - unfold mu_beta. rewrite St11, L11, MA11, SN11, Lv11, (proj2 (Z.eqb_neq _ _) Slz).
      replace (ds_sym_next s + 3) with (ds_sym_next s + 1 * 3) by ring. rewrite Z.div_add by lia.
      unfold MIN_MATCH in CM1. lia.
  Qed.

   
  Lemma lzmu_sdisp_n : forall s, drunR 3 1 false ws hs PBL ILEN OCAP tot0 s -> 1 <= ds_lookahead s ->
    (MIN_MATCH <= ds_prev_length s -> ds_match_length s <= ds_prev_length s -> False) ->
    ds_match_available s = 0 ->
    Qm (fst (DeflSlowModel.sdispatch s)) <= Qm s /\ snd (DeflSlowModel.sdispatch s) <> LBreak.
  Proof.
    intros s D Hlook NOTM MA.
    pose proof D as [P P0 PO0]. pose proof P as [C I CL Ews Ehs Epbl Sst Swr Slz Sfl].
    pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl).
    unfold DeflSlowModel.sdispatch.
    destruct (andb (MIN_MATCH <=? ds_prev_length s) (ds_match_length s <=? ds_prev_length s)) eqn:CM.
    { exfalso. apply andb_prop in CM as [A B]. apply Z.leb_le in A. apply Z.leb_le in B. exact (NOTM A B). }
    rewrite (proj2 (Z.eqb_eq _ _) MA). cbv beta iota zeta delta [negb]. cbn [fst snd]. split; [| discriminate].
    apply lzmu_Qm_le; DeflateInv.dsr; [reflexivity | lia | unfold Mloc; DeflateInv.dsr; lia |].
    unfold mu_beta. DeflateInv.dsr. rewrite MA, (proj2 (Z.eqb_neq _ _) Slz). lia.
  Qed.

   
  Lemma lzmu_lit_tail : forall s s1 X (bflush : bool),
    drunR 3 1 false ws hs PBL ILEN OCAP tot0 s ->
    drunR (if bflush then 0 else 3) 1 false ws hs PBL ILEN OCAP tot0 s1 -> lzf s s1 ->
    ds_sym_next s1 = ds_sym_next s + 1 + 1 + 1 ->
    bflush = (ds_sym_next s + 1 + 1 + 1 =? ds_sym_end s) -> ds_lookahead s1 = ds_lookahead s ->
    ds_match_available s = 1 ->
    X = (if bflush then flush_block_only s1 0 else s1) ->
    Qm (set_lookahead (set_strstart X (ds_strstart X + 1)) (ds_lookahead (set_strstart X (ds_strstart X + 1)) - 1)) <= Qm s.
  Proof.
    intros s s1 X bflush D D1 LF1 T1 T11 LK1 MAs EX.
    pose proof D as [P P0 PO0]. pose proof P as [C I CL Ews Ehs Epbl Sst Swr Slz Sfl].
    pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl).
    pose proof (cf_symend _ C) as SE.
    assert (MG : zlength (cs_out_rev (ds_strm s)) <= Mloc s)
      by (apply lzmu_Mloc_ge_out; [exact (di_pend _ _ _ _ I) | exact (proj1 (di_bv _ _ _ _ I))]).
    destruct bflush.
    -  
      pose proof (lzmu_fbo_mloc 0 1 false s1 0 ltac:(lia) D1 ltac:(left; reflexivity)) as ML.
      destruct (fbo_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL 0 1 false s1 0 ltac:(lia) D1 ltac:(left; reflexivity))
        as (_ & P2 & SN2 & BS2 & FR).
      cbv beta iota in EX. rewrite <- EX in ML, SN2, FR. clear EX.
      symmetry in T11. apply Z.eqb_eq in T11.
      apply lzmu_Qm_block;
        [ DeflateInv.dsr; rewrite (ff_lit_bufsize _ _ FR), (zf_lbs _ _ LF1); reflexivity
        | lia
        | unfold Mloc in ML |- *; DeflateInv.dsr; rewrite (zf_strm _ _ LF1), (zf_lbs _ _ LF1) in ML; lia
        | exact MG
        | ].
      unfold mu_beta. DeflateInv.dsr.
      rewrite (ff_avail_in _ _ FR), (ff_lookahead _ _ FR), (ff_match_available _ _ FR), (ff_level _ _ FR), SN2.
      rewrite (zf_strm _ _ LF1), (zf_ma _ _ LF1), (zf_level _ _ LF1), LK1, (proj2 (Z.eqb_neq _ _) Slz).
      replace (ds_sym_next s) with ((ds_lit_bufsize s - 2) * 3) by lia.
      rewrite Z.div_mul by lia. change (0 / 3) with 0. lia.
    -  
      cbv beta iota in EX. subst X.
      apply lzmu_Qm_le;
        [ DeflateInv.dsr; exact (zf_lbs _ _ LF1)
        | lia
        | unfold Mloc; DeflateInv.dsr; rewrite (zf_strm _ _ LF1), (zf_pending _ _ LF1), (zf_bi_valid _ _ LF1); lia
        | ].
      unfold mu_beta. DeflateInv.dsr.
      rewrite (zf_strm _ _ LF1), (zf_ma _ _ LF1), (zf_level _ _ LF1), LK1, T1, (proj2 (Z.eqb_neq _ _) Slz).
      replace (ds_sym_next s + 1 + 1 + 1) with (ds_sym_next s + 1 * 3) by ring. rewrite Z.div_add by lia. lia.
  Qed.

   
  Lemma lzmu_sdisp_l : forall s, drunR 3 1 false ws hs PBL ILEN OCAP tot0 s -> 1 <= ds_lookahead s ->
    (MIN_MATCH <= ds_match_length s ->
     ds_match_length s <= ds_prev_length s \/
     1 <= ds_strstart s - ds_match_start s <= ds_w_size s - MIN_LOOKAHEAD /\ ds_match_length s <= ds_lookahead s) ->
    4 <= ds_level s -> lz_strat s ->
    (MIN_MATCH <= ds_prev_length s -> ds_match_length s <= ds_prev_length s -> False) ->
    ds_match_available s <> 0 ->
    Qm (fst (DeflSlowModel.sdispatch s)) <= Qm s /\ snd (DeflSlowModel.sdispatch s) <> LBreak.
  Proof.
    intros s D Hlook Hm Hlv Hst NOTM MA.
    pose proof D as [P P0 PO0]. pose proof P as [C I CL Ews Ehs Epbl Sst Swr Slz Sfl].
    pose proof (di_ma _ _ _ _ I) as MA01.
    unfold DeflSlowModel.sdispatch.
    destruct (andb (MIN_MATCH <=? ds_prev_length s) (ds_match_length s <=? ds_prev_length s)) eqn:CM.
    { exfalso. apply andb_prop in CM as [A B]. apply Z.leb_le in A. apply Z.leb_le in B. exact (NOTM A B). }
    rewrite (proj2 (Z.eqb_neq _ _) MA). cbv beta iota zeta delta [negb].
    pose proof (DeflInvSlow2.slit_mid_run ws hs PBL ILEN OCAP tot0 1 s ltac:(lia) D NOTM MA Hlook Hlv Hst Hm) as SL.
    pose proof (tally_lit_fields s (arr_get (ds_window s) (ds_strstart s - 1))) as TF. cbv zeta in TF.
    destruct TF as (T1 & _ & _ & _ & _ & T6 & _ & _ & _ & T10 & T11).
    pose proof (tally_lit_T s (arr_get (ds_window s) (ds_strstart s - 1))) as TT. cbv zeta in TT. destruct TT as (U1 & U2 & _ & U4).
    destruct (tr_tally_lit s (arr_get (ds_window s) (ds_strstart s - 1))) as [s1 bflush].
    cbn [fst snd] in T1, T6, T10, T11, U1, U2, U4.
    destruct SL as (D1 & LF1).
    assert (LK1 : ds_lookahead s1 = ds_lookahead s) by (rewrite (kp_lookahead _ _ U4); reflexivity).
    assert (MAs : ds_match_available s = 1) by lia.
    match goal with |- context [if cs_avail_out ?st =? 0 then _ else _] => destruct (cs_avail_out st =? 0) end;
      cbn [fst snd]; (split; [exact (lzmu_lit_tail s s1 _ bflush D D1 LF1 T1 T11 LK1 MAs eq_refl) | discriminate]).
  Qed.
  Lemma lzmu_sdisp : forall s, drunR 3 1 false ws hs PBL ILEN OCAP tot0 s -> 1 <= ds_lookahead s ->
    (MIN_MATCH <= ds_prev_length s ->
     1 <= ds_strstart s /\ 1 <= wrap32 (ds_strstart s - 1 - ds_prev_match s) <= ds_w_size s - MIN_LOOKAHEAD
     /\ ds_prev_length s <= ds_lookahead s + 1) ->
    (MIN_MATCH <= ds_match_length s ->
     ds_match_length s <= ds_prev_length s \/
     1 <= ds_strstart s - ds_match_start s <= ds_w_size s - MIN_LOOKAHEAD /\ ds_match_length s <= ds_lookahead s) ->
    4 <= ds_level s -> lz_strat s ->
    Qm (fst (DeflSlowModel.sdispatch s)) <= Qm s /\ snd (DeflSlowModel.sdispatch s) <> LBreak.
  Proof.
    intros s D Hlook Hp Hm Hlv Hst.
    destruct (Z.le_gt_cases MIN_MATCH (ds_prev_length s)) as [H1|H1];
      [destruct (Z.le_gt_cases (ds_match_length s) (ds_prev_length s)) as [H2|H2]|].
    - exact (lzmu_sdisp_m s D Hlook Hp Hlv Hst H1 H2).
    - assert (NOTM : MIN_MATCH <= ds_prev_length s -> ds_match_length s <= ds_prev_length s -> False) by lia.
      destruct (Z.eq_dec (ds_match_available s) 0) as [MA|MA];
        [exact (lzmu_sdisp_n s D Hlook NOTM MA) | exact (lzmu_sdisp_l s D Hlook Hm Hlv Hst NOTM MA)].
    - assert (NOTM : MIN_MATCH <= ds_prev_length s -> ds_match_length s <= ds_prev_length s -> False) by lia.
      destruct (Z.eq_dec (ds_match_available s) 0) as [MA|MA];
        [exact (lzmu_sdisp_n s D Hlook NOTM MA) | exact (lzmu_sdisp_l s D Hlook Hm Hlv Hst NOTM MA)].
  Qed.
   
  Lemma lzmu_sp1 : forall s, drun ws hs PBL ILEN OCAP tot0 s -> 1 <= ds_lookahead s ->
    ds_strstart s + MIN_LOOKAHEAD <= 2 * ds_w_size s -> 4 <= ds_level s -> lz_strat s ->
    Qm (fst (DeflSlowModel.slow_p1 s)) <= Qm s /\ snd (DeflSlowModel.slow_p1 s) <> LBreak.
  Proof.
    intros s D Hlook Hstr Hlv Hst. rewrite DeflInvSlow2.slow_p1_front.
    pose proof (DeflInvSlow2.slow_front_run ws hs PBL ILEN OCAP tot0 s D Hlook Hstr Hlv Hst) as FR. cbv zeta in FR.
    destruct FR as (D6 & L6 & S6 & W6 & Lv6 & Sg6 & St6 & Vp & Vm).
    pose proof (slow_front_sff s) as SF.
    pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    pose proof D6 as [[C6 I6 CL6 Ews6 Ehs6 Epbl6 Sst6 Swr6 Slz6 Sfl6] P06 PO06].
    assert (LB6 : ds_lit_bufsize (DeflInvSlow2.slow_front s) = ds_lit_bufsize s) by lia.
    assert (SN6 : ds_sym_next (DeflInvSlow2.slow_front s) = ds_sym_next s).
    { destruct (di_syms _ _ _ _ I) as (syms & Dy & _). pose proof (proj2 (sf_syms _ _ SF syms) Dy) as Dy6.
      rewrite (sy_next _ _ Dy6), (sy_next _ _ Dy). reflexivity. }
    assert (Q6 : Qm (DeflInvSlow2.slow_front s) = Qm s).
    { unfold Qm. rewrite (Mloc_frame s (DeflInvSlow2.slow_front s) St6 (sf_pend _ _ SF) (sf_bv _ _ SF)), LB6.
      unfold mu_blocks, mu_beta. rewrite St6, L6, SN6, (sf_ma _ _ SF), Lv6, LB6, (proj2 (Z.eqb_neq _ _) Slz). reflexivity. }
    destruct (lzmu_sdisp (DeflInvSlow2.slow_front s) D6 ltac:(lia) Vp Vm ltac:(lia)
                ltac:(unfold lz_strat; rewrite Sg6; exact Hst)) as [A B].
    split; [lia | exact B].
  Qed.

   
  Lemma lzmu_slow_trip : forall flush s, drun ws hs PBL ILEN OCAP tot0 s -> 4 <= ds_level s -> lz_strat s ->
    let '(s1, o) := deflate_slow_body s flush in
    Qm s1 <= Qm s /\ (o = LBreak -> cs_avail_in (ds_strm s1) = 0).
  Proof.
    intros flush s D Hlv Hst. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    assert (KML : MIN_LOOKAHEAD = 262) by reflexivity.
    pose proof (di_look _ _ _ _ I) as L0. pose proof (di_sl _ _ _ _ I) as SL0. pose proof (dcfg_sizes s C) as (Sw & _).
    rewrite DeflSlowModel.deflate_slow_body_eq.
    destruct (Z.ltb_spec (ds_lookahead s) MIN_LOOKAHEAD) as [Hl|Hl].
    - pose proof (drun_dwin ws hs PBL ILEN OCAP tot0 3 true s D) as W.
      destruct (fw_run _ _ _ _ _ _ W Hl) as (W1 & Z1 & L1 & CONS & EX & ST1 & BS1 & MS1 & NI1 & NB1).
      remember (fill_window s) as s1 eqn:Es1.
      pose proof (dwin_drun ws hs PBL ILEN OCAP tot0 3 true s s1 D W1 Z1) as D1.
      pose proof D1 as [[C1 I1 _ _ _ _ _ _ _ _] _ _].
      pose proof (dw_ws _ _ _ _ _ _ W1) as Ews1. pose proof (di_look _ _ _ _ I1) as L1'.
      destruct (lzmu_fw_Qm s s1 Z1 CONS Slz) as [Q1 _].
      cbv beta iota zeta.
      destruct (andb (ds_lookahead s1 <? MIN_LOOKAHEAD) (flush =? Z_NO_FLUSH)); cbv beta iota.
      { split; [lia | discriminate]. }
      destruct (Z.eqb_spec (ds_lookahead s1) 0) as [E0|E0]; cbv beta iota.
      { split; [lia|]. intros _. destruct EX as [X|X]; [exact X | lia]. }
      destruct (lzmu_sp1 s1 D1 ltac:(lia) ltac:(lia) ltac:(rewrite (fw_level _ _ Z1); exact Hlv)
                  ltac:(unfold lz_strat; rewrite (fw_strategy _ _ Z1); exact Hst)) as [PM PB].
      destruct (DeflSlowModel.slow_p1 s1) as [sx ox]. cbn [fst snd] in PM, PB. split; [lia | intros X; exfalso; exact (PB X)].
    - cbv beta iota.
      destruct (lzmu_sp1 s D ltac:(lia) ltac:(lia) Hlv Hst) as [PM PB].
      destruct (DeflSlowModel.slow_p1 s) as [sx ox]. cbn [fst snd] in PM, PB. split; [lia | intros X; exfalso; exact (PB X)].
  Qed.

  Lemma lzmu_slow_loop : forall flush n s, drun ws hs PBL ILEN OCAP tot0 s -> 4 <= ds_level s -> lz_strat s ->
    lzm s < Z.of_nat n ->
    let '(s', r) := deflate_slow_loop n s flush in
    Qm s' <= Qm s /\ (r = None -> cs_avail_in (ds_strm s') = 0).
  Proof.
    intros flush. induction n as [|n IH]; intros s D Hlv Hst HM.
    { exfalso. unfold lzm in HM. pose proof (di_look _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))).
      pose proof (dc_ai _ _ _ _ (dp_call _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))). cbn in HM. lia. }
    rewrite DeflSlowModel.deflate_slow_loop_step.
    destruct (DeflInvSlow2.strip_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL flush s D Hlv Hst) as [_ TP].
    pose proof (lzmu_slow_trip flush s D Hlv Hst) as TM.
    destruct (deflate_slow_body s flush) as [s1 o]. destruct TP as [[EL ES] TP]. destruct TM as [TM1 TM2].
    destruct o as [| |bs]; cbv beta iota.
    - destruct TP as [D1 M1].
      pose proof (IH s1 D1 ltac:(rewrite EL; exact Hlv) ltac:(unfold lz_strat; rewrite ES; exact Hst)
                    ltac:(rewrite Nat2Z.inj_succ in HM; lia)) as LP.
      destruct (deflate_slow_loop n s1 flush) as [s' r]. destruct LP as [LP1 LP2]. split; [lia | exact LP2].
    - split; [exact TM1 | intros _; exact (TM2 eq_refl)].
    - split; [exact TM1 | intros X; discriminate X].
  Qed.

  Lemma lzmu_slow_q : forall flush s, drun ws hs PBL ILEN OCAP tot0 s -> 4 <= ds_level s -> lz_strat s ->
    let '(s1, bs) := deflate_slow s flush in
    Qm s1 <= Qm s + mu_fin bs s /\ (bs = block_done -> mu_beta s1 = 0).
  Proof.
    intros flush s D Hlv Hst.
    pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    unfold deflate_slow.
    assert (HN : lzm s < Z.of_nat (lz_fuel s)).
    { unfold lz_fuel, lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL). rewrite Z2Nat.id by lia. lia. }
    destruct (DeflInvSlow2.sloop_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL flush (lz_fuel s) s D Hlv Hst HN)
      as [_ LP].
    pose proof (lzmu_slow_loop flush (lz_fuel s) s D Hlv Hst HN) as LM.
    destruct (deflate_slow_loop (lz_fuel s) s flush) as [s1 r]. destruct LP as (EL & ES & LP). destruct LM as [LM1 LM2].
    destruct r as [bs|]; cbv beta iota zeta.
    - destruct LP as (-> & _ & _). split; [cbn [mu_fin]; lia | intros X; discriminate X].
    - destruct LP as (D1 & L1 & NF). pose proof (LM2 eq_refl) as AI1.
      pose proof D1 as [[C1 I1 CL1 Ews1 Ehs1 Epbl1 Sst1 Swr1 Slz1 Sfl1] P01 PO01].
      pose proof (di_ma _ _ _ _ I1) as MA01.
      destruct (DeflInvSlow2.stail_mid_run ws hs PBL ILEN OCAP tot0 s1 D1 L1 ltac:(lia)
                  ltac:(unfold lz_strat; rewrite ES; exact Hst)) as (rm & Hrm & SM).
      cbv zeta in SM.
      match goal with |- context [deflate_tail (set_insert ?X _) flush] => remember X as S1 eqn:ES1 end.
      destruct SM as (D2 & L2 & MA2 & Lv2 & Sg2).
      try rewrite <- ES1 in D2. try rewrite <- ES1 in L2. try rewrite <- ES1 in MA2.
       
      assert (QA : Qm S1 = Qm s1 /\ cs_avail_in (ds_strm S1) = 0 /\ ds_lit_bufsize S1 = ds_lit_bufsize s1).
      { rewrite ES1. destruct (Z.eqb_spec (ds_match_available s1) 0) as [E|E]; cbv beta iota delta [negb].
        - split; [reflexivity|]. split; [exact AI1 | reflexivity].
        - assert (M1 : ds_match_available s1 = 1) by lia.
          pose proof (tally_lit_fields s1 (arr_get (ds_window s1) (ds_strstart s1 - 1))) as TF. cbv zeta in TF.
          destruct TF as (T1 & _ & _ & _ & _ & T6 & _ & _ & _ & T10 & T11).
          pose proof (tally_lit_T s1 (arr_get (ds_window s1) (ds_strstart s1 - 1))) as TT. cbv zeta in TT.
          destruct TT as (U1 & U2 & _ & U4).
          destruct (tr_tally_lit s1 (arr_get (ds_window s1) (ds_strstart s1 - 1))) as [t b]. cbn [fst] in T1, T6, U1, U2, U4.
          cbv beta iota.
          assert (K1 : ds_strm t = ds_strm s1) by (rewrite (kp_strm _ _ U4); reflexivity).
          assert (K2 : ds_lookahead t = ds_lookahead s1) by (rewrite (kp_lookahead _ _ U4); reflexivity).
          assert (K3 : ds_level t = ds_level s1) by (rewrite (kp_level _ _ U4); reflexivity).
          assert (BE : mu_beta (set_match_available t 0) = mu_beta s1).
          { unfold mu_beta. DeflateInv.dsr. rewrite K1, K2, K3, T1, M1, (proj2 (Z.eqb_neq _ _) Slz1).
            replace (ds_sym_next s1 + 1 + 1 + 1) with (ds_sym_next s1 + 1 * 3) by ring. rewrite Z.div_add by lia. lia. }
          assert (QE : Qm (set_match_available t 0) = Qm s1).
          { unfold Qm, mu_blocks. rewrite BE. unfold Mloc. DeflateInv.dsr. rewrite K1, U1, U2, T6. reflexivity. }
          split; [exact QE|]. DeflateInv.dsr. rewrite K1, T6. split; [exact AI1 | reflexivity]. }
      destruct QA as (QA1 & QA2 & QA3).
      pose proof (di_str _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D2))) as STR2.
      pose proof (lzmu_tail flush rm S1 (if ds_strstart S1 <? MIN_MATCH - 1 then ds_strstart S1 else MIN_MATCH - 1) Hrm D2 L2 MA2 QA2
                    ltac:(unfold MIN_MATCH; destruct (Z.ltb_spec (ds_strstart S1) (3 - 1)); lia)) as TM.
      destruct (deflate_tail (set_insert S1 (if ds_strstart S1 <? MIN_MATCH - 1 then ds_strstart S1 else MIN_MATCH - 1)) flush)
        as [s2 bs].
      destruct TM as [TM1 TM2].
      assert (LBE : ds_lit_bufsize s1 = ds_lit_bufsize s) by lia.
      split; [| exact TM2].
      destruct bs; cbn [mu_fin] in *; lia.
  Qed.

  Theorem slow_mu : forall flush s, 0 <= flush <= 5 -> drun ws hs PBL ILEN OCAP tot0 s -> 4 <= ds_level s -> lz_strat s ->
    ds_lit_bufsize s <= ds_w_size s -> run_mu_ok deflate_slow s flush.
  Proof.
    intros flush s HF D Hlv Hst _. unfold run_mu_ok.
    pose proof (lzmu_slow_q flush s D Hlv Hst) as FQ.
    destruct (DeflInvSlow2.slow_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL flush s D Hlv Hst) as [_ BP].
    destruct (deflate_slow s flush) as [s1 bs].
    destruct FQ as [FQ1 _]. destruct BP as (P1 & _).
    exact (lzmu_of_Qm ILEN OCAP tot0 s s1 bs (dp_call _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))
             (dp_call _ _ _ _ _ _ _ _ _ _ P1) FQ1).
  Qed.

  Theorem slow_done : forall flush s, 0 <= flush <= 5 -> drun ws hs PBL ILEN OCAP tot0 s -> 4 <= ds_level s -> lz_strat s ->
    ds_lit_bufsize s <= ds_w_size s ->
    snd (deflate_slow s flush) = block_done -> mu_beta (fst (deflate_slow s flush)) = 0.
  Proof.
    intros flush s HF D Hlv Hst _.
    pose proof (lzmu_slow_q flush s D Hlv Hst) as FQ.
    destruct (deflate_slow s flush) as [s1 bs]. cbn [fst snd]. exact (proj2 FQ).
  Qed.
End MU.
