(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.D4dTrip —        D4d: every trip of the four compression loops keeps D4dRank's [RK].

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    Each body is split at the point where its match search ends ([ds_pre] / [df_pre] / [dr_pre]: the hash insert
    and the search touch no field the rank reads), then each arm is counted: a literal lowers the work left by 1 or
    2, a match by at least 5, the flush after a tally by the symbols flushed. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.D4dRank.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Ltac kvs := cbn [ls_window ls_prev ls_head ls_insh ls_blockstart ls_matchlen ls_prevmatch ls_matchavail
                 ls_strstart ls_matchstart ls_lookahead ls_prevlen ls_insert ls_highwater ls_windowsize
                 setL_window setL_prev setL_head setL_insh setL_blockstart setL_matchlen setL_prevmatch
                 setL_matchavail setL_strstart setL_matchstart setL_lookahead setL_prevlen setL_insert
                 setL_highwater setL_windowsize
                 d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm
                 setD_cfg setD_status setD_lastflush setD_wrap setD_ts setD_ls setD_strm].

Ltac kvsh H := cbn [ls_window ls_prev ls_head ls_insh ls_blockstart ls_matchlen ls_prevmatch ls_matchavail
                 ls_strstart ls_matchstart ls_lookahead ls_prevlen ls_insert ls_highwater ls_windowsize
                 setL_window setL_prev setL_head setL_insh setL_blockstart setL_matchlen setL_prevmatch
                 setL_matchavail setL_strstart setL_matchstart setL_lookahead setL_prevlen setL_insert
                 setL_highwater setL_windowsize
                 d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm
                 setD_cfg setD_status setD_lastflush setD_wrap setD_ts setD_ls setD_strm] in H.

(** ** 1. deflate_slow's trip *)

Definition ds_pre (p0 : DSt) : LSt :=
  let g := d_cfg p0 in
  let ph := if Z.leb MIN_MATCH (ls_lookahead (d_ls p0))
            then insert_string g (ls_strstart (d_ls p0)) (d_ls p0)
            else (NIL, d_ls p0) in
  let hash_head := fst ph in
  let l0 := snd ph in
  let l1 := setL_matchlen (MIN_MATCH - 1)
              (setL_prevmatch (ls_matchstart l0) (setL_prevlen (ls_matchlen l0) l0)) in
  if negb (Z.eqb hash_head NIL)
     && (Z.ltb (ls_prevlen l1) (dg_max_lazy_match g))
     && (Z.leb (ls_strstart l1 - hash_head) (dg_max_dist g)) then
    let r := longest_match g l1 hash_head in
    let l1a := setL_matchstart (snd r) (setL_matchlen (fst r) l1) in
    if (Z.leb (ls_matchlen l1a) 5)
       && ((Z.eqb (dg_strategy g) Z_FILTERED)
           || ((Z.eqb (ls_matchlen l1a) MIN_MATCH)
               && (Z.ltb TOO_FAR (ls_strstart l1a - ls_matchstart l1a))))
    then setL_matchlen (MIN_MATCH - 1) l1a else l1a
  else l1.

Definition ds_post (flush : Z) (p0 : DSt) (l2 : LSt) : DsStep :=
  let g := d_cfg p0 in
  let s2 := setD_ls l2 p0 in
  if (Z.leb MIN_MATCH (ls_prevlen l2)) && (Z.leb (ls_matchlen l2) (ls_prevlen l2)) then
    let max_insert := ls_strstart l2 + ls_lookahead l2 - MIN_MATCH in
    let tt := tr_tally_dist (ls_strstart l2 - 1 - ls_prevmatch l2)
                            (ls_prevlen l2 - MIN_MATCH)
                            (dg_sym_end g) (d_ts s2) in
    let bflush := fst tt in
    let l3 := setL_prevlen (ls_prevlen l2 - 2)
                (setL_lookahead (ls_lookahead l2 - (ls_prevlen l2 - 1)) l2) in
    let l4 := ds_insert (Z.to_nat (ls_prevlen l3) + 1) g max_insert l3 in
    let l5 := setL_strstart (ls_strstart l4 + 1)
                (setL_matchlen (MIN_MATCH - 1) (setL_matchavail 0 l4)) in
    let s3 := setD_ls l5 (setD_ts (snd tt) s2) in
    if bflush then
      match flush_block 0 s3 with
      | (Some bs, s4) => DsRet bs s4
      | (None, s4) => DsCont s4
      end
    else DsCont s3
  else if negb (Z.eqb (ls_matchavail l2) 0) then
    let tt := tr_tally_lit (ls_window l2 (ls_strstart l2 - 1)) (dg_sym_end g) (d_ts s2) in
    let s3 := setD_ts (snd tt) s2 in
    let s4 := if fst tt then flush_block_only 0 s3 else s3 in
    let s5 := setD_ls (setL_lookahead (ls_lookahead (d_ls s4) - 1)
                        (setL_strstart (ls_strstart (d_ls s4) + 1) (d_ls s4))) s4 in
    if Z.eqb (zs_availout (d_strm s5)) 0 then DsRet NeedMore s5 else DsCont s5
  else
    DsCont (setD_ls (setL_lookahead (ls_lookahead l2 - 1)
                      (setL_strstart (ls_strstart l2 + 1)
                        (setL_matchavail 1 l2))) s2).

Lemma ds_body_split : forall f p0, ds_body f p0 = ds_post f p0 (ds_pre p0).
Proof. intros f p0. reflexivity. Qed.

Lemma ds_pre_kv : forall p0, KV (d_ls p0) (ds_pre p0).
Proof.
  intros p0. unfold ds_pre, KV. cbv zeta.
  destruct (Z.leb MIN_MATCH (ls_lookahead (d_ls p0))).
  - destruct (insert_string_parts (d_cfg p0) (ls_strstart (d_ls p0)) (d_ls p0)) as (A1 & A2 & A3 & A4).
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; kvs;
      rewrite ?A1, ?A2, ?A3, ?A4; repeat split; reflexivity.
  - cbn [snd]. repeat match goal with |- context [if ?c then _ else _] => destruct c end; kvs; repeat split.
Qed.

(** The rank of a state whose window state was replaced *)
Lemma rkC_ls_ts : forall l t s, rkC (setD_ls l (setD_ts t s)) = 6 * zlen (zs_in (d_strm s)) + 5 * ls_lookahead l
  + ts_symnext t + 3 * ls_matchavail l + (ls_strstart l - ls_blockstart l).
Proof. intros l t s. reflexivity. Qed.

Lemma ds_post_rk : forall f p0 l2, KV (d_ls p0) l2 -> StepRK p0 (ds_post f p0 l2).
Proof.
  intros f p0 l2 (K1 & K2 & K3 & K4). unfold ds_post. cbv zeta.
  destruct ((Z.leb MIN_MATCH (ls_prevlen l2)) && (Z.leb (ls_matchlen l2) (ls_prevlen l2))) eqn:EA.
  - (* the previous match *)
    apply andb_prop in EA. destruct EA as (EA & _). apply Z.leb_le in EA. change MIN_MATCH with 3 in EA.
    set (P := ls_prevlen l2) in *.
    match goal with |- context [tr_tally_dist ?a ?b ?c ?d] =>
      destruct (tally_dist_parts a b c d) as (T1 & T2); set (tt := tr_tally_dist a b c d) in * end.
    match goal with |- context [ds_insert ?F ?G ?MI ?L3] =>
      assert (Hp3 : ls_prevlen L3 = Z.of_nat (S (Z.to_nat (P - 3))))
        by (kvs; rewrite Nat2Z.inj_succ, Z2Nat.id by lia; lia);
      destruct (ds_insert_parts (Z.to_nat (P - 3)) F G MI L3 Hp3 ltac:(kvs; lia)) as (I1 & I2 & I3 & I4);
      set (l4 := ds_insert F G MI L3) in * end.
    kvs. kvsh I1. kvsh I2. kvsh I3. kvsh I4.
    match goal with |- context [setD_ls ?L5 (setD_ts (snd tt) (setD_ls l2 p0))] => set (s3 := setD_ls L5 (setD_ts (snd tt) (setD_ls l2 p0))) end.
    assert (H3 : rkI p0 -> rkI s3 /\ rkC s3 < rkC p0 /\ 3 <= ts_symnext (d_ts s3)).
    { intros (J1 & J2 & J3). unfold s3, rkI, rkC. kvs. rewrite T1. kvs. unfold rkC in *. kvs.
      rewrite I1, I2, I3. rewrite K1, K2, K3, K4 in *. repeat split; lia. }
    assert (H3T : rkT s3 = rkT p0 /\ (rkV p0 -> rkV s3)).
    { unfold s3, rkT, rkV. kvs. rewrite T2. kvs. split; [reflexivity | intros V; exact V]. }
    destruct (fst tt) eqn:Eb.
    + destruct (flush_block 0 s3) as [[bs|] s4] eqn:Ef; cbv iota; cbn [StepRK];
        exact (rk_after_tally_flush _ _ _ _ _ Ef H3).
    + cbn [StepRK]. apply rk_less. intros Ia. destruct (H3 Ia) as (I & L & _). split; [exact I | exact L].
  - destruct (negb (Z.eqb (ls_matchavail l2) 0)) eqn:EB.
    + (* a literal held back by the lazy match *)
      apply negb_true_iff, Z.eqb_neq in EB.
      match goal with |- context [tr_tally_lit ?a ?b ?c] =>
        destruct (tally_lit_parts a b c) as (T1 & T2 & _); set (tt := tr_tally_lit a b c) in * end.
      set (s3 := setD_ts (snd tt) (setD_ls l2 p0)).
      assert (H4 : forall s4, (s4 = flush_block_only 0 s3 \/ s4 = s3) -> rkI p0 ->
                   rkI s4 /\ rkC s4 <= rkC p0 + 3 /\ ls_blockstart (d_ls s4) <= ls_strstart (d_ls s4)).
      { intros s4 Hs4 Ia.
        assert (I3 : rkI s3 /\ rkC s3 = rkC p0 + 3).
        { destruct Ia as (J1 & J2 & J3). unfold s3, rkI, rkC. kvs. rewrite T1. unfold rkC. kvs.
          rewrite K1, K2, K3, K4 in *. repeat split; lia. }
        destruct I3 as (I3 & C3).
        destruct Hs4 as [-> | ->].
        - destruct (fbo_parts 0 s3) as (C & I). pose proof (I I3) as I4. pose proof I4 as (_ & _ & B4).
          destruct I3 as (S3 & _ & B3). split; [exact I4|]. split; [lia | exact B4].
        - split; [exact I3|]. split; [lia|]. destruct I3 as (_ & _ & B3). exact B3. }
      assert (Hs4 : forall s4, (s4 = flush_block_only 0 s3 \/ s4 = s3) ->
                    RK p0 (setD_ls (setL_lookahead (ls_lookahead (d_ls s4) - 1)
                                     (setL_strstart (ls_strstart (d_ls s4) + 1) (d_ls s4))) s4)).
      { intros s4 E4. apply rk_less. intros Ia. destruct (H4 s4 E4 Ia) as (I4 & C4 & B4).
        unfold rkI, rkC in *. kvs. destruct I4 as (S4 & M4 & _). repeat split; lia. }
      destruct (fst tt).
      * destruct (Z.eqb _ 0); cbn [StepRK]; apply Hs4; left; reflexivity.
      * destruct (Z.eqb _ 0); cbn [StepRK]; apply Hs4; right; reflexivity.
    + (* the lazy match holds the byte back *)
      apply negb_false_iff, Z.eqb_eq in EB. cbn [StepRK]. apply rk_less. intros (J1 & J2 & J3).
      unfold rkI, rkC. kvs. rewrite K1, K2, K3, K4 in *. rewrite EB in *. repeat split; lia.
Qed.

Lemma ds_body_rk : forall f p0, StepRK p0 (ds_body f p0).
Proof. intros f p0. rewrite ds_body_split. apply ds_post_rk. apply ds_pre_kv. Qed.

(** ** 2. A tally's arm: the tally lowered the work left, then the flush (if any) lowers it further *)

Lemma arm_rk : forall a s3 (b : bool),
  (rkI a -> rkI s3 /\ rkC s3 < rkC a /\ 3 <= ts_symnext (d_ts s3)) ->
  StepRK a (if b then match flush_block 0 s3 with
                      | (Some bs, s4) => DsRet bs s4
                      | (None, s4) => DsCont s4
                      end
            else DsCont s3).
Proof.
  intros a s3 b H. destruct b.
  - destruct (flush_block 0 s3) as [[bs|] s4] eqn:Ef; cbn [StepRK]; exact (rk_after_tally_flush _ _ _ _ _ Ef H).
  - cbn [StepRK]. apply rk_less. intros Ia. destruct (H Ia) as (I & L & _). split; [exact I | exact L].
Qed.

(** ** 3. deflate_fast's trip *)

Definition df_pre (p0 : DSt) : LSt :=
  let g := d_cfg p0 in
  let ph := if Z.leb MIN_MATCH (ls_lookahead (d_ls p0))
            then insert_string g (ls_strstart (d_ls p0)) (d_ls p0)
            else (NIL, d_ls p0) in
  let hash_head := fst ph in
  let l0 := snd ph in
  if negb (Z.eqb hash_head NIL)
     && (Z.leb (ls_strstart l0 - hash_head) (dg_max_dist g))
  then let r := longest_match g l0 hash_head in
       setL_matchstart (snd r) (setL_matchlen (fst r) l0)
  else l0.

Definition df_post (flush : Z) (p0 : DSt) (l1 : LSt) : DsStep :=
  let g := d_cfg p0 in
  let s2 := setD_ls l1 p0 in
  if Z.leb MIN_MATCH (ls_matchlen l1) then
    let tt := tr_tally_dist (ls_strstart l1 - ls_matchstart l1)
                            (ls_matchlen l1 - MIN_MATCH)
                            (dg_sym_end g) (d_ts s2) in
    let l2 := setL_lookahead (ls_lookahead l1 - ls_matchlen l1) l1 in
    let l4 :=
      if (Z.leb (ls_matchlen l2) (dg_max_lazy_match g))
         && (Z.leb MIN_MATCH (ls_lookahead l2)) then
        let l3 := setL_matchlen (ls_matchlen l2 - 1) l2 in
        let l3b := df_insert (Z.to_nat (ls_matchlen l3) + 1) g (ls_matchlen l3) l3 in
        setL_strstart (ls_strstart l3b + 1) (setL_matchlen 0 l3b)
      else
        let l3 := setL_matchlen 0 (setL_strstart (ls_strstart l2 + ls_matchlen l2) l2) in
        let h0 := ls_window l3 (ls_strstart l3) in
        setL_insh (update_hash g h0 (ls_window l3 (ls_strstart l3 + 1))) l3 in
    let s3 := setD_ls l4 (setD_ts (snd tt) s2) in
    if fst tt then
      match flush_block 0 s3 with
      | (Some bs, s4) => DsRet bs s4
      | (None, s4) => DsCont s4
      end
    else DsCont s3
  else
    let tt := tr_tally_lit (ls_window l1 (ls_strstart l1)) (dg_sym_end g) (d_ts s2) in
    let s3 := setD_ls (setL_strstart (ls_strstart l1 + 1)
                        (setL_lookahead (ls_lookahead l1 - 1) l1))
                      (setD_ts (snd tt) s2) in
    if fst tt then
      match flush_block 0 s3 with
      | (Some bs, s4) => DsRet bs s4
      | (None, s4) => DsCont s4
      end
    else DsCont s3.

Lemma df_body_split : forall f p0, df_body f p0 = df_post f p0 (df_pre p0).
Proof. intros f p0. reflexivity. Qed.

Lemma df_pre_kv : forall p0, KV (d_ls p0) (df_pre p0).
Proof.
  intros p0. unfold df_pre, KV. cbv zeta.
  destruct (Z.leb MIN_MATCH (ls_lookahead (d_ls p0))).
  - destruct (insert_string_parts (d_cfg p0) (ls_strstart (d_ls p0)) (d_ls p0)) as (A1 & A2 & A3 & A4).
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; kvs;
      rewrite ?A1, ?A2, ?A3, ?A4; repeat split; reflexivity.
  - cbn [snd]. repeat match goal with |- context [if ?c then _ else _] => destruct c end; kvs; repeat split.
Qed.

Lemma df_post_rk : forall f p0 l1, KV (d_ls p0) l1 -> StepRK p0 (df_post f p0 l1).
Proof.
  intros f p0 l1 (K1 & K2 & K3 & K4). unfold df_post. cbv zeta.
  destruct (Z.leb MIN_MATCH (ls_matchlen l1)) eqn:EA.
  - apply Z.leb_le in EA. change MIN_MATCH with 3 in EA.
    match goal with |- context [tr_tally_dist ?a ?b ?c ?d] =>
      destruct (tally_dist_parts a b c d) as (T1 & T2); set (tt := tr_tally_dist a b c d) in * end.
    apply arm_rk. intros (J1 & J2 & J3).
    unfold rkI, rkC. kvs. rewrite T1. unfold rkC in *. kvs.
    match goal with |- context [if ?c then _ else _] => destruct c end.
    + kvs.
      match goal with |- context [df_insert ?F ?G ?N ?L3] =>
        destruct (df_insert_parts (Z.to_nat (ls_matchlen l1 - 2)) F G N L3
                    ltac:(rewrite Nat2Z.inj_succ, Z2Nat.id by lia; lia) ltac:(lia)) as (I1 & I2 & I3 & I4) end.
      rewrite I1, I2, I3, I4. kvs. rewrite K1, K2, K3, K4 in *. repeat split; lia.
    + kvs. rewrite K1, K2, K3, K4 in *. repeat split; lia.
  - match goal with |- context [tr_tally_lit ?a ?b ?c] =>
      destruct (tally_lit_parts a b c) as (T1 & T2 & _); set (tt := tr_tally_lit a b c) in * end.
    apply arm_rk. intros (J1 & J2 & J3).
    unfold rkI, rkC. kvs. rewrite T1. unfold rkC in *. kvs. rewrite K1, K2, K3, K4 in *. repeat split; lia.
Qed.

Lemma df_body_rk : forall f p0, StepRK p0 (df_body f p0).
Proof. intros f p0. rewrite df_body_split. apply df_post_rk. apply df_pre_kv. Qed.

(** ** 4. deflate_rle's and deflate_huff's trips *)

Definition dr_pre (p0 : DSt) : LSt :=
  let l0 := setL_matchlen 0 (d_ls p0) in
  let w  := ls_window l0 in
  let ss := ls_strstart l0 in
  if (Z.leb MIN_MATCH (ls_lookahead l0)) && (Z.ltb 0 ss) then
    let pv := w (ss - 1) in
    if (Z.eqb (w ss) pv) && (Z.eqb (w (ss + 1)) pv) && (Z.eqb (w (ss + 2)) pv)
    then let ml := rle_run (Z.to_nat MAX_MATCH) w ss pv 3 in
         setL_matchlen (if Z.ltb (ls_lookahead l0) ml then ls_lookahead l0 else ml) l0
    else l0
  else l0.

Definition dr_post (flush : Z) (p0 : DSt) (l1 : LSt) : DsStep :=
  let g := d_cfg p0 in
  let w  := ls_window (setL_matchlen 0 (d_ls p0)) in
  let ss := ls_strstart (setL_matchlen 0 (d_ls p0)) in
  let s2 := setD_ls l1 p0 in
  if Z.leb MIN_MATCH (ls_matchlen l1) then
    let tt := tr_tally_dist 1 (ls_matchlen l1 - MIN_MATCH) (dg_sym_end g) (d_ts s2) in
    let l2 := setL_matchlen 0
                (setL_strstart (ls_strstart l1 + ls_matchlen l1)
                  (setL_lookahead (ls_lookahead l1 - ls_matchlen l1) l1)) in
    let s3 := setD_ls l2 (setD_ts (snd tt) s2) in
    if fst tt then match flush_block 0 s3 with
                   | (Some bs, s4) => DsRet bs s4 | (None, s4) => DsCont s4 end
    else DsCont s3
  else
    let tt := tr_tally_lit (w ss) (dg_sym_end g) (d_ts s2) in
    let s3 := setD_ls (setL_strstart (ss + 1) (setL_lookahead (ls_lookahead l1 - 1) l1))
                      (setD_ts (snd tt) s2) in
    if fst tt then match flush_block 0 s3 with
                   | (Some bs, s4) => DsRet bs s4 | (None, s4) => DsCont s4 end
    else DsCont s3.

Lemma dr_body_split : forall f p0, dr_body f p0 = dr_post f p0 (dr_pre p0).
Proof. intros f p0. reflexivity. Qed.

Lemma dr_pre_kv : forall p0, KV (d_ls p0) (dr_pre p0).
Proof.
  intros p0. unfold dr_pre, KV. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; kvs; repeat split.
Qed.

Lemma dr_post_rk : forall f p0 l1, KV (d_ls p0) l1 -> StepRK p0 (dr_post f p0 l1).
Proof.
  intros f p0 l1 (K1 & K2 & K3 & K4). unfold dr_post. cbv zeta.
  destruct (Z.leb MIN_MATCH (ls_matchlen l1)) eqn:EA.
  - apply Z.leb_le in EA. change MIN_MATCH with 3 in EA.
    match goal with |- context [tr_tally_dist ?a ?b ?c ?d] =>
      destruct (tally_dist_parts a b c d) as (T1 & T2); set (tt := tr_tally_dist a b c d) in * end.
    apply arm_rk. intros (J1 & J2 & J3).
    unfold rkI, rkC. kvs. rewrite T1. unfold rkC in *. kvs. rewrite K1, K2, K3, K4 in *. repeat split; lia.
  - match goal with |- context [tr_tally_lit ?a ?b ?c] =>
      destruct (tally_lit_parts a b c) as (T1 & T2 & _); set (tt := tr_tally_lit a b c) in * end.
    apply arm_rk. intros (J1 & J2 & J3).
    unfold rkI, rkC. kvs. rewrite T1. unfold rkC in *. kvs. rewrite ?K1, ?K2, ?K3, ?K4 in *. repeat split; lia.
Qed.

Lemma dr_body_rk : forall f p0, StepRK p0 (dr_body f p0).
Proof. intros f p0. rewrite dr_body_split. apply dr_post_rk. apply dr_pre_kv. Qed.

Lemma dh_body_rk : forall f p0, StepRK p0 (dh_body f p0).
Proof.
  intros f p0. unfold dh_body. cbv zeta.
  match goal with |- context [tr_tally_lit ?a ?b ?c] =>
    destruct (tally_lit_parts a b c) as (T1 & T2 & _); set (tt := tr_tally_lit a b c) in * end.
  apply arm_rk. intros (J1 & J2 & J3).
  unfold rkI, rkC. kvs. rewrite T1. unfold rkC in *. kvs. repeat split; lia.
Qed.

(** ** 5. The steps (fill, then the body), the loops, the tail, the four functions *)

Lemma rk_fill : forall b s, RK s (fill_if b s).
Proof.
  intros b s Ia. destruct (fill_parts b s) as (C & L & T & Ets & I).
  split; [exact (I Ia)|]. split; [lia|]. right. split; [exact T|].
  unfold rkV. rewrite Ets. intros V; exact V.
Qed.

Lemma ds_step_rk : forall f s, StepRK s (ds_step f s).
Proof.
  intros f s. unfold ds_step.
  destruct ((ds_need s) && (ds_need (ds_fill s)) && (Z.eqb f Z_NO_FLUSH)); [exact (rk_fill _ s)|].
  destruct ((ds_need s) && (Z.eqb (ls_lookahead (d_ls (ds_fill s))) 0)); [exact (rk_fill _ s)|].
  exact (steprk_trans _ _ _ (rk_fill _ s) (ds_body_rk f _)).
Qed.

Lemma df_step_rk : forall f s, StepRK s (df_step f s).
Proof.
  intros f s. unfold df_step.
  destruct ((ds_need s) && (ds_need (ds_fill s)) && (Z.eqb f Z_NO_FLUSH)); [exact (rk_fill _ s)|].
  destruct ((ds_need s) && (Z.eqb (ls_lookahead (d_ls (ds_fill s))) 0)); [exact (rk_fill _ s)|].
  exact (steprk_trans _ _ _ (rk_fill _ s) (df_body_rk f _)).
Qed.

Lemma dr_step_rk : forall f s, StepRK s (dr_step f s).
Proof.
  intros f s. unfold dr_step.
  destruct ((dr_need s) && (dr_need (dr_fill s)) && (Z.eqb f Z_NO_FLUSH)); [exact (rk_fill _ s)|].
  destruct ((dr_need s) && (Z.eqb (ls_lookahead (d_ls (dr_fill s))) 0)); [exact (rk_fill _ s)|].
  exact (steprk_trans _ _ _ (rk_fill _ s) (dr_body_rk f _)).
Qed.

Lemma dh_step_rk : forall f s, StepRK s (dh_step f s).
Proof.
  intros f s. unfold dh_step.
  destruct ((dh_need s) && (dh_need (dh_fill s))); [destruct (Z.eqb f Z_NO_FLUSH); exact (rk_fill _ s)|].
  exact (steprk_trans _ _ _ (rk_fill _ s) (dh_body_rk f _)).
Qed.

Lemma ds_loop_rk : forall n f s o s', ds_loop n f s = (o, s') -> RK s s'.
Proof.
  induction n as [|n IH]; intros f s o s' E; cbn [ds_loop] in E; [injection E as _ <-; apply rk_refl|].
  pose proof (ds_step_rk f s) as H. destruct (ds_step f s) as [s1| bs s1| s1].
  - exact (rk_trans _ _ _ H (IH _ _ _ _ E)).
  - injection E as _ <-. exact H.
  - injection E as _ <-. exact H.
Qed.

Lemma df_loop_rk : forall n f s o s', df_loop n f s = (o, s') -> RK s s'.
Proof.
  induction n as [|n IH]; intros f s o s' E; cbn [df_loop] in E; [injection E as _ <-; apply rk_refl|].
  pose proof (df_step_rk f s) as H. destruct (df_step f s) as [s1| bs s1| s1].
  - exact (rk_trans _ _ _ H (IH _ _ _ _ E)).
  - injection E as _ <-. exact H.
  - injection E as _ <-. exact H.
Qed.

Lemma dr_loop_rk : forall n f s o s', dr_loop n f s = (o, s') -> RK s s'.
Proof.
  induction n as [|n IH]; intros f s o s' E; cbn [dr_loop] in E; [injection E as _ <-; apply rk_refl|].
  pose proof (dr_step_rk f s) as H. destruct (dr_step f s) as [s1| bs s1| s1].
  - exact (rk_trans _ _ _ H (IH _ _ _ _ E)).
  - injection E as _ <-. exact H.
  - injection E as _ <-. exact H.
Qed.

Lemma dh_loop_rk : forall n f s o s', dh_loop n f s = (o, s') -> RK s s'.
Proof.
  induction n as [|n IH]; intros f s o s' E; cbn [dh_loop] in E; [injection E as _ <-; apply rk_refl|].
  pose proof (dh_step_rk f s) as H. destruct (dh_step f s) as [s1| bs s1| s1].
  - exact (rk_trans _ _ _ H (IH _ _ _ _ E)).
  - injection E as _ <-. exact H.
  - injection E as _ <-. exact H.
Qed.

(** The common tail: away from Z_FINISH it keeps [RK] (a held literal is tallied as it is released, and a flush
    happens only with symbols); at Z_FINISH it ends the stream's data (FinishStarted / FinishDone). *)
Lemma ds_tail_rk : forall f e i s bs s', ds_tail f e i s = (bs, s') ->
  (f <> Z_FINISH -> RK s s' /\ bs = BlockDone \/ RK s s' /\ bs = NeedMore)
  /\ (f = Z_FINISH -> bs = FinishStarted \/ bs = FinishDone).
Proof.
  intros f e i s bs s' E. unfold ds_tail in E. cbv zeta in E.
  set (s1 := if e && negb (Z.eqb (ls_matchavail (d_ls s)) 0) then
               setD_ls (setL_matchavail 0 (d_ls s))
                 (setD_ts (snd (tr_tally_lit (ls_window (d_ls s) (ls_strstart (d_ls s) - 1))
                                             (dg_sym_end (d_cfg s)) (d_ts s))) s)
             else s) in E.
  assert (R1 : RK s s1).
  { unfold s1. destruct (e && negb (Z.eqb (ls_matchavail (d_ls s)) 0)) eqn:Ee; [|apply rk_refl].
    apply andb_prop in Ee. destruct Ee as (_ & Ee). apply negb_true_iff, Z.eqb_neq in Ee.
    match goal with |- context [tr_tally_lit ?a ?b ?c] =>
      destruct (tally_lit_parts a b c) as (T1 & T2 & _) end.
    intros (J1 & J2 & J3). unfold rkI, rkC, rkT, rkV. kvs. rewrite T1, T2.
    split; [repeat split; lia|]. split; [lia|]. right. split; [reflexivity | intros V; exact V]. }
  set (s2 := setD_ls (setL_insert (if i then (if Z.ltb (ls_strstart (d_ls s1)) (MIN_MATCH - 1)
                                              then ls_strstart (d_ls s1) else MIN_MATCH - 1)
                                   else 0) (d_ls s1)) s1) in E.
  assert (R2 : RK s s2).
  { apply (rk_trans _ s1); [exact R1|]. apply rk_same; unfold s2, rkI, rkC, rkT, rkV; kvs;
      [intros H; exact H | reflexivity | reflexivity | intros H; exact H]. }
  split.
  - intros Hf. replace (Z.eqb f Z_FINISH) with false in E by (symmetry; apply Z.eqb_neq; exact Hf).
    destruct (negb (Z.eqb (ts_symnext (d_ts s2)) 0)) eqn:Es.
    + apply negb_true_iff, Z.eqb_neq in Es.
      destruct (flush_block 0 s2) as [o s3] eqn:Ef.
      destruct (fb_parts _ _ _ _ Ef) as (Es3 & Ho).
      assert (R3 : RK s s3).
      { rewrite Es3. apply (rk_trans _ s2); [exact R2|]. apply rk_fbo_strict. intros (J & _). lia. }
      destruct o as [b0|]; cbv iota in E; injection E as <- <-.
      * destruct Ho as [Ho|Ho]; [|discriminate Ho]. injection Ho as <-.
        right. split; [exact R3 | reflexivity].
      * left. split; [exact R3 | reflexivity].
    + injection E as <- <-. left. split; [exact R2 | reflexivity].
  - intros ->. change (Z.eqb Z_FINISH Z_FINISH) with true in E. cbv iota in E.
    destruct (flush_block 1 s2) as [[b0|] s3] eqn:Ef; cbv iota in E; injection E as <- <-;
      destruct (fb_parts _ _ _ _ Ef) as (_ & Ho); [|right; reflexivity].
    destruct Ho as [Ho|Ho]; [injection Ho as <-; left; reflexivity | discriminate].
Qed.

(** The weak form: the work left does not rise (the final block may write bits with nothing in it). *)
Definition RK0 (a b : DSt) : Prop := rkI a -> rkI b /\ rkC b <= rkC a.

Lemma rk0_of : forall a b, RK a b -> RK0 a b.
Proof. intros a b H Ia. destruct (H Ia) as (I & C & _). split; [exact I | exact C]. Qed.

Lemma rk0_trans : forall a b c, RK0 a b -> RK0 b c -> RK0 a c.
Proof. intros a b c H1 H2 Ia. destruct (H1 Ia) as (Ib & C1). destruct (H2 Ib) as (Ic & C2). split; [exact Ic | lia]. Qed.

Lemma rk0_fbo : forall k s, RK0 s (flush_block_only k s).
Proof.
  intros k s Is. destruct (fbo_parts k s) as (C & I). split; [exact (I Is)|].
  destruct Is as (S & _ & B). lia.
Qed.

(** The tail before its flush *)
Definition tail_s2 (e i : bool) (s : DSt) : DSt :=
  let g := d_cfg s in
  let s1 :=
    if e && negb (Z.eqb (ls_matchavail (d_ls s)) 0) then
      let tt := tr_tally_lit (ls_window (d_ls s) (ls_strstart (d_ls s) - 1))
                             (dg_sym_end g) (d_ts s) in
      setD_ls (setL_matchavail 0 (d_ls s)) (setD_ts (snd tt) s)
    else s in
  let l  := d_ls s1 in
  setD_ls (setL_insert (if i then (if Z.ltb (ls_strstart l) (MIN_MATCH - 1)
                                   then ls_strstart l else MIN_MATCH - 1)
                        else 0) l) s1.

Lemma ds_tail_split : forall f e i s, ds_tail f e i s =
  (if Z.eqb f Z_FINISH then
     match flush_block 1 (tail_s2 e i s) with
     | (Some bs, s3) => (bs, s3)
     | (None, s3) => (FinishDone, s3)
     end
   else if negb (Z.eqb (ts_symnext (d_ts (tail_s2 e i s))) 0) then
     match flush_block 0 (tail_s2 e i s) with
     | (Some bs, s3) => (bs, s3)
     | (None, s3) => (BlockDone, s3)
     end
   else (BlockDone, tail_s2 e i s)).
Proof. intros f e i s. reflexivity. Qed.

Lemma tail_s2_rk : forall e i s, RK s (tail_s2 e i s).
Proof.
  intros e i s. unfold tail_s2. cbv zeta.
  set (s1 := if e && negb (Z.eqb (ls_matchavail (d_ls s)) 0) then
               setD_ls (setL_matchavail 0 (d_ls s))
                 (setD_ts (snd (tr_tally_lit (ls_window (d_ls s) (ls_strstart (d_ls s) - 1))
                                             (dg_sym_end (d_cfg s)) (d_ts s))) s)
             else s).
  assert (R1 : RK s s1).
  { unfold s1. destruct (e && negb (Z.eqb (ls_matchavail (d_ls s)) 0)) eqn:Ee; [|apply rk_refl].
    apply andb_prop in Ee. destruct Ee as (_ & Ee). apply negb_true_iff, Z.eqb_neq in Ee.
    match goal with |- context [tr_tally_lit ?a ?b ?c] =>
      destruct (tally_lit_parts a b c) as (T1 & T2 & _) end.
    intros (J1 & J2 & J3). unfold rkI, rkC, rkT, rkV. kvs. rewrite T1, T2.
    split; [repeat split; lia|]. split; [lia|]. right. split; [reflexivity | intros V; exact V]. }
  apply (rk_trans _ s1); [exact R1|]. apply rk_same; unfold rkI, rkC, rkT, rkV; kvs;
    [intros H; exact H | reflexivity | reflexivity | intros H; exact H].
Qed.

Lemma ds_tail_fin : forall e i s bs s', ds_tail Z_FINISH e i s = (bs, s') -> RK0 s s'.
Proof.
  intros e i s bs s' E. rewrite ds_tail_split in E. change (Z.eqb Z_FINISH Z_FINISH) with true in E.
  cbv iota in E.
  destruct (flush_block 1 (tail_s2 e i s)) as [o s3] eqn:Ef.
  destruct (fb_parts _ _ _ _ Ef) as (-> & _).
  assert (R : RK0 s (flush_block_only 1 (tail_s2 e i s)))
    by exact (rk0_trans _ _ _ (rk0_of _ _ (tail_s2_rk e i s)) (rk0_fbo 1 _)).
  destruct o; injection E as _ <-; exact R.
Qed.

(** ** 6. What the loops answer *)

Definition StepNM (r : DsStep) : Prop :=
  match r with DsRet bs _ => bs = NeedMore | DsCont _ => True | DsBreak _ => False end.

Lemma fb_nm : forall x o s, flush_block 0 x = (o, s) -> o = Some NeedMore \/ o = None.
Proof.
  intros x o s E. destruct (fb_parts _ _ _ _ E) as (_ & [H | H]); [left; exact H | right; exact H].
Qed.

Ltac nm_go :=
  repeat match goal with
  | |- StepNM (if ?c then _ else _) => destruct c
  | |- StepNM (match flush_block 0 ?x with _ => _ end) =>
      let E := fresh "E" in let o := fresh "o" in
      destruct (flush_block 0 x) as [o ?] eqn:E; destruct (fb_nm _ _ _ E) as [-> | ->]; cbv iota
  | |- StepNM (DsCont _) => exact I
  | |- StepNM (DsRet _ _) => reflexivity
  end.

Lemma ds_body_nm : forall f p0, StepNM (ds_body f p0).
Proof. intros f p0. rewrite ds_body_split. unfold ds_post. cbv zeta. nm_go. Qed.

Lemma df_body_nm : forall f p0, StepNM (df_body f p0).
Proof. intros f p0. rewrite df_body_split. unfold df_post. cbv zeta. nm_go. Qed.

Lemma dr_body_nm : forall f p0, StepNM (dr_body f p0).
Proof. intros f p0. rewrite dr_body_split. unfold dr_post. cbv zeta. nm_go. Qed.

Lemma dh_body_nm : forall f p0, StepNM (dh_body f p0).
Proof. intros f p0. unfold dh_body. cbv zeta. nm_go. Qed.

(** At Z_NO_FLUSH a step never breaks; every step's early return is need_more. *)
Definition StepNM' (r : DsStep) : Prop := match r with DsRet bs _ => bs = NeedMore | _ => True end.

Definition StepNF (f : Z) (r : DsStep) : Prop :=
  StepNM' r /\ (f = Z_NO_FLUSH -> match r with DsBreak _ => False | _ => True end).

Lemma ds_step_nf : forall f s, StepNF f (ds_step f s).
Proof.
  intros f s. unfold ds_step.
  destruct ((ds_need s) && (ds_need (ds_fill s)) && (Z.eqb f Z_NO_FLUSH)) eqn:E1;
    [split; [reflexivity | intros _; exact I]|].
  destruct ((ds_need s) && (Z.eqb (ls_lookahead (d_ls (ds_fill s))) 0)) eqn:E2.
  - split; [exact I|]. intros ->. apply andb_prop in E2. destruct E2 as (N1 & N2).
    apply Z.eqb_eq in N2. rewrite N1 in E1. unfold ds_need in E1 at 1. rewrite N2 in E1. discriminate E1.
  - pose proof (ds_body_nm f (ds_fill s)) as H.
    destruct (ds_body f (ds_fill s));
      [split; [exact I | intros _; exact I] | split; [exact H | intros _; exact I] | destruct H].
Qed.

Lemma df_step_nf : forall f s, StepNF f (df_step f s).
Proof.
  intros f s. unfold df_step.
  destruct ((ds_need s) && (ds_need (ds_fill s)) && (Z.eqb f Z_NO_FLUSH)) eqn:E1;
    [split; [reflexivity | intros _; exact I]|].
  destruct ((ds_need s) && (Z.eqb (ls_lookahead (d_ls (ds_fill s))) 0)) eqn:E2.
  - split; [exact I|]. intros ->. apply andb_prop in E2. destruct E2 as (N1 & N2).
    apply Z.eqb_eq in N2. rewrite N1 in E1. unfold ds_need in E1 at 1. rewrite N2 in E1. discriminate E1.
  - pose proof (df_body_nm f (ds_fill s)) as H.
    destruct (df_body f (ds_fill s));
      [split; [exact I | intros _; exact I] | split; [exact H | intros _; exact I] | destruct H].
Qed.

Lemma dr_step_nf : forall f s, StepNF f (dr_step f s).
Proof.
  intros f s. unfold dr_step.
  destruct ((dr_need s) && (dr_need (dr_fill s)) && (Z.eqb f Z_NO_FLUSH)) eqn:E1;
    [split; [reflexivity | intros _; exact I]|].
  destruct ((dr_need s) && (Z.eqb (ls_lookahead (d_ls (dr_fill s))) 0)) eqn:E2.
  - split; [exact I|]. intros ->. apply andb_prop in E2. destruct E2 as (N1 & N2).
    apply Z.eqb_eq in N2. rewrite N1 in E1. unfold dr_need in E1 at 1. rewrite N2 in E1. discriminate E1.
  - pose proof (dr_body_nm f (dr_fill s)) as H.
    destruct (dr_body f (dr_fill s));
      [split; [exact I | intros _; exact I] | split; [exact H | intros _; exact I] | destruct H].
Qed.

Lemma dh_step_nf : forall f s, StepNF f (dh_step f s).
Proof.
  intros f s. unfold dh_step.
  destruct ((dh_need s) && (dh_need (dh_fill s))).
  - destruct (Z.eqb_spec f Z_NO_FLUSH) as [->|N]; [split; [reflexivity | intros _; exact I]|].
    split; [exact I | intros E; exact (N E)].
  - pose proof (dh_body_nm f (dh_fill s)) as H.
    destruct (dh_body f (dh_fill s));
      [split; [exact I | intros _; exact I] | split; [exact H | intros _; exact I] | destruct H].
Qed.

Lemma ds_loop_nf : forall n f s o s', ds_loop n f s = (o, s') ->
  (forall bs, o = Some bs -> bs = NeedMore) /\ (f = Z_NO_FLUSH -> o <> None).
Proof.
  induction n as [|n IH]; intros f s o s' E; cbn [ds_loop] in E;
    [injection E as <- _; split; [intros bs Hb; injection Hb as <-; reflexivity | intros _; discriminate]|].
  pose proof (ds_step_nf f s) as (H1 & H2). destruct (ds_step f s) as [s1| bs s1| s1].
  - exact (IH _ _ _ _ E).
  - injection E as <- _. split; [intros b Hb; injection Hb as <-; exact H1 | intros _; discriminate].
  - injection E as <- _. split; [intros b Hb; discriminate Hb | intros Hf; exfalso; exact (H2 Hf)].
Qed.

Lemma df_loop_nf : forall n f s o s', df_loop n f s = (o, s') ->
  (forall bs, o = Some bs -> bs = NeedMore) /\ (f = Z_NO_FLUSH -> o <> None).
Proof.
  induction n as [|n IH]; intros f s o s' E; cbn [df_loop] in E;
    [injection E as <- _; split; [intros bs Hb; injection Hb as <-; reflexivity | intros _; discriminate]|].
  pose proof (df_step_nf f s) as (H1 & H2). destruct (df_step f s) as [s1| bs s1| s1].
  - exact (IH _ _ _ _ E).
  - injection E as <- _. split; [intros b Hb; injection Hb as <-; exact H1 | intros _; discriminate].
  - injection E as <- _. split; [intros b Hb; discriminate Hb | intros Hf; exfalso; exact (H2 Hf)].
Qed.

Lemma dr_loop_nf : forall n f s o s', dr_loop n f s = (o, s') ->
  (forall bs, o = Some bs -> bs = NeedMore) /\ (f = Z_NO_FLUSH -> o <> None).
Proof.
  induction n as [|n IH]; intros f s o s' E; cbn [dr_loop] in E;
    [injection E as <- _; split; [intros bs Hb; injection Hb as <-; reflexivity | intros _; discriminate]|].
  pose proof (dr_step_nf f s) as (H1 & H2). destruct (dr_step f s) as [s1| bs s1| s1].
  - exact (IH _ _ _ _ E).
  - injection E as <- _. split; [intros b Hb; injection Hb as <-; exact H1 | intros _; discriminate].
  - injection E as <- _. split; [intros b Hb; discriminate Hb | intros Hf; exfalso; exact (H2 Hf)].
Qed.

Lemma dh_loop_nf : forall n f s o s', dh_loop n f s = (o, s') ->
  (forall bs, o = Some bs -> bs = NeedMore) /\ (f = Z_NO_FLUSH -> o <> None).
Proof.
  induction n as [|n IH]; intros f s o s' E; cbn [dh_loop] in E;
    [injection E as <- _; split; [intros bs Hb; injection Hb as <-; reflexivity | intros _; discriminate]|].
  pose proof (dh_step_nf f s) as (H1 & H2). destruct (dh_step f s) as [s1| bs s1| s1].
  - exact (IH _ _ _ _ E).
  - injection E as <- _. split; [intros b Hb; injection Hb as <-; exact H1 | intros _; discriminate].
  - injection E as <- _. split; [intros b Hb; discriminate Hb | intros Hf; exfalso; exact (H2 Hf)].
Qed.

(** ** 7. The four functions *)

Definition FnSpec (f : Z) (s : DSt) (bs : BlockState) (s' : DSt) : Prop :=
  ((bs = NeedMore \/ (bs = BlockDone /\ f <> Z_NO_FLUSH /\ f <> Z_FINISH)) /\ RK s s')
  \/ (f = Z_FINISH /\ (bs = FinishStarted \/ bs = FinishDone) /\ RK0 s s').

Lemma fn_of_loop_tail : forall f s o s1 bs s',
  RK s s1 -> (forall b, o = Some b -> b = NeedMore) -> (f = Z_NO_FLUSH -> o <> None) ->
  (forall e i, o = None -> ds_tail f e i s1 = (bs, s') -> True) ->
  forall e i,
  (match o with Some b => (b, s1) | None => ds_tail f e i s1 end) = (bs, s') -> FnSpec f s bs s'.
Proof.
  intros f s o s1 bs s' R Hs Hn _ e i E. destruct o as [b|].
  - injection E as <- <-. left. split; [left; exact (Hs b eq_refl) | exact R].
  - destruct (Z.eqb_spec f Z_FINISH) as [->|N4].
    + right. split; [reflexivity|].
      destruct (ds_tail_rk _ _ _ _ _ _ E) as (_ & Hf). split; [exact (Hf eq_refl)|].
      exact (rk0_trans _ _ _ (rk0_of _ _ R) (ds_tail_fin _ _ _ _ _ E)).
    + destruct (ds_tail_rk _ _ _ _ _ _ E) as (Hn4 & _). left.
      assert (N0 : f <> Z_NO_FLUSH) by (intros E0; exact (Hn E0 eq_refl)).
      destruct (Hn4 N4) as [(R2 & ->) | (R2 & ->)].
      * split; [right; split; [reflexivity | split; [exact N0 | exact N4]]|]. exact (rk_trans _ _ _ R R2).
      * split; [left; reflexivity | exact (rk_trans _ _ _ R R2)].
Qed.

Lemma deflate_slow_fn : forall f s bs s', deflate_slow f s = (bs, s') -> FnSpec f s bs s'.
Proof.
  intros f s bs s' E. unfold deflate_slow in E.
  destruct (ds_loop (ds_fuel s) f s) as [o s1] eqn:El.
  destruct (ds_loop_nf _ _ _ _ _ El) as (Hs & Hn).
  exact (fn_of_loop_tail f s o s1 bs s' (ds_loop_rk _ _ _ _ _ El) Hs Hn (fun _ _ _ _ => I) true true E).
Qed.

Lemma deflate_fast_fn : forall f s bs s', deflate_fast f s = (bs, s') -> FnSpec f s bs s'.
Proof.
  intros f s bs s' E. unfold deflate_fast in E.
  destruct (df_loop (ds_fuel s) f s) as [o s1] eqn:El.
  destruct (df_loop_nf _ _ _ _ _ El) as (Hs & Hn).
  exact (fn_of_loop_tail f s o s1 bs s' (df_loop_rk _ _ _ _ _ El) Hs Hn (fun _ _ _ _ => I) false true E).
Qed.

Lemma deflate_rle_fn : forall f s bs s', deflate_rle f s = (bs, s') -> FnSpec f s bs s'.
Proof.
  intros f s bs s' E. unfold deflate_rle in E.
  destruct (dr_loop (ds_fuel s) f s) as [o s1] eqn:El.
  destruct (dr_loop_nf _ _ _ _ _ El) as (Hs & Hn).
  exact (fn_of_loop_tail f s o s1 bs s' (dr_loop_rk _ _ _ _ _ El) Hs Hn (fun _ _ _ _ => I) false false E).
Qed.

Lemma deflate_huff_fn : forall f s bs s', deflate_huff f s = (bs, s') -> FnSpec f s bs s'.
Proof.
  intros f s bs s' E. unfold deflate_huff in E.
  destruct (dh_loop (ds_fuel s) f s) as [o s1] eqn:El.
  destruct (dh_loop_nf _ _ _ _ _ El) as (Hs & Hn).
  exact (fn_of_loop_tail f s o s1 bs s' (dh_loop_rk _ _ _ _ _ El) Hs Hn (fun _ _ _ _ => I) false false E).
Qed.

