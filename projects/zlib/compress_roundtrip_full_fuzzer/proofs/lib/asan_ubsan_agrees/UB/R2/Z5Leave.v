(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.Z5Leave — the leave reads no dead field (pc-inflate,           ; Z1's 5c)

    [DDb]: two session states equal outside back / was and their mode's dead fields (the saved hold / bits kept).
    [ZRm]: two call results equal outside msg.
    - [leave_vary]: the leave of a state with its five dead fields set ([sdead]) and the call's msg set is the leave of
      the plain state, with the same five fields set in its state; the window asked and the result outside msg are the
      same. The state stays abstract, so the leave's conditions read the same fields on both sides.
    - [base_vary]: after RESTORE, two [DDm]-related loop ends are one base state with two settings of the five fields
      and of msg; the kept ones agree.
    - [leave_rel] / [den_rel]: the two leaves ask the same window and give [DDb] / [ZRm]-related results. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead2.
Import ListNotations.
Local Open Scope Z_scope.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition DDb (s1 s2 : inflate_state) : Prop :=
  dsD (dead (is_mode s1)) s1 = dsD (dead (is_mode s1)) s2 /\ is_hold s1 = is_hold s2 /\ is_bits s1 = is_bits s2.

Definition zsm (z : zstrm) : zstrm := mkZS (zs_total_in z) (zs_total_out z) (zs_adler z) (zs_data_type z) 0.

Definition ZRm (z1 z2 : ZRet) : Prop :=
  zr_consumed z1 = zr_consumed z2 /\ zr_output z1 = zr_output z2 /\ zr_rc z1 = zr_rc z2
  /\ zsm (zr_strm z1) = zsm (zr_strm z2).

Definition OUT (p1 p2 : inflate_state * ZRet) : Prop := DDb (fst p1) (fst p2) /\ ZRm (snd p1) (snd p2).

Lemma ZRm_sym : forall z1 z2, ZRm z1 z2 -> ZRm z2 z1.
Proof. intros z1 z2 (A & B & C & D). repeat split; congruence. Qed.
Lemma ZRm_trans : forall z1 z2 z3, ZRm z1 z2 -> ZRm z2 z3 -> ZRm z1 z3.
Proof. intros z1 z2 z3 (A & B & C & D) (A' & B' & C' & D'). repeat split; congruence. Qed.

Lemma dead_cases : forall m, dead m = mL \/ dead m = mLE \/ dead m = mLO \/ dead m = mNONE \/ dead m = mALL.
Proof.
  intros m. unfold dead.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
  first [ left; reflexivity | right; left; reflexivity | right; right; left; reflexivity
        | right; right; right; left; reflexivity | right; right; right; right; reflexivity ].
Qed.

(** Split the conditions of an unfolded leave, reducing after each split. *)
End RtBudS.
Ltac split_conds :=
  repeat (match goal with
          | |- context [if ?b then _ else _] => destruct b
          | |- context [match ?o with Some _ => _ | None => _ end] => destruct o
          end; cbv beta iota).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition sdead (s : inflate_state) (L O E B W : Z) : inflate_state :=
  iset_was (iset_back (iset_extra (iset_offset (iset_length s L) O) E) B) W.

(** Reduce projections of record updates lazily (cbn), leaving the updates themselves folded: wred0's full expansion
    of every update into a 36-field record made the leave's terms too big (900 s). *)
End RtBudS.
Ltac pred :=
  cbn [w_s w_c w_r wset_s wset_r wset_c sdead fst snd
       is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk
       iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize
       iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode
       iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work
       iset_codes iset_sane iset_back iset_was iset_self_blk
       ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type
       ic_msg icset_input icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in
       icset_total_out icset_adler icset_data_type icset_msg
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
       irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** [split_conds] with [pred] after each split, so a later condition reads the same field on both sides. Only an
    innermost condition (one with no condition inside it) is split: an outer one still holds a stuck inner [if] that
    reads the two sides' fields differently. *)
End RtBudS.
Ltac split_p :=
  repeat (match goal with
          | |- context [if ?b then _ else _] =>
              match b with context [if _ then _ else _] => fail 1 | _ => destruct b end
          | |- context [match ?o with Some _ => _ | None => _ end] =>
              match o with context [if _ then _ else _] => fail 1 | _ => destruct o end
          end; cbv beta iota; pred).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** The leave's pieces, one at a time (small goals). *)
Check 2000%nat.
Lemma uw_core_sdead : forall s src e c L O E B W, uw_core (sdead s L O E B W) src e c = sdead (uw_core s src e c) L O E B W.
Proof. intros. unfold uw_core, sdead. pred. split_p; reflexivity. Qed.

Check 2001%nat.
Lemma uw_fresh_sdead : forall s b g L O E B W, uw_fresh (sdead s L O E B W) b g = sdead (uw_fresh s b g) L O E B W.
Proof. intros. reflexivity. Qed.

Check 2002%nat.
Lemma leave_tail_sdead : forall fl s c r L O E B W m,
  fst (leave_tail fl (sdead s L O E B W) (icset_msg c m) r) = sdead (fst (leave_tail fl s c r)) L O E B W
  /\ ZRm (snd (leave_tail fl (sdead s L O E B W) (icset_msg c m) r)) (snd (leave_tail fl s c r)).
Proof.
  intros. unfold leave_tail, sdead, zret_of_icall, zstrm_of_icall, ZRm, zsm. pred.
  repeat split; split_p; reflexivity.
Qed.

Check 2003%nat.
Lemma uw_core_mode : forall s src e c, is_mode (uw_core s src e c) = is_mode s.
Proof. intros. unfold uw_core. pred. split_p; reflexivity. Qed.

Lemma leave_tail_mode : forall fl s c r, is_mode (fst (leave_tail fl s c r)) = is_mode s.
Proof. intros. unfold leave_tail. pred. split_p; reflexivity. Qed.

Check 2004%nat.
Lemma leave_vary : forall ans fl s c r L O E B W m,
  snd (inf_leave_p ans fl (mkW (sdead s L O E B W) (icset_msg c m) r)) = snd (inf_leave_p ans fl (mkW s c r))
  /\ fst (fst (inf_leave_p ans fl (mkW (sdead s L O E B W) (icset_msg c m) r)))
     = sdead (fst (fst (inf_leave_p ans fl (mkW s c r)))) L O E B W
  /\ ZRm (snd (fst (inf_leave_p ans fl (mkW (sdead s L O E B W) (icset_msg c m) r))))
         (snd (fst (inf_leave_p ans fl (mkW s c r)))).
Proof.
  intros ans fl s c r L O E B W m. unfold inf_leave_p. cbv zeta.
  set (S := w_s (RESTORE (mkW s c r))). set (C := w_c (RESTORE (mkW s c r))). set (R := w_r (RESTORE (mkW s c r))).
  change (w_s (RESTORE (mkW (sdead s L O E B W) (icset_msg c m) r))) with (sdead S L O E B W).
  change (w_c (RESTORE (mkW (sdead s L O E B W) (icset_msg c m) r))) with (icset_msg C m).
  change (w_r (RESTORE (mkW (sdead s L O E B W) (icset_msg c m) r))) with R.
  change (leave_need fl (sdead S L O E B W) (icset_msg C m) R) with (leave_need fl S C R).
  change (is_window_blk (sdead S L O E B W)) with (is_window_blk S).
  change (ic_outbuf (icset_msg C m)) with (ic_outbuf C). change (ic_next_out (icset_msg C m)) with (ic_next_out C).
  change (ic_avail_out (icset_msg C m)) with (ic_avail_out C). change (is_wbits (sdead S L O E B W)) with (is_wbits S).
  destruct (leave_need fl S C R); [destruct (is_window_blk S) as [b|]; [| destruct ans as [[b g]|]]|];
    cbv beta iota; cbn [fst snd];
    rewrite ?uw_fresh_sdead, ?uw_core_sdead;
    first [ (match goal with |- context [leave_tail fl (sdead ?X L O E B W) (icset_msg C m) R] =>
               destruct (leave_tail_sdead fl X C R L O E B W m) as (T1 & T2) end;
             split; [reflexivity|]; split; [exact T1 | exact T2])
          | (split; [reflexivity|]; split; [reflexivity|];
             unfold ZRm, zsm, zret_of_icall, zstrm_of_icall; cbn; repeat split; reflexivity) ].
Qed.

Check 2005%nat.
Lemma leave_mode : forall ans fl w,
  is_mode (fst (fst (inf_leave_p ans fl w))) = is_mode (w_s w) \/ is_mode (fst (fst (inf_leave_p ans fl w))) = MEM.
Proof.
  intros ans fl w. unfold inf_leave_p. cbv zeta.
  match goal with |- context [leave_need ?F ?S ?C ?R] => destruct (leave_need F S C R) end;
    [match goal with |- context [is_window_blk ?S] => destruct (is_window_blk S) as [b|] end;
     [| destruct ans as [[b g]|]]|];
    cbv beta iota; cbn [fst snd];
    first [ (left; rewrite leave_tail_mode, ?uw_core_mode; reflexivity) | (right; reflexivity) ].
Qed.

Check 2006%nat.
Lemma lv_vary : forall s c r L O E B W m,
  fst (lv_preI (mkW (sdead s L O E B W) (icset_msg c m) r)) = sdead (fst (lv_preI (mkW s c r))) L O E B W
  /\ snd (lv_preI (mkW (sdead s L O E B W) (icset_msg c m) r)) = icset_msg (snd (lv_preI (mkW s c r))) m.
Proof.
  intros s c r L O E B W m. unfold lv_preI, RESTORE, sdead. pred.
  split; split_p; reflexivity.
Qed.

Check 2007%nat.
Lemma leave_restore : forall ans fl w, inf_leave_p ans fl w = inf_leave_p ans fl (RESTORE w).
Proof. intros ans fl w. reflexivity. Qed.

Lemma lv_restore : forall w, lv_preI w = lv_preI (RESTORE w).
Proof. intros w. reflexivity. Qed.

(** The base of a loop end: RESTORE's state with the five fields zeroed, its call with msg zeroed. *)
Definition bst (w : iw) : inflate_state := sdead (w_s (RESTORE w)) 0 0 0 0 0.
Definition bcl (w : iw) : icall := icset_msg (w_c (RESTORE w)) 0.

Lemma base_self : forall w, RESTORE w = mkW (sdead (bst w) (is_length (w_s w)) (is_offset (w_s w)) (is_extra (w_s w))
                                              (is_back (w_s w)) (is_was (w_s w)))
                                       (icset_msg (bcl w) (ic_msg (w_c w))) (w_r (RESTORE w)).
Proof. intros [s c r]. destruct s, c. reflexivity. Qed.

Check 2008%nat.
Lemma base_vary : forall w1 w2, DDm w1 w2 ->
  RESTORE w2 = mkW (sdead (bst w1) (is_length (w_s w2)) (is_offset (w_s w2)) (is_extra (w_s w2))
                     (is_back (w_s w2)) (is_was (w_s w2))) (icset_msg (bcl w1) (ic_msg (w_c w2))) (w_r (RESTORE w1))
  /\ (d_len (dead (is_mode (w_s w1))) = false -> is_length (w_s w1) = is_length (w_s w2))
  /\ (d_off (dead (is_mode (w_s w1))) = false -> is_offset (w_s w1) = is_offset (w_s w2))
  /\ (d_ext (dead (is_mode (w_s w1))) = false -> is_extra (w_s w1) = is_extra (w_s w2)).
Proof.
  intros [s1 c1 r1] [s2 c2 r2] E.
  unfold DDm in E. destruct E as (E1 & E2 & E3). cbn [w_s w_c w_r] in E1, E2, E3 |- *. subst r2.
  destruct (dead_cases (is_mode s1)) as [Hd|[Hd|[Hd|[Hd|Hd]]]]; rewrite Hd in E3 |- *;
  destruct s1, s2, c1, c2; cbv [dsD dcl mL mLE mLO mNONE mALL d_len d_off d_ext] in E2, E3 |- *; wred in E3; wred in E2;
  injection E3; injection E2; intros; subst; pred;
  (split; [unfold RESTORE, bst, bcl, sdead; wred0; reflexivity|]);
  repeat split; first [ (intros _; reflexivity) | (intros X; discriminate X) ].
Qed.

(** [sdead]-variants of one state are [DDb]-related when the kept fields agree. *)
Lemma dsD_sdead : forall d Y L O E B W L' O' E' B' W',
  (d_len d = false -> L = L') -> (d_off d = false -> O = O') -> (d_ext d = false -> E = E') ->
  dsD d (sdead Y L O E B W) = dsD d (sdead Y L' O' E' B' W').
Proof.
  intros [[] [] []] Y L O E B W L' O' E' B' W' HL HO HE; cbn [d_len d_off d_ext] in HL, HO, HE;
  try specialize (HL eq_refl); try specialize (HO eq_refl); try specialize (HE eq_refl); subst; reflexivity.
Qed.

Lemma DDb_sdead : forall Y m0 L O E B W L' O' E' B' W',
  (is_mode Y = m0 \/ is_mode Y = MEM) ->
  (d_len (dead m0) = false -> L = L') -> (d_off (dead m0) = false -> O = O') -> (d_ext (dead m0) = false -> E = E') ->
  DDb (sdead Y L O E B W) (sdead Y L' O' E' B' W').
Proof.
  intros Y m0 L O E B W L' O' E' B' W' M HL HO HE. unfold DDb.
  change (is_mode (sdead Y L O E B W)) with (is_mode Y).
  split; [| split; reflexivity].
  destruct M as [M | M]; rewrite M; [exact (dsD_sdead _ _ _ _ _ _ _ _ _ _ _ _ HL HO HE)|].
  apply dsD_sdead; intros X; discriminate X.
Qed.

Check 2009%nat.
Theorem leave_rel : forall ans fl w1 w2, DDm w1 w2 ->
  snd (inf_leave_p ans fl w1) = snd (inf_leave_p ans fl w2)
  /\ OUT (fst (inf_leave_p ans fl w1)) (fst (inf_leave_p ans fl w2)).
Proof.
  intros ans fl w1 w2 E. destruct (base_vary w1 w2 E) as (B2 & KL & KO & KE).
  rewrite (leave_restore ans fl w1), (leave_restore ans fl w2), (base_self w1), B2.
  destruct (leave_vary ans fl (bst w1) (bcl w1) (w_r (RESTORE w1)) (is_length (w_s w1)) (is_offset (w_s w1))
              (is_extra (w_s w1)) (is_back (w_s w1)) (is_was (w_s w1)) (ic_msg (w_c w1))) as (A1 & S1 & Z1).
  destruct (leave_vary ans fl (bst w1) (bcl w1) (w_r (RESTORE w1)) (is_length (w_s w2)) (is_offset (w_s w2))
              (is_extra (w_s w2)) (is_back (w_s w2)) (is_was (w_s w2)) (ic_msg (w_c w2))) as (A2 & S2 & Z2).
  split; [congruence|]. unfold OUT. rewrite S1, S2. split.
  - apply (DDb_sdead _ (is_mode (w_s w1))); [| exact KL | exact KO | exact KE].
    destruct (leave_mode ans fl (mkW (bst w1) (bcl w1) (w_r (RESTORE w1)))) as [M|M]; [left | right]; exact M.
  - exact (ZRm_trans _ _ _ Z1 (ZRm_sym _ _ Z2)).
Qed.

Check 2010%nat.
Theorem den_rel : forall w1 w2, DDm w1 w2 ->
  OUT (let '(s', c') := lv_preI w1 in (iset_mode s' MEM, zret_of_icall c' Z_MEM_ERROR))
      (let '(s', c') := lv_preI w2 in (iset_mode s' MEM, zret_of_icall c' Z_MEM_ERROR)).
Proof.
  intros w1 w2 E. destruct (base_vary w1 w2 E) as (B2 & _ & _ & _).
  rewrite (lv_restore w1), (lv_restore w2), (base_self w1), B2.
  destruct (lv_vary (bst w1) (bcl w1) (w_r (RESTORE w1)) (is_length (w_s w1)) (is_offset (w_s w1))
              (is_extra (w_s w1)) (is_back (w_s w1)) (is_was (w_s w1)) (ic_msg (w_c w1))) as (S1 & C1).
  destruct (lv_vary (bst w1) (bcl w1) (w_r (RESTORE w1)) (is_length (w_s w2)) (is_offset (w_s w2))
              (is_extra (w_s w2)) (is_back (w_s w2)) (is_was (w_s w2)) (ic_msg (w_c w2))) as (S2 & C2).
  destruct (lv_preI (mkW (sdead (bst w1) (is_length (w_s w1)) (is_offset (w_s w1)) (is_extra (w_s w1))
              (is_back (w_s w1)) (is_was (w_s w1))) (icset_msg (bcl w1) (ic_msg (w_c w1))) (w_r (RESTORE w1))))
    as [sa ca] eqn:Ea.
  destruct (lv_preI (mkW (sdead (bst w1) (is_length (w_s w2)) (is_offset (w_s w2)) (is_extra (w_s w2))
              (is_back (w_s w2)) (is_was (w_s w2))) (icset_msg (bcl w1) (ic_msg (w_c w2))) (w_r (RESTORE w1))))
    as [sb cb] eqn:Eb.
  try rewrite Ea in S1. try rewrite Ea in C1. try rewrite Eb in S2. try rewrite Eb in C2.
  cbn [fst snd] in S1, C1, S2, C2. subst sa ca sb cb.
  (* the base state stays abstract until one destruct; wred0's record expansion here ran past 150 s *)
  unfold OUT. cbn [fst snd].
  match goal with |- context [sdead ?X _ _ _ _ _] => generalize X end. intros X0.
  match goal with |- context [icset_msg ?Y _] => generalize Y end. intros Y0.
  split.
  - unfold DDb. destruct X0. split; [| split]; reflexivity.
  - unfold ZRm. destruct Y0. repeat split; reflexivity.
Qed.

End RtBudS.
