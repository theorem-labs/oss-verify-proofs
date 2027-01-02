(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DSt5L0 — J2-M4 at level 0, L5 (S5 side): what S5's deflate_stored keeps for [em_core_b0].

    [q5 s0 s]: [s] agrees with [s0] on every field em_core reads that level 0 never writes ([tv]: level, strategy,
    lit_bufsize, sym_end, sym_next, opt_len, static_len, the trees, the queue buffer's length, data_type), every byte
    of the queue buffer is a byte ([pbb]), and bi_buf is 16 bits.  Each S5 piece of
      [ubsan_halts.Z.DeflateBlk.deflate_stored] keeps [q5];
    the one that copies from the window ([tr_stored_block] with a source) needs the copied window bytes to be bytes.

    pc-inflate,            (J2-M4 level 0). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4
  ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.BrFlushBlock Core.Bridge.DEmit.DTrStored.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  The invariant                                                         *)
(* ------------------------------------------------------------------------- *)

Definition tv (s : ubsan_halts.Z.DeflateState.deflate_state) :=
  (ubsan_halts.Z.DeflateState.ds_level s, ubsan_halts.Z.DeflateState.ds_strategy s,
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s, ubsan_halts.Z.DeflateState.ds_sym_end s,
    ubsan_halts.Z.DeflateState.ds_sym_next s, ubsan_halts.Z.DeflateState.ds_opt_len s,
   ubsan_halts.Z.DeflateState.ds_static_len s, arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s),
     ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm s),
   (ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc s, ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl s,
     ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc s, ubsan_halts.Z.DeflateState.ds_dyn_dtree_dl s,
    ubsan_halts.Z.DeflateState.ds_bl_tree_fc s, ubsan_halts.Z.DeflateState.ds_bl_tree_dl s,
      ubsan_halts.Z.DeflateState.ds_bl_count s, ubsan_halts.Z.DeflateState.ds_heap s,
      ubsan_halts.Z.DeflateState.ds_depth s)).

Definition pbb (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop :=
  forall i, 0 <= i < arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) -> 0 <= arr_get
    (ubsan_halts.Z.DeflateState.ds_pending_buf s) i < 256.

Definition q5 (s0 s : ubsan_halts.Z.DeflateState.deflate_state) : Prop :=
  tv s = tv s0 /\ pbb s /\ 0 <= ubsan_halts.Z.DeflateState.ds_bi_buf s < 2 ^ 16.

Lemma q5_eq : forall s0 s s', q5 s0 s ->
  tv s' = tv s -> ubsan_halts.Z.DeflateState.ds_pending_buf s' = ubsan_halts.Z.DeflateState.ds_pending_buf s ->
    ubsan_halts.Z.DeflateState.ds_bi_buf s' = ubsan_halts.Z.DeflateState.ds_bi_buf s -> q5 s0 s'.
Proof.
  intros s0 s s' (T & P & B) E1 E2 E3. split; [rewrite E1; exact T|]. unfold pbb. rewrite E2, E3.
  split; [exact P | exact B].
Qed.

Ltac q5_frame H := eapply q5_eq; [exact H | reflexivity | reflexivity | reflexivity].

(* ------------------------------------------------------------------------- *)
(* 2.  The queue writers                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma tv_bw6 : forall s x, arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf x) = arr_len
  (ubsan_halts.Z.DeflateState.ds_pending_buf s) ->
  ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm x) =
    ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm s) -> tv (bw6 s x) = tv s.
Proof.
  intros s x E1 E2. unfold tv, bw6.
  autorewrite with s5f_strm s5f_pending_out s5f_pending s5f_bi_valid s5f_bi_buf s5f_pending_buf.
  rewrite E1, E2. reflexivity.
Qed.

Lemma q5_fp : forall s0 s, q5 s0 s -> q5 s0 (ubsan_halts.Z.DeflateLz.flush_pending s).
Proof.
  intros s0 s (T & P & B). split; [|split; [exact (flush_pending_pbb s P) | exact (flush_pending_bib s B)]].
  destruct (flush_pending_strm_in s) as (_ & _ & _ & _ & _ & S6).
  rewrite (flush_pending_shape s), tv_bw6; [exact T | apply flush_pending_pb_len | exact S6].
Qed.

Lemma tv_set4 : forall s pb p bb bv, arr_len pb = arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) -> tv (set4 s pb
  p bb bv) = tv s.
Proof.
  intros s pb p bb bv E. unfold tv, set4. s5bw. rewrite E. reflexivity.
Qed.

Lemma pbb_put_byte : forall s c, pbb s -> pbb (ubsan_halts.Z.DeflateState.put_byte s c).
Proof.
  intros s c H. unfold pbb, ubsan_halts.Z.DeflateState.put_byte. cbv zeta. s5bw. rewrite arr_len_set.
  intros i Hi. rewrite arr_get_set.
  destruct ((ubsan_halts.Z.DeflateState.ds_pending s =? i) && arr_inb (ubsan_halts.Z.DeflateState.ds_pending_buf s)
    (ubsan_halts.Z.DeflateState.ds_pending s));
    [apply wrap8_range | exact (H i Hi)].
Qed.

Lemma pbb_put_short : forall s w, pbb s -> pbb (ubsan_halts.Z.Trees.put_short s w).
Proof. intros s w H. unfold ubsan_halts.Z.Trees.put_short. cbv zeta. apply pbb_put_byte, pbb_put_byte, H. Qed.

Lemma pbb_send_bits : forall s v l, pbb s -> pbb (ubsan_halts.Z.Trees.send_bits s v l).
Proof.
  intros s v l H. unfold ubsan_halts.Z.Trees.send_bits. cbv zeta.
  destruct (ubsan_halts.Z.DeflateState.Buf_size - l <? ubsan_halts.Z.DeflateState.ds_bi_valid s).
  - unfold pbb. s5bw. apply pbb_put_short. unfold pbb. s5bw. exact H.
  - unfold pbb. s5bw. exact H.
Qed.

Lemma pbb_bi_windup : forall s, pbb s -> pbb (ubsan_halts.Z.Trees.bi_windup s).
Proof.
  intros s H. unfold ubsan_halts.Z.Trees.bi_windup. cbv zeta.
  destruct (8 <? ubsan_halts.Z.DeflateState.ds_bi_valid s); [|destruct (0 <? ubsan_halts.Z.DeflateState.ds_bi_valid s)].
  - unfold pbb. s5bw. apply pbb_put_short, H.
  - unfold pbb. s5bw. apply pbb_put_byte, H.
  - unfold pbb. s5bw. exact H.
Qed.

Lemma bib_put_byte : forall s c, ubsan_halts.Z.DeflateState.ds_bi_buf (ubsan_halts.Z.DeflateState.put_byte s c) =
  ubsan_halts.Z.DeflateState.ds_bi_buf s.
Proof. intros s c. unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta. s5bw. reflexivity. Qed.

Lemma bib_put_short : forall s w, ubsan_halts.Z.DeflateState.ds_bi_buf (ubsan_halts.Z.Trees.put_short s w) =
  ubsan_halts.Z.DeflateState.ds_bi_buf s.
Proof. intros s w. unfold ubsan_halts.Z.Trees.put_short. cbv zeta. rewrite !bib_put_byte. reflexivity. Qed.

Lemma bib_bi_windup : forall s, ubsan_halts.Z.DeflateState.ds_bi_buf (ubsan_halts.Z.Trees.bi_windup s) = 0.
Proof.
  intros s. unfold ubsan_halts.Z.Trees.bi_windup. cbv zeta.
  destruct (8 <? ubsan_halts.Z.DeflateState.ds_bi_valid s); [|destruct (0 <? ubsan_halts.Z.DeflateState.ds_bi_valid s)];
    s5bw; reflexivity.
Qed.

(* The window through the bit writers, one writer at a time (unfolding them all at once and zeta-reducing copies the
   state once per use, which grows exponentially). *)
Lemma win_put_byte : forall s c, ubsan_halts.Z.DeflateState.ds_window (ubsan_halts.Z.DeflateState.put_byte s c) =
  ubsan_halts.Z.DeflateState.ds_window s.
Proof. intros s c. reflexivity. Qed.

Lemma win_put_short : forall s w, ubsan_halts.Z.DeflateState.ds_window (ubsan_halts.Z.Trees.put_short s w) =
  ubsan_halts.Z.DeflateState.ds_window s.
Proof. intros s w. unfold ubsan_halts.Z.Trees.put_short. cbv zeta. rewrite !win_put_byte. reflexivity. Qed.

Lemma win_send_bits : forall s v l, ubsan_halts.Z.DeflateState.ds_window (ubsan_halts.Z.Trees.send_bits s v l) =
  ubsan_halts.Z.DeflateState.ds_window s.
Proof.
  intros s v l. unfold ubsan_halts.Z.Trees.send_bits. cbv zeta.
  destruct (ubsan_halts.Z.DeflateState.Buf_size - l <? ubsan_halts.Z.DeflateState.ds_bi_valid s); [|reflexivity].
  autorewrite with s5f_bi_valid s5f_bi_buf. rewrite win_put_short. reflexivity.
Qed.

Lemma win_bi_windup : forall s, ubsan_halts.Z.DeflateState.ds_window (ubsan_halts.Z.Trees.bi_windup s) =
  ubsan_halts.Z.DeflateState.ds_window s.
Proof.
  intros s. unfold ubsan_halts.Z.Trees.bi_windup. cbv zeta.
  destruct (8 <? ubsan_halts.Z.DeflateState.ds_bi_valid s); [|destruct (0 <? ubsan_halts.Z.DeflateState.ds_bi_valid s)];
    autorewrite with s5f_bi_valid s5f_bi_buf; rewrite ?win_put_short, ?win_put_byte; reflexivity.
Qed.

Lemma q5_tsb : forall s0 s buf len last, q5 s0 s -> 0 <= len ->
  (forall off, buf = Some off -> forall j, off <= j < off + len -> 0 <= arr_get (ubsan_halts.Z.DeflateState.ds_window s)
    j < 256) ->
  q5 s0 (ubsan_halts.Z.Trees.tr_stored_block s buf len last).
Proof.
  intros s0 s buf len last (T & P & B) Hl Hw.
  pose proof (bw4_tr_stored_block s buf len last Hl) as (E & L & _).
  split; [rewrite E, tv_set4; [exact T | exact L]|]. split.
  - rewrite tsb_unfold. cbv zeta.
    match goal with |- pbb (ubsan_halts.Z.DeflateState.set_pending (tsb_copy ?x buf len) _) => set (s4 := x) end.
    assert (P4 : pbb s4) by (unfold s4; apply pbb_put_short, pbb_put_short, pbb_bi_windup, pbb_send_bits, P).
    assert (W4 : ubsan_halts.Z.DeflateState.ds_window s4 = ubsan_halts.Z.DeflateState.ds_window s).
    { unfold s4. rewrite !win_put_short, win_bi_windup, win_send_bits. reflexivity. }
    clearbody s4. unfold pbb, tsb_copy. s5bw.
    destruct (negb (len =? 0)); [destruct buf as [off|]|]; s5bw; try exact P4.
    rewrite arr_len_blit. intros i Hi. rewrite arr_get_blit.
    destruct ((ubsan_halts.Z.DeflateState.ds_pending s4 <=? i) && (i <? ubsan_halts.Z.DeflateState.ds_pending s4 + Z.max
      0 len) && arr_inb (ubsan_halts.Z.DeflateState.ds_pending_buf s4) i)
      eqn:C; [|exact (P4 i Hi)].
    apply andb_true_iff in C as [C _]. apply andb_true_iff in C as [C1 C2].
    apply Z.leb_le in C1. apply Z.ltb_lt in C2. rewrite W4. apply (Hw off eq_refl). lia.
  - rewrite tsb_unfold. cbv zeta. unfold tsb_copy. s5bw.
    destruct (negb (len =? 0)); [destruct buf|]; s5bw; rewrite !bib_put_short, bib_bi_windup; lia.
Qed.

Lemma q5_patch : forall s0 s len, q5 s0 s -> q5 s0
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflStored2.sb_patch s len).
Proof.
  intros s0 s len (T & P & B). unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflStored2.sb_patch. cbv zeta.
  split; [|split].
  - rewrite <- T. unfold tv. s5bw. rewrite !arr_len_set. reflexivity.
  - unfold pbb. s5bw. rewrite !arr_len_set. intros i Hi. rewrite !arr_get_set.
    repeat match goal with |- 0 <= (if ?c then _ else _) < 256 => destruct c; [apply wrap8_range|] end.
    exact (P i Hi).
  - s5bw. exact B.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The stream and window pieces                                          *)
(* ------------------------------------------------------------------------- *)

Lemma q5_lcopy : forall s0 s k, q5 s0 s -> q5 s0
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflStored4.st_lcopy s k).
Proof. intros s0 s k H. q5_frame H. Qed.

Lemma read_buf_frame : forall s d n,
  tv (fst (ubsan_halts.Z.DeflateLz.read_buf s d n)) = tv s /\ ubsan_halts.Z.DeflateState.ds_pending_buf (fst
    (ubsan_halts.Z.DeflateLz.read_buf s d n)) = ubsan_halts.Z.DeflateState.ds_pending_buf s
  /\ ubsan_halts.Z.DeflateState.ds_bi_buf (fst (ubsan_halts.Z.DeflateLz.read_buf s d n)) =
    ubsan_halts.Z.DeflateState.ds_bi_buf s.
Proof.
  intros s d n. unfold ubsan_halts.Z.DeflateLz.read_buf. cbv zeta.
  destruct (Z.eqb _ 0); [repeat split|].
  destruct d; repeat match goal with |- context [if ?c then _ else _] => destruct c end; repeat split.
Qed.

Lemma q5_read_buf : forall s0 s d n, q5 s0 s -> q5 s0 (fst (ubsan_halts.Z.DeflateLz.read_buf s d n)).
Proof.
  intros s0 s d n H. destruct (read_buf_frame s d n) as (E1 & E2 & E3). exact (q5_eq _ _ _ H E1 E2 E3).
Qed.

Lemma q5_rdo : forall s0 s n, q5 s0 s -> q5 s0 (ubsan_halts.Z.RefDeflStored6.st_rdo s n).
Proof.
  intros s0 s n H. unfold ubsan_halts.Z.RefDeflStored6.st_rdo. destruct (negb (n =? 0)); [|exact H].
  pose proof (q5_read_buf s0 s ubsan_halts.Z.DeflateLz.RB_next_out n H) as H1.
  destruct (ubsan_halts.Z.DeflateLz.read_buf s ubsan_halts.Z.DeflateLz.RB_next_out n) as [x y]. cbn [fst] in H1.
    q5_frame H1.
Qed.

(* The window pieces are let-towers over the state; [cbv zeta] would copy the state once per use.  They are walked
   from the outside in with one lemma per setter, [apply] exposing one let at a time. *)
Lemma q5_if : forall s0 (b : bool) x y, q5 s0 x -> q5 s0 y -> q5 s0 (if b then x else y).
Proof. intros s0 b x y Hx Hy. destruct b; assumption. Qed.

Lemma q5_fst_if : forall s0 (b : bool) (p q : ubsan_halts.Z.DeflateState.deflate_state * Z),
  q5 s0 (fst p) -> q5 s0 (fst q) -> q5 s0 (fst (if b then p else q)).
Proof. intros s0 b p q Hp Hq. destruct b; assumption. Qed.

Lemma q5_fst_pair : forall s0 x (h : Z), q5 s0 x -> q5 s0 (fst (x, h)).
Proof. intros s0 x h H. exact H. Qed.

Lemma q5_set_window : forall s0 s v, q5 s0 s -> q5 s0 (ubsan_halts.Z.DeflateState.set_window s v).
Proof. intros s0 s v H. q5_frame H. Qed.
Lemma q5_set_strstart : forall s0 s v, q5 s0 s -> q5 s0 (ubsan_halts.Z.DeflateState.set_strstart s v).
Proof. intros s0 s v H. q5_frame H. Qed.
Lemma q5_set_insert : forall s0 s v, q5 s0 s -> q5 s0 (ubsan_halts.Z.DeflateState.set_insert s v).
Proof. intros s0 s v H. q5_frame H. Qed.
Lemma q5_set_block_start : forall s0 s v, q5 s0 s -> q5 s0 (ubsan_halts.Z.DeflateState.set_block_start s v).
Proof. intros s0 s v H. q5_frame H. Qed.
Lemma q5_set_matches : forall s0 s v, q5 s0 s -> q5 s0 (ubsan_halts.Z.DeflateState.set_matches s v).
Proof. intros s0 s v H. q5_frame H. Qed.
Lemma q5_set_high_water : forall s0 s v, q5 s0 s -> q5 s0 (ubsan_halts.Z.DeflateState.set_high_water s v).
Proof. intros s0 s v H. q5_frame H. Qed.

Ltac q5_walk H :=
  repeat first
    [ exact H | apply q5_fst_pair | apply q5_fst_if | apply q5_if | apply q5_set_insert | apply q5_set_strstart
    | apply q5_set_window | apply q5_set_matches | apply q5_set_block_start | apply q5_set_high_water ].

Lemma q5_wupd : forall s0 s used, q5 s0 s -> q5 s0 (ubsan_halts.Z.RefDeflStored6.st_wupd s used).
Proof. intros s0 s used H. unfold ubsan_halts.Z.RefDeflStored6.st_wupd. q5_walk H. Qed.

Lemma q5_hw : forall s0 s, q5 s0 s -> q5 s0 (ubsan_halts.Z.RefDeflStored5.hw_st s).
Proof. intros s0 s H. unfold ubsan_halts.Z.RefDeflStored5.hw_st. q5_walk H. Qed.

Lemma q5_slide3 : forall s0 s h, q5 s0 s -> q5 s0 (fst (ubsan_halts.Z.RefDeflStored6.st_slide3 s h)).
Proof. intros s0 s h H. unfold ubsan_halts.Z.RefDeflStored6.st_slide3. q5_walk H. Qed.

Lemma q5_fillw : forall s0 s h, q5 s0 s -> q5 s0 (ubsan_halts.Z.RefDeflStored6.st_fillw s h).
Proof.
  intros s0 s h H. unfold ubsan_halts.Z.RefDeflStored6.st_fillw. destruct (negb (h =? 0)); [|exact H].
  pose proof (q5_read_buf s0 s (ubsan_halts.Z.DeflateLz.RB_window (ubsan_halts.Z.DeflateState.ds_strstart s)) h H) as
    H1.
  destruct (ubsan_halts.Z.DeflateLz.read_buf s (ubsan_halts.Z.DeflateLz.RB_window
    (ubsan_halts.Z.DeflateState.ds_strstart s)) h) as [x y]. cbn [fst] in H1. q5_walk H1.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The loop and the last block                                           *)
(* ------------------------------------------------------------------------- *)

Lemma q5_body : forall s0 s flush mb, q5 s0 s -> q5 s0 (fst (fst (ubsan_halts.Z.DeflateBlk.deflate_stored_body s flush
  mb))).
Proof.
  intros s0 s flush mb H. rewrite ubsan_halts.Z.RefDeflStored6.deflate_stored_body_eq.
  destruct (_ <? _); [exact H|]. destruct
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflStored2.sb_brk s flush mb); [exact
    H|]. cbv zeta.
  assert (H3 : q5 s0 (ubsan_halts.Z.RefDeflStored6.st_emit1 s flush)).
  { unfold ubsan_halts.Z.RefDeflStored6.st_emit1. apply q5_fp, q5_patch, q5_tsb; [exact H | lia | intros off E;
    discriminate E]. }
  unfold ubsan_halts.Z.RefDeflStored6.st_copy. destruct (negb
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflStored2.sb_left s =? 0)); cbn [fst
    snd].
  - apply q5_rdo, q5_lcopy, H3.
  - apply q5_rdo, H3.
Qed.

Lemma q5_loop : forall f s0 s flush mb, q5 s0 s -> q5 s0 (fst (ubsan_halts.Z.DeflateBlk.deflate_stored_loop f s flush
  mb)).
Proof.
  induction f as [|f IH]; intros s0 s flush mb H; [exact H|].
  rewrite ubsan_halts.Z.RefDeflStored6.sloop_S. pose proof (q5_body s0 s flush mb H) as H1.
  destruct (ubsan_halts.Z.DeflateBlk.deflate_stored_body s flush mb) as [[s1 last] broke]. cbn [fst] in H1.
  destruct broke; [exact H1|]. destruct (last =? 0); [exact (IH _ _ _ _ H1) | exact H1].
Qed.

(* J2-M6: [t_have] is [65536 - h], h = 5 or 6 header bytes; any non-negative value [hv] here *)
Lemma q5_final : forall s0 s flush hv, q5 s0 s -> ubsan_halts.Z.RefDeflStored5.t_have s = hv -> 0 <= hv ->
  0 <= ubsan_halts.Z.DeflateState.ds_block_start s <= ubsan_halts.Z.DeflateState.ds_strstart s ->
    ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s < 2 ^ 32 ->
  (forall j, ubsan_halts.Z.DeflateState.ds_block_start s <= j < ubsan_halts.Z.DeflateState.ds_strstart s -> 0 <= arr_get
    (ubsan_halts.Z.DeflateState.ds_window s) j < 256) ->
  q5 s0 (fst (ubsan_halts.Z.RefDeflStored6.st_final s flush)).
Proof.
  intros s0 s flush hv H Eh Hhv Hbs Hlt Hw. unfold ubsan_halts.Z.RefDeflStored6.st_final. cbv zeta. rewrite Eh.
  rewrite (wrap32_id (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s)) by lia.
  match goal with |- context [if ?c then _ else (s, ubsan_halts.Z.DeflateLz.need_more)] => destruct c end; [|exact H].
  cbn [fst]. apply q5_fp.
  assert (HL : 0 <= ubsan_halts.Z.DeflateBlk.MIN (ubsan_halts.Z.DeflateState.ds_strstart s -
    ubsan_halts.Z.DeflateState.ds_block_start s) hv
               <= ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s).
  { unfold ubsan_halts.Z.DeflateBlk.MIN. destruct (Z.ltb_spec hv (ubsan_halts.Z.DeflateState.ds_strstart s -
    ubsan_halts.Z.DeflateState.ds_block_start s)); lia. }
  revert HL. generalize (ubsan_halts.Z.DeflateBlk.MIN (ubsan_halts.Z.DeflateState.ds_strstart s -
    ubsan_halts.Z.DeflateState.ds_block_start s) hv) as len. intros len HL.
  apply q5_set_block_start. apply q5_tsb; [exact H | lia |].
  intros off E j Hj. injection E as <-. apply Hw. lia.
Qed.
