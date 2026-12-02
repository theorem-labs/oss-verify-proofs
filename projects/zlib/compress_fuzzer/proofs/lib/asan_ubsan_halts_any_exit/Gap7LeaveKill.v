(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn Huff DeflateSpec Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ZReproQ6A ZReproL0E.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import Q6HuffResidue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import Gap7Strict.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require W2Stream.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(** ** K1 — the needbits starve atom (PROPOSED).

    The NBLeave twin of ZReproQ6A.inf_nb_ok: a starved pull certifies
    the stream is SHORT (fewer than [n] bits), is a stream no-op, and
    leaves the byte counter empty.  Consumed contrapositively at every
    leave site: declarative success on the entry stream bounds the
    stream length from below, so the machine cannot starve before the
    decoder is done.  [n <= 32] as in inf_nb_ok (NEEDBITS's C ceiling). *)
Definition ZrNbStarveShort_STMT : Prop :=
  forall n b b',
    br_wf b -> 0 <= n <= 32 ->
    inf_nb n b = NBLeave b' ->
    (length (br_stream b) < Z.to_nat n)%nat
    /\ br_stream b' = br_stream b
    /\ br_have b' = 0.

Definition ZrHuffFixedLegSelGood_STMT : Prop :=
  forall c q syms r3 out,
    zr_cflush_ok c ->
    br_wf (q_br q) ->
    W2Stream.br_haligned (q_br q) ->
    br_have (q_br q) + br_bits (q_br q) / 8 <= 4294967290 ->
    0 <= o_put (q_ob q) ->
    0 <= o_left (q_ob q) ->
    q_out q = o_put (q_ob q) + o_left (q_ob q) ->
    q_out q <= 4294967295 ->
    w_whave (s_win (q_st q)) = 0 ->
    t_sane (s_tab (q_st q)) <> 0 ->
    h_mode (s_hdr (q_st q)) = M_LEN_ ->
    t_lencode (s_tab (q_st q)) = TRlenfix ->
    t_lenbits (s_tab (q_st q)) = 9 ->
    t_distcode (s_tab (q_st q)) = TRdistfix ->
    t_distbits (s_tab (q_st q)) = 5 ->
    decode_symbols fixed_lit_lengths fixed_dist_lengths
      (br_stream (q_br q)) = Some (syms, r3) ->
    resolve_lz syms (ob_slice (q_ob q) 0 (o_put (q_ob q))) = Some out ->
    zlen out <= q_out q ->
    exists k q',
      inf_iter k c q = Some q'
      /\ br_stream (q_br q') = r3
      /\ br_wf (q_br q')
      /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = out
      /\ o_put (q_ob q') + o_left (q_ob q')
         = o_put (q_ob q) + o_left (q_ob q)
      /\ 0 <= o_put (q_ob q')
      /\ 0 <= o_left (q_ob q')
      /\ h_mode (s_hdr (q_st q')) = M_TYPE
      /\ h_last (s_hdr (q_st q')) = h_last (s_hdr (q_st q))
      /\ zr_blk_frame q q'
      /\ W2Stream.br_haligned (q_br q')
      /\ br_have (q_br q') + br_bits (q_br q') / 8 <= 4294967290.

Definition ZrHuffDynLegSelGood_STMT : Prop :=
  forall c q (lit dst : list nat) (r3 : list bool) syms r4 out,
    zr_cflush_ok c ->
    br_wf (q_br q) ->
    W2Stream.br_haligned (q_br q) ->
    br_have (q_br q) + br_bits (q_br q) / 8 <= 4294967290 ->
    0 <= o_put (q_ob q) ->
    0 <= o_left (q_ob q) ->
    q_out q = o_put (q_ob q) + o_left (q_ob q) ->
    q_out q <= 4294967295 ->
    w_whave (s_win (q_st q)) = 0 ->
    t_sane (s_tab (q_st q)) <> 0 ->
    q_ret q = 0 ->
    h_mode (s_hdr (q_st q)) = M_TABLE ->
    decode_dynamic_tables_strict (br_stream (q_br q))
      = Some (lit, dst, r3) ->
    (exists cw, code_for lit 15%nat 256%nat = Some cw) ->
    decode_symbols lit dst r3 = Some (syms, r4) ->
    resolve_lz syms (ob_slice (q_ob q) 0 (o_put (q_ob q))) = Some out ->
    zlen out <= q_out q ->
    exists k q',
      inf_iter k c q = Some q'
      /\ br_stream (q_br q') = r4
      /\ br_wf (q_br q')
      /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = out
      /\ o_put (q_ob q') + o_left (q_ob q')
         = o_put (q_ob q) + o_left (q_ob q)
      /\ 0 <= o_put (q_ob q')
      /\ 0 <= o_left (q_ob q')
      /\ h_mode (s_hdr (q_st q')) = M_TYPE
      /\ h_last (s_hdr (q_st q')) = h_last (s_hdr (q_st q))
      /\ zr_blk_frame q q'
      /\ W2Stream.br_haligned (q_br q')
      /\ br_have (q_br q') + br_bits (q_br q') / 8 <= 4294967290.

(** ** K4 — loop preemption (PROPOSED; completes the compose/uniq pair).

    An all-Cont crossing forces any inf_loop event PAST it and
    decomposes the event through it (converse direction of
    Q6AsmSupport.zr_iterloop_compose).  With this, a residual
    disjunctive supply's third arm is ABSORBED at the block step — its
    witness transports to the next block's entry, where the fuel
    induction's shorter stream takes over — rather than refuted (which
    the FINDING above shows impossible). *)
Definition ZrLoopPreempt_STMT : Prop :=
  forall k c q q',
    inf_iter k c q = Some q' ->
    (forall n, (n <= k)%nat -> inf_loop n c q = None)
    /\ (forall n s, inf_loop n c q = Some s ->
          (k < n)%nat /\ inf_loop (n - k) c q' = Some s).

(** ** K5 — stored dispatch leave-kill (the bare form is refuted; it holds under the block's own stored-header success, below).

    Gap7Sib.zr_stored_sound_plus's first arm is a BARE starvation leave
    (no refutable content).  Under the block's own stored-header
    success it is dead: the aligned 32-bit read cannot starve (K1's
    contrapositive through br_bytebits), and no other inf_STORED arm
    leaves.  Spelled at the dispatch's single-step altitude so the
    block step consumes it right where the sound_plus disjunction
    lands. *)
Definition ZrStoredNoLeave_STMT : Prop :=
  forall c q,
    n_flush c <> Z_TREES ->
    br_wf (q_br q) ->
    decode_stored (br_stream (q_br q)) <> None ->
    forall q2, inf_STORED c q <> InfLeave q2.
