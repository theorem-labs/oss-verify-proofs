(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn Huff DeflateSpec Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ZReproQ6A ZReproL0E.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require W2Stream.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(** The bookkeeping a huffman block must not touch (the Q6B frame minus
    the output buffer, which the block legitimately extends). *)
Definition zr_blk_frame (q q' : InfSt) : Prop :=
  q_in q' = q_in q /\ q_out q' = q_out q /\ q_ret q' = q_ret q
  /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
  /\ h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
  /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))
  /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
  /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q))
  /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
  /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q)).

(** The shared exit shape: from dispatch state [q], the block ends at
    [q'] agreeing with [decode_symbols ll dl] on stream [s0] (the
    dec-side entry stream for THIS leg) and [resolve_lz] on the entry
    output slice.  v4: the agreement arm returns the reader alignment
    and the compositional budget at [q'], appended last. *)
Definition zr_huff_exit (c : InfCtx) (q : InfSt)
           (ll dl : list nat) (s0 : list bool) : Prop :=
  (exists k q' syms r3,
      inf_iter k c q = Some q'
      /\ decode_symbols ll dl s0 = Some (syms, r3)
      /\ br_stream (q_br q') = r3
      /\ br_wf (q_br q')
      /\ resolve_lz syms (ob_slice (q_ob q) 0 (o_put (q_ob q)))
         = Some (ob_slice (q_ob q') 0 (o_put (q_ob q')))
      /\ o_put (q_ob q') + o_left (q_ob q')
         = o_put (q_ob q) + o_left (q_ob q)
      /\ 0 <= o_put (q_ob q')
      /\ 0 <= o_left (q_ob q')
      /\ h_mode (s_hdr (q_st q')) = M_TYPE
      /\ h_last (s_hdr (q_st q')) = h_last (s_hdr (q_st q))
      /\ zr_blk_frame q q'
      /\ W2Stream.br_haligned (q_br q')
      /\ br_have (q_br q') + br_bits (q_br q') / 8 <= 4294967290)
  \/ (exists k q',
      inf_iter k c q = Some q'
      /\ h_mode (s_hdr (q_st q')) = M_BAD)
  \/ (exists n s,
      inf_loop n c q = Some s
      /\ match s with
         | InfLeave q2 => q_ret q2 = q_ret q
         | InfCont _ => False
         | InfRet _ _ => False
         | InfDead _ => False
         | InfFuel => True
         end).

(** THE fixed-block residue: from zr_typedo_sound's ty=1 exit shape, the
    block agrees with dec_blk's btype-1 arm ([decode_symbols] at the
    fixed lengths on the post-header stream). *)
Definition ZrHuffFixedLeg : Prop :=
  forall c q,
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
    zr_huff_exit c q fixed_lit_lengths fixed_dist_lengths
                 (br_stream (q_br q)).

(** THE dynamic-block residue: from ty=2's M_TABLE, the header build
    agrees with [decode_dynamic_tables] and the chain with
    [decode_symbols] at the decoded lengths — dec_blk's btype-2 arm. *)
Definition ZrHuffDynLeg : Prop :=
  forall c q,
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
    (exists lit dst r3,
        decode_dynamic_tables (br_stream (q_br q)) = Some (lit, dst, r3)
        /\ zr_huff_exit c q lit dst r3)
    \/ (exists k q',
        inf_iter k c q = Some q'
        /\ h_mode (s_hdr (q_st q')) = M_BAD)
    \/ (exists n s,
        inf_loop n c q = Some s
        /\ match s with
           | InfLeave q2 => q_ret q2 = q_ret q
           | InfCont _ => False
           | InfRet _ _ => False
           | InfDead _ => False
           | InfFuel => True
           end).
