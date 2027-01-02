(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.Risk.MsDefs — the definitions risk item (b) is stated with (group R).

    Kept apart from [RiskIface] so the proof files can import them and
    [RiskIface] can re-export the proofs without a cycle; [RiskIface]
    re-exports every name here (same constants). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtDeflate14.   (* [fb14] *)
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** J2-G2 batch (g-residue,                       /        option A): the [prev] half is constrained only on the
    window slots that a chain can reach, as zlib guarantees, not on every slot.  [WS] is a set of slots
    ([prev] indices): every non-NIL [head] entry has its slot in [WS], and every slot in [WS] holds NIL or a
    position below the bound whose own slot is in [WS].  So every walk from [head] stays below the bound, while
    the slots no chain reaches may hold anything: malloc junk at gzio's entry (note g2-junk-0130), stale
    entries after Z_FULL_FLUSH's head-only clear (            's M5 item 6), or after deflateParams' clear on
    0 -> k (pc-inflate's M4).  The slot of a position [x] is [Z.land x (w_size - 1)], the index RT's
    [insert_string] and [longest_match] use ([w_mask = w_size - 1], [mi_wmask]). *)
Definition ms_prev_cl (g : Chunk.DeflGeom) (l : RtDeflate14.LSt) (b : Z) (WS : Z -> Prop) : Prop :=
  (forall i, 0 <= i < Chunk.dg_hash_size g ->
     RtDeflate14.ls_head l i = RtDeflate14.NIL \/ WS (Z.land (RtDeflate14.ls_head l i) (Chunk.dg_w_size g - 1)))
  /\ (forall q, WS q -> 0 <= q < Chunk.dg_w_size g /\ 0 <= RtDeflate14.ls_prev l q
        /\ (RtDeflate14.ls_prev l q = RtDeflate14.NIL
            \/ (RtDeflate14.ls_prev l q < b /\ WS (Z.land (RtDeflate14.ls_prev l q) (Chunk.dg_w_size g - 1))))).

(** RT's hash chains point strictly below [strstart] (or are NIL): every [head] slot of the hash table
    (pointwise), and every [prev] slot a chain can reach ([ms_prev_cl]). *)
Definition ms_chain_ok (g : Chunk.DeflGeom) (l : RtDeflate14.LSt) : Prop :=
  (forall i, 0 <= i < Chunk.dg_hash_size g ->
     0 <= RtDeflate14.ls_head l i /\ (RtDeflate14.ls_head l i = RtDeflate14.NIL \/ RtDeflate14.ls_head l i <
       RtDeflate14.ls_strstart l))
  /\ (exists WS, ms_prev_cl g l (RtDeflate14.ls_strstart l) WS).

(** The [prev] half: all [longest_match] walks. *)
Definition ms_prev_ok (g : Chunk.DeflGeom) (l : RtDeflate14.LSt) : Prop :=
  exists WS, ms_prev_cl g l (RtDeflate14.ls_strstart l) WS.

(** ... and a walk's start [cur] on it (the head entry it starts from). *)
Definition ms_prev_at (g : Chunk.DeflGeom) (l : RtDeflate14.LSt) (cur : Z) : Prop :=
  exists WS, ms_prev_cl g l (RtDeflate14.ls_strstart l) WS /\ WS (Z.land cur (Chunk.dg_w_size g - 1)).

(** The state facts the chain invariant needs to survive a trip (window
    slide, the inserts of fill_window and of the match loops); all hold
    from [deflateInit2] on. *)
Record ms_inv (s : RtDeflate14.DSt) : Prop := {
  mi_chain : ms_chain_ok (RtDeflate14.d_cfg s) (RtDeflate14.d_ls s);
  mi_wsize : 512 <= Chunk.dg_w_size (RtDeflate14.d_cfg s) <= 32768;
  mi_maxdist : Chunk.dg_max_dist (RtDeflate14.d_cfg s) = Chunk.dg_w_size (RtDeflate14.d_cfg s) - Chunk.MIN_LOOKAHEAD;
  mi_winsize : RtDeflate14.ls_windowsize (RtDeflate14.d_ls s) = 2 * Chunk.dg_w_size (RtDeflate14.d_cfg s);
  mi_str : 0 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls s);
  mi_look : 0 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls s);
  mi_room : RtDeflate14.ls_strstart (RtDeflate14.d_ls s) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls s) <=
    RtDeflate14.ls_windowsize (RtDeflate14.d_ls s);
  mi_ins : 0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls s) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls s);
  (** added             the hash and window masks (an [insert_string]
      outside [[0, hash_size)] would put an unconstrained value in [prev]) *)
  mi_wmask : Chunk.dg_w_mask (RtDeflate14.d_cfg s) = Chunk.dg_w_size (RtDeflate14.d_cfg s) - 1;
  mi_hmask : 1 <= Chunk.dg_hash_size (RtDeflate14.d_cfg s) /\ Chunk.dg_hash_mask (RtDeflate14.d_cfg s) =
    Chunk.dg_hash_size (RtDeflate14.d_cfg s) - 1;
  (** J2-G2 batch: [w_size] is a power of 2, so a window slide keeps every position's slot
      ([Z.land (x - w_size) (w_size - 1) = Z.land x (w_size - 1)]) *)
  mi_wpow : exists k, 0 <= k /\ Chunk.dg_w_size (RtDeflate14.d_cfg s) = 2 ^ k }.

(** deflate_fast: at the top of a trip no match is pending. *)
Definition ms_fast_inv (s : RtDeflate14.DSt) : Prop :=
  RtDeflate14.ls_matchlen (RtDeflate14.d_ls s) < Chunk.MIN_MATCH /\ RtDeflate14.ls_prevlen (RtDeflate14.d_ls s) <
    Chunk.MIN_MATCH.

(** deflate_slow: at the top of a trip a pending match (found one trip
    earlier, at [strstart - 1]) is no longer than [lookahead + 1] (the slow
    clause of [IFuelDefl.fuel_deflate_slow]) and is live. *)
Definition ms_slow_inv (s : RtDeflate14.DSt) : Prop :=
  (RtDeflate14.ls_matchlen (RtDeflate14.d_ls s) < Chunk.MIN_MATCH \/ RtDeflate14.ls_matchlen (RtDeflate14.d_ls s) <=
    RtDeflate14.ls_lookahead (RtDeflate14.d_ls s) + 1)
  /\ (Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls s) ->
      2 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls s) - RtDeflate14.ls_matchstart (RtDeflate14.d_ls s) <=
        Chunk.dg_max_dist (RtDeflate14.d_cfg s) + 1).

(** The trip's states as [df_body] / [ds_body] name them, from the post-fill
    state [p0] (verbatim lets, so [change] matches them). *)
Definition df_l1 (p0 : RtDeflate14.DSt) : RtDeflate14.LSt :=
  let g := RtDeflate14.d_cfg p0 in
  let ph := if Z.leb Chunk.MIN_MATCH (RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0))
            then RtDeflate14.insert_string g (RtDeflate14.ls_strstart (RtDeflate14.d_ls p0)) (RtDeflate14.d_ls p0)
            else (RtDeflate14.NIL, RtDeflate14.d_ls p0) in
  let hash_head := fst ph in
  let l0 := snd ph in
  if negb (Z.eqb hash_head RtDeflate14.NIL) && (Z.leb (RtDeflate14.ls_strstart l0 - hash_head) (Chunk.dg_max_dist g))
  then let r := RtDeflate14.longest_match g l0 hash_head in
       RtDeflate14.setL_matchstart (snd r) (RtDeflate14.setL_matchlen (fst r) l0)
  else l0.

Definition ds_l2 (p0 : RtDeflate14.DSt) : RtDeflate14.LSt :=
  let g := RtDeflate14.d_cfg p0 in
  let ph := if Z.leb Chunk.MIN_MATCH (RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0))
            then RtDeflate14.insert_string g (RtDeflate14.ls_strstart (RtDeflate14.d_ls p0)) (RtDeflate14.d_ls p0)
            else (RtDeflate14.NIL, RtDeflate14.d_ls p0) in
  let hash_head := fst ph in
  let l0 := snd ph in
  let l1 := RtDeflate14.setL_matchlen (Chunk.MIN_MATCH - 1)
              (RtDeflate14.setL_prevmatch (RtDeflate14.ls_matchstart l0) (RtDeflate14.setL_prevlen
                (RtDeflate14.ls_matchlen l0) l0)) in
  if negb (Z.eqb hash_head RtDeflate14.NIL)
     && (Z.ltb (RtDeflate14.ls_prevlen l1) (Chunk.dg_max_lazy_match g))
     && (Z.leb (RtDeflate14.ls_strstart l1 - hash_head) (Chunk.dg_max_dist g)) then
    let r := RtDeflate14.longest_match g l1 hash_head in
    let l1a := RtDeflate14.setL_matchstart (snd r) (RtDeflate14.setL_matchlen (fst r) l1) in
    if (Z.leb (RtDeflate14.ls_matchlen l1a) 5)
       && ((Z.eqb (Chunk.dg_strategy g) PngModel.Trees.Z_FILTERED)
           || ((Z.eqb (RtDeflate14.ls_matchlen l1a) Chunk.MIN_MATCH)
               && (Z.ltb RtDeflate14.TOO_FAR (RtDeflate14.ls_strstart l1a - RtDeflate14.ls_matchstart l1a))))
    then RtDeflate14.setL_matchlen (Chunk.MIN_MATCH - 1) l1a else l1a
  else l1.

(** The state a trip leaves, whatever it returns. *)
Definition step_state (r : RtDeflate14.DsStep) : RtDeflate14.DSt :=
  match r with RtDeflate14.DsCont s' => s' | RtDeflate14.DsRet _ s' => s' | RtDeflate14.DsBreak s' => s' end.
