(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(** * ZL2.I3bRtW — I3b's D = 2^w half: the RT-level statement link 1 proves and link 2 consumes (pc-inflate,
                ;        I3b,           s3). DRAFT r1, not frozen.

    RT's one inflate call over a J1 stream at window w uses only distances at most W = 2^(j1_weff w):
    - [RtDistW W c q0]: every state RT's loop reaches from [q0] (after any number of trips that continue) has its
      offset at most W, and every fast trip it would take there decodes only distances at most W;
    - the offset: RT's [u_offset] starts at 0 and only DIST (the base) and DISTEXT (base + extra) write it, so at a
      reached state it is 0 or part of the last distance decoded, and both are at most W;
    - the fast trips: [inflate_fast] keeps len and dist in locals (inffast.c), so no reached state shows them.
      [if_body_d] is RT's fast body ([InflateFast.if_body] / [if_dolen] / [if_dodist]) cut down to the one value
      it computes at inffast.c:150, [dist = here->val + (hold & ((1U << op) - 1))]: the same tests in the same order,
      [Some dist] exactly where [if_dodist] binds [dist], [None] on a literal, an end of block or an invalid code.
      [FastW W a]: every body trip of the fast loop from its entry (each state [if_iter] reaches) decodes at most W.
      [rt_fast_args q] is [inf_LEN]'s argument record, word for word, when [q] is at LEN or LEN_ and the fast
      path's room test passes.
    [14] At zlib 1.4 RT is [Inflate14] (              's RT14 rule,                  ): [RtDistW] walks
    [inf_iter14], and [rt_fast_args] carries 1.4's third fast-path test [bits < 8] ([Inflate14.inf_LEN14],
    inflate.c 1.4 l.924), so it is [Some] exactly where 1.4's LEN calls [inflate_fast].
    [RT_DIST_STMT]: link 1's theorem (              ,           s3). Its RT premise is I3a's ([ZL2/UB.ZL2.I3Top.i3_zga_zero]:
    RT's one call over all of [enc], room |X|, answers Z_STREAM_END with X), with the frame's format and RT's
    windowBits agreeing ([rt_iwb_ok]).
    PARAMETER ORDER IS LOAD-BEARING: [RtDistW W c q0], [FastW W a], [rt_iwb_ok f iwb]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.Spec.PngModel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.Spec.PngModel.Inflate14.   (* [14]
  *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZRepro14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.J1Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3Top.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.ZIface.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. The distance a fast body trip decodes *)

(** [InflateFast.if_dodist] down to its [dist]. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Fixpoint if_dodist_d (fuel : nat) (c : IfCtx) (s : IfSt) (h : Code) {struct fuel} : option Z :=
  match fuel with
  | O => None
  | S k =>
      let s1 := if_drop (c_bits h) s in
      let op := c_op h in
      if negb (Z.eqb (Z.land op 16) 0) then
        let e  := Z.land op 15 in
        let s2 := if Z.ltb (f_bits s1) e
                  then let sa := if_load1 c s1 in
                       if Z.ltb (f_bits sa) e then if_load1 c sa else sa
                  else s1 in
        Some (c_val h + if_low e s2)
      else if Z.eqb (Z.land op 64) 0 then
        if_dodist_d k c s1 (f_dcode c (c_val h + if_low op s1))
      else None
  end.

(** [InflateFast.if_dolen] down to the distance its [if_dodist] decodes. *)
Fixpoint if_dolen_d (fuel : nat) (c : IfCtx) (s : IfSt) (h : Code) {struct fuel} : option Z :=
  match fuel with
  | O => None
  | S k =>
      let s1 := if_drop (c_bits h) s in
      let op := c_op h in
      if Z.eqb op 0 then None
      else if negb (Z.eqb (Z.land op 16) 0) then
        let e := Z.land op 15 in
        let '(_, s2) :=
          if Z.eqb e 0 then (c_val h, s1)
          else let sa := if Z.ltb (f_bits s1) e then if_load1 c s1 else s1 in
               (c_val h + if_low e sa, if_drop e sa) in
        let s3 := if_refill15 c s2 in
        if_dodist_d tbl_fuel c s3 (f_dcode c (Z.land (f_hold s3) (f_dmask c)))
      else if Z.eqb (Z.land op 64) 0 then
        if_dolen_d k c s1 (f_lcode c (c_val h + if_low op s1))
      else None
  end.

(** [InflateFast.if_body] down to its distance. *)
Definition if_body_d (c : IfCtx) (s : IfSt) : option Z :=
  let s0 := if_refill15 c s in
  if_dolen_d tbl_fuel c s0 (f_lcode c (Z.land (f_hold s0) (f_lmask c))).

(** Every body trip of the fast loop decodes a distance at most [W]. *)
Definition FastW (W : Z) (a : IfArgs) : Prop :=
  forall k s d, if_iter k (if_ctx a) (if_st0 a) = Some s -> if_body_d (if_ctx a) s = Some d -> d <= W.

(** [inf_LEN]'s call to the fast path, when it makes one (LEN_ enters inf_LEN with only the mode changed). *)
Definition rt_fast_args (q : InfSt) : option IfArgs :=
  let st := q_st q in
  let tb := s_tab st in
  let b  := q_br q in
  let o  := q_ob q in
  match q_mode q with
  | M_LEN | M_LEN_ =>
      if Z.leb 6 (br_have b) && Z.leb 258 (o_left o) && Z.ltb (br_bits b) 8 then   (* [14] bits < 8 *)
        let q0 := q_restore q in
        Some {| a_inbuf     := br_in b;
                a_next_in   := br_next b;
                a_avail_in  := br_have b;
                a_buf       := o_buf o;
                a_next_out  := o_put o;
                a_avail_out := o_left o;
                a_start     := q_out q;
                a_wsize     := w_wsize (s_win st);
                a_whave     := w_whave (s_win st);
                a_wnext     := w_wnext (s_win st);
                a_window    := w_win (s_win st);
                a_lcode     := tbl_of st (t_lencode tb);
                a_dcode     := tbl_of st (t_distcode tb);
                a_lenbits   := t_lenbits tb;
                a_distbits  := t_distbits tb;
                a_sane      := t_sane tb;
                a_hold      := s_hold (q_st q0);
                a_bits      := s_bits (q_st q0) |}
      else None
  | _ => None
  end.

(** ** 2. The RT-level fact *)

Definition RtDistW (W : Z) (c : InfCtx) (q0 : InfSt) : Prop :=
  forall k q, inf_iter14 k c q0 = Some q ->
    u_offset (s_cur (q_st q)) <= W
    /\ (forall a, rt_fast_args q = Some a -> FastW W a).

(** RT's windowBits agrees with the frame's format: raw, zlib (fixed or auto window), gzip (fixed or auto window),
    or auto-detect (32, 40..47) for zlib and gzip. *)
Definition rt_iwb_ok (f : j1_fmt) (iwb : Z) : Prop :=
  match f with
  | J1Raw => -15 <= iwb <= -8
  | J1Zlib => iwb = 0 \/ (8 <= iwb <= 15) \/ iwb = 32 \/ (40 <= iwb <= 47)
  | J1Gzip => iwb = 16 \/ (24 <= iwb <= 31) \/ iwb = 32 \/ (40 <= iwb <= 47)
  end.

(** Link 1's theorem (              ). *)
Definition RT_DIST_STMT : Prop :=
  forall (f : j1_fmt) (w : Z) (enc X : list Z) (iwb : Z) s' z',
    J1Frame f w enc X ->
    rt_iwb_ok f iwb ->
    ZRepro14.zr_inf_call14 0 (UB.ZL2.I3Top.rt_stW iwb) (UB.ZL2.I3Top.rt_zW iwb) enc (ubsan_halts.Z.ZIface.zlength X)
      = Some (Z_STREAM_END, ubsan_halts.Z.ZIface.zlength enc, s', z', X) ->
    RtDistW (2 ^ j1_weff w) (inf_ctx (UB.ZL2.I3Top.rt_argsW iwb enc (ubsan_halts.Z.ZIface.zlength X)))
      (inf_st0 (UB.ZL2.I3Top.rt_argsW iwb enc (ubsan_halts.Z.ZIface.zlength X))).

End RtBudS.
