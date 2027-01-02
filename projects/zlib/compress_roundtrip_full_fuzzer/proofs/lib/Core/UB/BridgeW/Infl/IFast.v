(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                      (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                      (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IFast — pair I16 of           [inflate_fast], S5 vs RT.

    LEN's fast path ([inflate.c:1026-1033]) is RESTORE, [inflate_fast], LOAD on both
    sides.  [fast_args]/[fast_q5]/[fast_res] are RT's call and its write-back, verbatim
    from [Inflate.inf_LEN] ([inf_LEN_fast] checks that by [reflexivity]).

    S5's decode chains have fuel 4 and silently stop at 0; RT's have 16 and fail.  Under
    [tview] a chain is at most two deep, so neither runs out.  S5's trip fuel
    ([8 * avail_in + avail_out + 80]) is at least RT's ([avail_out - 256]), so the lockstep
    ([UB.BridgeW.Infl.IFastLoop.fl_loop]) needs no fuel lemma.  The window branch only ever leads to BAD in
    the harness's call ([whave = 0]); BAD exits are outside [step_ok].

    [inflate_fast_sim_x] is the main proof, with two hypotheses spelled out:
    [ir_bits <= 8 * ir_next] and the [xviews_blk] table facts (extra bits at most 5 / 13;
    every entry the fast path chains on is a [tsub] link), both carried to the post-state.
    The statement is false without them (counterexamples in pci-fast's         ); IInv now
    has both ([icore]'s bits conjunct, [tent]), so the published [inflate_fast_sim] is a
    corollary. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IFastKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IFastTrip.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IFastLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IFastBytes.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
(* [lia] need not look for quotients in this file. *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(*          (          ): lia's time in this file is its case split over the context's disjunctions. Here lia first
   tries with no disjunctive hypothesis, then with ONE disjunctive hypothesis kept at a time, then the full lia (the
   same search as before, so every goal lia proved before it still proves). All Local: files that import this one keep
   the standard lia. Tactics only. *)
Local Ltac r4_isdisj T := lazymatch T with context [_ \/ _] => idtac end.
Local Ltac r4_core := Zify.zify; xlia zchecker.
Local Ltac r4_clear_disj := repeat match goal with H : ?T |- _ =>
  lazymatch type of T with Prop => r4_isdisj T; clear H end end.
Local Ltac r4_clear_disj_but Hd := repeat match goal with H : ?T |- _ =>
  lazymatch type of T with Prop => r4_isdisj T; tryif constr_eq H Hd then fail else clear H end end.
Local Ltac lia ::= first [ (r4_clear_disj; r4_core)
                         | (match goal with Hd : ?T |- _ =>
                              lazymatch type of T with Prop => r4_isdisj T; r4_clear_disj_but Hd; r4_core end end)
                         | r4_core ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition fast_args (q : UB.Spec.PngModel.Inflate.InfSt) : UB.Spec.PngModel.InflateFast.IfArgs :=
  let st := UB.Spec.PngModel.Inflate.q_st q in let tb := UB.Spec.PngModel.Inflate.s_tab st in let b :=
    UB.Spec.PngModel.Inflate.q_br q in let o := UB.Spec.PngModel.Inflate.q_ob q in
  let q0 := UB.Spec.PngModel.Inflate.q_restore q in
  {| UB.Spec.PngModel.InflateFast.a_inbuf     := ZBitsIn.br_in b;
     UB.Spec.PngModel.InflateFast.a_next_in   := ZBitsIn.br_next b;
     UB.Spec.PngModel.InflateFast.a_avail_in  := ZBitsIn.br_have b;
     UB.Spec.PngModel.InflateFast.a_buf       := UB.Spec.PngModel.Inflate.o_buf o;
     UB.Spec.PngModel.InflateFast.a_next_out  := UB.Spec.PngModel.Inflate.o_put o;
     UB.Spec.PngModel.InflateFast.a_avail_out := UB.Spec.PngModel.Inflate.o_left o;
     UB.Spec.PngModel.InflateFast.a_start     := UB.Spec.PngModel.Inflate.q_out q;
     UB.Spec.PngModel.InflateFast.a_wsize     := UB.Spec.PngModel.Inflate.w_wsize (UB.Spec.PngModel.Inflate.s_win st);
     UB.Spec.PngModel.InflateFast.a_whave     := UB.Spec.PngModel.Inflate.w_whave (UB.Spec.PngModel.Inflate.s_win st);
     UB.Spec.PngModel.InflateFast.a_wnext     := UB.Spec.PngModel.Inflate.w_wnext (UB.Spec.PngModel.Inflate.s_win st);
     UB.Spec.PngModel.InflateFast.a_window    := UB.Spec.PngModel.Inflate.w_win (UB.Spec.PngModel.Inflate.s_win st);
     UB.Spec.PngModel.InflateFast.a_lcode     := UB.Spec.PngModel.Inflate.tbl_of st (UB.Spec.PngModel.Inflate.t_lencode
       tb);
     UB.Spec.PngModel.InflateFast.a_dcode     := UB.Spec.PngModel.Inflate.tbl_of st (UB.Spec.PngModel.Inflate.t_distcode
       tb);
     UB.Spec.PngModel.InflateFast.a_lenbits   := UB.Spec.PngModel.Inflate.t_lenbits tb;
     UB.Spec.PngModel.InflateFast.a_distbits  := UB.Spec.PngModel.Inflate.t_distbits tb;
     UB.Spec.PngModel.InflateFast.a_sane      := UB.Spec.PngModel.Inflate.t_sane tb;
     UB.Spec.PngModel.InflateFast.a_hold      := UB.Spec.PngModel.Inflate.s_hold (UB.Spec.PngModel.Inflate.q_st q0);
     UB.Spec.PngModel.InflateFast.a_bits      := UB.Spec.PngModel.Inflate.s_bits (UB.Spec.PngModel.Inflate.q_st q0) |}.

Definition fast_q5 (q : UB.Spec.PngModel.Inflate.InfSt) (y : UB.Spec.PngModel.InflateFast.IfOut) :
  UB.Spec.PngModel.Inflate.InfSt :=
  let b := UB.Spec.PngModel.Inflate.q_br q in
  let q0 := UB.Spec.PngModel.Inflate.q_restore q in
  let st1 := UB.Spec.PngModel.Inflate.set_bits (UB.Spec.PngModel.Inflate.set_hold (UB.Spec.PngModel.Inflate.q_st q0)
    (UB.Spec.PngModel.InflateFast.y_hold y)) (UB.Spec.PngModel.InflateFast.y_bits y) in
  let q1  := UB.Spec.PngModel.Inflate.qset_st q0 st1 in
  let q2  := UB.Spec.PngModel.Inflate.qset_br q1 {| ZBitsIn.br_in := ZBitsIn.br_in b; ZBitsIn.br_have :=
    UB.Spec.PngModel.InflateFast.y_avail_in y;
                              ZBitsIn.br_next := UB.Spec.PngModel.InflateFast.y_in y;
                              ZBitsIn.br_hold := ZBitsIn.br_hold b; ZBitsIn.br_bits := ZBitsIn.br_bits b |} in
  let q3  := UB.Spec.PngModel.Inflate.qset_ob q2 {| UB.Spec.PngModel.Inflate.o_buf := UB.Spec.PngModel.InflateFast.y_buf
    y; UB.Spec.PngModel.Inflate.o_put := UB.Spec.PngModel.InflateFast.y_out y;
                              UB.Spec.PngModel.Inflate.o_left := UB.Spec.PngModel.InflateFast.y_avail_out y |} in
  let q4  := match UB.Spec.PngModel.InflateFast.y_exit y with
             | UB.Spec.PngModel.InflateFast.ExLen    => q3
             | UB.Spec.PngModel.InflateFast.ExType   => UB.Spec.PngModel.Inflate.qmode q3
               UB.Spec.PngModel.Inflate.M_TYPE
             | UB.Spec.PngModel.InflateFast.ExBad m  => UB.Spec.PngModel.Inflate.qbad q3 m
             end in
  UB.Spec.PngModel.Inflate.q_load q4.

Definition fast_res (q5 : UB.Spec.PngModel.Inflate.InfSt) : UB.Spec.PngModel.Inflate.InfSt :=
  match UB.Spec.PngModel.Inflate.q_mode q5 with
  | UB.Spec.PngModel.Inflate.M_TYPE => UB.Spec.PngModel.Inflate.qset_st q5 (UB.Spec.PngModel.Inflate.set_back
    (UB.Spec.PngModel.Inflate.q_st q5) (-1))
  | _ => q5
  end.

Lemma inf_LEN_fast : forall q,
  6 <= ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q) -> 258 <= UB.Spec.PngModel.Inflate.o_left
    (UB.Spec.PngModel.Inflate.q_ob q) ->
  UB.Spec.PngModel.Inflate.inf_LEN q = match UB.Spec.PngModel.InflateFast.if_model (fast_args q) with
                 | None => UB.Spec.PngModel.Inflate.InfFuel
                 | Some y => UB.Spec.PngModel.Inflate.InfCont (fast_res (fast_q5 q y))
                 end.
Proof.
  intros q H6 H258. unfold UB.Spec.PngModel.Inflate.inf_LEN.
  rewrite (proj2 (Z.leb_le 6 _) H6), (proj2 (Z.leb_le 258 _) H258). cbn [andb].
  reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* S5's [inflate_fast], cut at its loop                                      *)
(* ------------------------------------------------------------------------- *)

(** The loop context, start state, fuel and epilogue of S5's [inflate_fast], verbatim. *)
Definition fx (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffx :=
  let s := ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w in let c := ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w in
    let r := ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w in
  let in_ := ubsan_halts.ZlibSpec.zmodel.InflateState.ic_next_in c in
  let last := in_ + (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_in c - 5) in
  let out := ubsan_halts.ZlibSpec.zmodel.InflateState.ic_next_out c in
  let beg := out - (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out r -
    ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_out c) in
  let end_ := out + (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_out c - 257) in
  ubsan_halts.ZlibSpec.zmodel.InflateFast.mkFX (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input c) last beg end_
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wsize s) (ubsan_halts.ZlibSpec.zmodel.InflateState.is_whave s)
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wnext s) (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window s)
          (ubsan_halts.ZlibSpec.zmodel.InflateFast.zmask (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits s))
            (ubsan_halts.ZlibSpec.zmodel.InflateFast.zmask (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits s))
            (ubsan_halts.ZlibSpec.zmodel.InflateState.is_sane s).

Definition ff0 (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs :=
  ubsan_halts.ZlibSpec.zmodel.InflateFast.mkF (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_next_in
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_next_out
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.is_hold
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.is_bits
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w))
         0 0 0 (ubsan_halts.ZlibSpec.zmodel.InflateFast.FOut 0) (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf
           (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)).

Definition ffuel (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) : Z := 8 *
  ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_in (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w) +
  ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_out (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w) + 80.

Definition fepi (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (p : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs *
  option (Z * option Z)) : ubsan_halts.ZlibSpec.zmodel.InflateState.iw :=
  let s := ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w in let c := ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w in
    let r := ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w in
  let x := fx w in
  let '(f, mm) := p in
  let len := Z.shiftr (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits f) 3 in
  let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_in f (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_in f - len) in
  let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_bits f (wrap32 (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits f
    - Z.shiftl len 3)) in
  let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_hold f (Z.land (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_hold
    f) (ubsan_halts.ZlibSpec.zmodel.InflateFast.zmask (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits f))) in
  let c := ubsan_halts.ZlibSpec.zmodel.InflateState.icset_outbuf c (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_ob f) in
  let c := ubsan_halts.ZlibSpec.zmodel.InflateState.icset_next_in c (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_in f) in
  let c := ubsan_halts.ZlibSpec.zmodel.InflateState.icset_next_out c (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f)
    in
  let c := ubsan_halts.ZlibSpec.zmodel.InflateState.icset_avail_in c ((if ubsan_halts.ZlibSpec.zmodel.InflateFast.f_in f
    <? ubsan_halts.ZlibSpec.zmodel.InflateFast.x_last x then 5 + (ubsan_halts.ZlibSpec.zmodel.InflateFast.x_last x -
    ubsan_halts.ZlibSpec.zmodel.InflateFast.f_in f)
                                        else 5 - (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_in f -
                                          ubsan_halts.ZlibSpec.zmodel.InflateFast.x_last x))) in
  let c := ubsan_halts.ZlibSpec.zmodel.InflateState.icset_avail_out c ((if ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out
    f <? ubsan_halts.ZlibSpec.zmodel.InflateFast.x_end x then 257 + (ubsan_halts.ZlibSpec.zmodel.InflateFast.x_end x -
    ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f)
                                         else 257 - (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f -
                                           ubsan_halts.ZlibSpec.zmodel.InflateFast.x_end x))) in
  let s := ubsan_halts.ZlibSpec.zmodel.InflateState.iset_hold s (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_hold f) in
  let s := ubsan_halts.ZlibSpec.zmodel.InflateState.iset_bits s (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits f) in
  let '(s, c) := match mm with
                 | Some (mode, Some msg) => (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode s mode,
                   ubsan_halts.ZlibSpec.zmodel.InflateState.icset_msg c msg)
                 | Some (mode, None) => (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode s mode, c)
                 | None => (s, c)
                 end in
  ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r.

Lemma ff_eq : forall w, InflateFastU.inflate_fast w
  = fepi w (iterZ (ffuel w) (stepS (fx w) (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) (fun f => (f, None)) (ff0
    w)).
Proof. intros w. unfold InflateFastU.inflate_fast, fepi, ffuel, stepS, fx, ff0. cbv beta zeta. reflexivity. Qed.

(** The epilogue's results. *)
Definition ep_bits (f : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) : Z := wrap32
  (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits f - Z.shiftl (Z.shiftr (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits
  f) 3) 3).
Definition ep_in (f : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) : Z := ubsan_halts.ZlibSpec.zmodel.InflateFast.f_in f
  - Z.shiftr (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits f) 3.
Definition ep_hold (f : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) : Z := Z.land
  (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_hold f) (ubsan_halts.ZlibSpec.zmodel.InflateFast.zmask (ep_bits f)).
Definition ep_ai (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (f : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) : Z
  :=
  (if ep_in f <? ubsan_halts.ZlibSpec.zmodel.InflateFast.x_last (fx w) then 5 +
    (ubsan_halts.ZlibSpec.zmodel.InflateFast.x_last (fx w) - ep_in f)
          else 5 - (ep_in f - ubsan_halts.ZlibSpec.zmodel.InflateFast.x_last (fx w))).
Definition ep_ao (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (f : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) : Z
  :=
  (if ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f <? ubsan_halts.ZlibSpec.zmodel.InflateFast.x_end (fx w) then 257 +
    (ubsan_halts.ZlibSpec.zmodel.InflateFast.x_end (fx w) - ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f)
          else 257 - (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f - ubsan_halts.ZlibSpec.zmodel.InflateFast.x_end
            (fx w))).
Definition ep_c (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (f : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) :
  ubsan_halts.ZlibSpec.zmodel.InflateState.icall :=
  ubsan_halts.ZlibSpec.zmodel.InflateState.icset_avail_out (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_avail_in
    (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_next_out (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_next_in
    (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_outbuf (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)
      (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_ob f)) (ep_in f)) (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f))
      (ep_ai w f)) (ep_ao w f).
Definition ep_s (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (f : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) :
  ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state :=
  ubsan_halts.ZlibSpec.zmodel.InflateState.iset_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_hold
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) (ep_hold f)) (ep_bits f).

Lemma fepi_len : forall w f, fepi w (f, None) = ubsan_halts.ZlibSpec.zmodel.InflateState.mkW (ep_s w f) (ep_c w f)
  (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w).
Proof. reflexivity. Qed.

Lemma fepi_type : forall w f,
  fepi w (f, Some (ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE, None)) = ubsan_halts.ZlibSpec.zmodel.InflateState.mkW
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode (ep_s w f) ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE) (ep_c
    w f) (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w).
Proof. reflexivity. Qed.

Lemma load_mkW : forall s c r, ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD
  (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r)
  = ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c (ubsan_halts.ZlibSpec.zmodel.InflateState.mkIR
    (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_next_in c) (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_in c)
    (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_next_out c) (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_out c)
                        (ubsan_halts.ZlibSpec.zmodel.InflateState.is_hold s)
                          (ubsan_halts.ZlibSpec.zmodel.InflateState.is_bits s)
                          (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in r)
                          (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out r)
                          (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret r)).
Proof. reflexivity. Qed.

Lemma restore_mkW : forall s c r, ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE
  (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r)
  = ubsan_halts.ZlibSpec.zmodel.InflateState.mkW (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_bits
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_hold s (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold r))
    (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits r))
           (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_avail_in
             (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_next_in
             (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_avail_out
             (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_next_out c (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put
             r))
                                                                    (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
                                                            r)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r))
                              (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r)) r.
Proof. reflexivity. Qed.

(** RT's write-back, by exit. *)
Lemma q5_len : forall st z bin bhave bnext bhold bbits obuf oput oleft qin qout qret y,
  UB.Spec.PngModel.InflateFast.y_exit y = UB.Spec.PngModel.InflateFast.ExLen ->
  fast_q5 (UB.Spec.PngModel.Inflate.mkInfSt st z (ZBitsIn.mkBR bin bhave bnext bhold bbits)
    (UB.Spec.PngModel.Inflate.mkOB obuf oput oleft) qin qout qret) y
  = UB.Spec.PngModel.Inflate.mkInfSt (UB.Spec.PngModel.Inflate.set_bits (UB.Spec.PngModel.Inflate.set_hold
    (UB.Spec.PngModel.Inflate.set_bits (UB.Spec.PngModel.Inflate.set_hold st bhold) bbits)
    (UB.Spec.PngModel.InflateFast.y_hold y)) (UB.Spec.PngModel.InflateFast.y_bits y)) z
      (ZBitsIn.mkBR bin (UB.Spec.PngModel.InflateFast.y_avail_in y) (UB.Spec.PngModel.InflateFast.y_in y)
        (UB.Spec.PngModel.InflateFast.y_hold y) (UB.Spec.PngModel.InflateFast.y_bits y))
      (UB.Spec.PngModel.Inflate.mkOB (UB.Spec.PngModel.InflateFast.y_buf y) (UB.Spec.PngModel.InflateFast.y_out y)
        (UB.Spec.PngModel.InflateFast.y_avail_out y)) qin qout qret.
Proof. intros. unfold fast_q5. rewrite H. reflexivity. Qed.

Lemma q5_type : forall st z bin bhave bnext bhold bbits obuf oput oleft qin qout qret y,
  UB.Spec.PngModel.InflateFast.y_exit y = UB.Spec.PngModel.InflateFast.ExType ->
  fast_q5 (UB.Spec.PngModel.Inflate.mkInfSt st z (ZBitsIn.mkBR bin bhave bnext bhold bbits)
    (UB.Spec.PngModel.Inflate.mkOB obuf oput oleft) qin qout qret) y
  = UB.Spec.PngModel.Inflate.mkInfSt (UB.Spec.PngModel.Inflate.set_mode (UB.Spec.PngModel.Inflate.set_bits
    (UB.Spec.PngModel.Inflate.set_hold (UB.Spec.PngModel.Inflate.set_bits (UB.Spec.PngModel.Inflate.set_hold st bhold)
    bbits) (UB.Spec.PngModel.InflateFast.y_hold y))
                                         (UB.Spec.PngModel.InflateFast.y_bits y)) UB.Spec.PngModel.Inflate.M_TYPE) z
      (ZBitsIn.mkBR bin (UB.Spec.PngModel.InflateFast.y_avail_in y) (UB.Spec.PngModel.InflateFast.y_in y)
        (UB.Spec.PngModel.InflateFast.y_hold y) (UB.Spec.PngModel.InflateFast.y_bits y))
      (UB.Spec.PngModel.Inflate.mkOB (UB.Spec.PngModel.InflateFast.y_buf y) (UB.Spec.PngModel.InflateFast.y_out y)
        (UB.Spec.PngModel.InflateFast.y_avail_out y)) qin qout qret.
Proof. intros. unfold fast_q5. rewrite H. reflexivity. Qed.

(** Hold/bits/mode writes leave the state relation's clusters, and the tables, alone. *)
Lemma icr_hb : forall s st h b h' b', ist_core_rel s st ->
  ist_core_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_hold s
    h) b) (UB.Spec.PngModel.Inflate.set_bits (UB.Spec.PngModel.Inflate.set_hold st h') b').
Proof.
  intros s st h b h' b' H. unfold ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel in *.
  cbn [UB.Spec.PngModel.Inflate.set_bits UB.Spec.PngModel.Inflate.set_hold UB.Spec.PngModel.Inflate.s_hdr
    UB.Spec.PngModel.Inflate.s_win UB.Spec.PngModel.Inflate.s_cur UB.Spec.PngModel.Inflate.s_tab
    UB.Spec.PngModel.Inflate.s_bld].
  autorewrite with s5i_hold s5i_bits. exact H.
Qed.

Lemma icr_mode : forall s st m, ist_core_rel s st ->
  ist_core_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode s (UB.Spec.PngModel.Inflate.m_val m))
    (UB.Spec.PngModel.Inflate.set_mode st m).
Proof.
  intros s st m H. unfold ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel in *.
  cbn [UB.Spec.PngModel.Inflate.set_mode UB.Spec.PngModel.Inflate.s_hdr UB.Spec.PngModel.Inflate.s_win
    UB.Spec.PngModel.Inflate.s_cur UB.Spec.PngModel.Inflate.s_tab UB.Spec.PngModel.Inflate.s_bld
    UB.Spec.PngModel.Inflate.h_mode UB.Spec.PngModel.Inflate.h_last UB.Spec.PngModel.Inflate.h_wrap
       UB.Spec.PngModel.Inflate.h_havedict UB.Spec.PngModel.Inflate.h_flags UB.Spec.PngModel.Inflate.h_dmax
         UB.Spec.PngModel.Inflate.h_check UB.Spec.PngModel.Inflate.h_total UB.Spec.PngModel.Inflate.h_head].
  autorewrite with s5i_mode.
  destruct H as ((Hm & Hrest) & Hw & Hc & Ht & Hb). split; [split; [reflexivity | exact Hrest] |]. tauto.
Qed.

Lemma code_at_hold : forall s v p, ubsan_halts.ZlibSpec.zmodel.InflateState.code_at
  (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_hold s v) p = ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s p.
Proof. reflexivity. Qed.
Lemma code_at_bits : forall s v p, ubsan_halts.ZlibSpec.zmodel.InflateState.code_at
  (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_bits s v) p = ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s p.
Proof. reflexivity. Qed.
Lemma code_at_mode : forall s v p, ubsan_halts.ZlibSpec.zmodel.InflateState.code_at
  (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode s v) p = ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s p.
Proof. reflexivity. Qed.
Lemma tbl_of_hold : forall st v r, UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.set_hold st v) r =
  UB.Spec.PngModel.Inflate.tbl_of st r.
Proof. reflexivity. Qed.
Lemma tbl_of_bits : forall st v r, UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.set_bits st v) r =
  UB.Spec.PngModel.Inflate.tbl_of st r.
Proof. reflexivity. Qed.
Lemma tbl_of_mode : forall st v r, UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.set_mode st v) r =
  UB.Spec.PngModel.Inflate.tbl_of st r.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* Entry: the two loops start related                                        *)
(* ------------------------------------------------------------------------- *)

Lemma fast_entry : forall w q,
  icore w q -> tviews_blk w q -> xviews_blk w -> ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) <= 8 * ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) ->
  UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LEN -> 6 <= ZBitsIn.br_have
    (UB.Spec.PngModel.Inflate.q_br q) -> 258 <= UB.Spec.PngModel.Inflate.o_left (UB.Spec.PngModel.Inflate.q_ob q) ->
  xrel (fx (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w)) (UB.Spec.PngModel.InflateFast.if_ctx (fast_args q))
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w))
       (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) +
         ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w))
  /\ frel (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) +
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)) (ff0
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w)) (UB.Spec.PngModel.InflateFast.if_st0 (fast_args q))
  /\ rng (UB.Spec.PngModel.InflateFast.if_st0 (fast_args q))
  /\ UB.Spec.PngModel.InflateFast.f_in (UB.Spec.PngModel.InflateFast.if_st0 (fast_args q)) <
    UB.Spec.PngModel.InflateFast.f_last (UB.Spec.PngModel.InflateFast.if_ctx (fast_args q))
  /\ UB.Spec.PngModel.InflateFast.f_out (UB.Spec.PngModel.InflateFast.if_st0 (fast_args q)) <
    UB.Spec.PngModel.InflateFast.f_end (UB.Spec.PngModel.InflateFast.if_ctx (fast_args q))
  /\ Z.of_nat (S (Z.to_nat (UB.Spec.PngModel.InflateFast.f_end (UB.Spec.PngModel.InflateFast.if_ctx (fast_args q)) -
    UB.Spec.PngModel.InflateFast.f_out (UB.Spec.PngModel.InflateFast.if_st0 (fast_args q)))))
     <= ffuel (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w)
  /\ 0 <= Q (UB.Spec.PngModel.InflateFast.if_st0 (fast_args q)).
Proof.
  intros w q Hc Ht Hx Hbn Hm H6 H258.
  destruct w as [s cw r]. destruct q as [st z [bin bhave bnext bhold bbits] [obuf oput oleft] qin qout qret].
  unfold icore, iw_rel in Hc. cbv zeta in Hc.
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.q_br
    UB.Spec.PngModel.Inflate.q_ob UB.Spec.PngModel.Inflate.q_z UB.Spec.PngModel.Inflate.q_in
    UB.Spec.PngModel.Inflate.q_out UB.Spec.PngModel.Inflate.q_ret ZBitsIn.br_in ZBitsIn.br_have
       ZBitsIn.br_next ZBitsIn.br_hold ZBitsIn.br_bits UB.Spec.PngModel.Inflate.o_buf UB.Spec.PngModel.Inflate.o_put
         UB.Spec.PngModel.Inflate.o_left] in Hc, Hbn, H6, H258.
  destruct Hc as ((Hcore & Hh & Hb & Hn & Hhv & Hn0 & Hhv0 & Hil & Hir & Hp & Hl & Hp0 & Hl0 & Hol & Hor
                   & Hz & Hqi & Hqo & Hqr)
                  & Hret & Hb39 & Hhold & Hbn2 & Hin & Htail & HN31 & Hnh32 & Hout & Htot & Hstot & Hwrap & Hwbits & Hhd
                  & Hsane & Hws & Hwh & Hwn & Hwb & Hflags & Hcodes & Hwbyte & Hobyte).
  pose proof Hcore as (Hhdr & Hwin & Hcur & Htab & Hbld).
  destruct Htab as (Hlc & Hdc & Hlb & Hdb & Hnx & Hcl & Hctr & Hsn).
  destruct Hwin as (Hwbt & Hwsz & Hwhv & Hwnx & Hal & Hwin2).
  unfold tviews_blk in Ht. cbv zeta in Ht. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
    UB.Spec.PngModel.Inflate.q_st] in Ht. destruct Ht as [Hlv Hdv].
  unfold xviews_blk in Hx. cbv zeta in Hx. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s] in Hx. destruct Hx as [Hlx
    Hdx].
  pose proof (proj1 Hlv) as Hlr. pose proof (proj1 Hdv) as Hdr.
  rewrite restore_mkW.
  set (sR := ubsan_halts.ZlibSpec.zmodel.InflateState.iset_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_hold s
    (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold r)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits r)).
  set (cR := ubsan_halts.ZlibSpec.zmodel.InflateState.icset_avail_in
    (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_next_in (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_avail_out
    (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_next_out cw (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r))
                (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
                  r)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r)).
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_r].
  assert (HQ : forall i, 0 <= i -> arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input cw) i = bin i /\ 0 <= bin
    i < 256) by exact Hin.
  assert (Hw1 : (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r - 5) =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r - 5) by (try apply wrap32_id; lia).
  assert (Hw2 : (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out r - ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r)
    = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r) by (rewrite Hout, ?wrap32_id; lia).
  assert (Hw3 : (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r - 257) =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r - 257) by (try apply wrap32_id; lia).
  conjs.
  - constructor.
    + exact HQ.
    + change (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r + (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r -
      5) = bnext + (bhave - 5)). lia.
    + change (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r + (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r -
      257) = oput + (oleft - 257)). lia.
    + change (oput + (oleft - 257) + 257 = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r +
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r). lia.
    + lia.
    + change (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r - (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out r -
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r) = 0). lia.
    + change (oput - (qout - oleft) = 0). lia.
    + change (UB.Spec.PngModel.Inflate.w_whave (UB.Spec.PngModel.Inflate.s_win st) = 0). congruence.
    + change (UB.Spec.PngModel.Inflate.t_sane (UB.Spec.PngModel.Inflate.s_tab st) = 1). congruence.
    + change (ubsan_halts.ZlibSpec.zmodel.InflateFast.zmask (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits s) =
      Z.shiftl 1 (UB.Spec.PngModel.Inflate.t_lenbits (UB.Spec.PngModel.Inflate.s_tab st)) - 1).
      rewrite fk_zmask by lia. congruence.
    + change (Z.shiftl 1 (UB.Spec.PngModel.Inflate.t_lenbits (UB.Spec.PngModel.Inflate.s_tab st)) - 1 = Z.shiftl 1
      (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits s) - 1). congruence.
    + change (ubsan_halts.ZlibSpec.zmodel.InflateFast.zmask (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits s) =
      Z.shiftl 1 (UB.Spec.PngModel.Inflate.t_distbits (UB.Spec.PngModel.Inflate.s_tab st)) - 1).
      rewrite fk_zmask by lia. congruence.
    + change (Z.shiftl 1 (UB.Spec.PngModel.Inflate.t_distbits (UB.Spec.PngModel.Inflate.s_tab st)) - 1 = Z.shiftl 1
      (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits s) - 1). congruence.
    + unfold sR. rewrite code_at_bits, code_at_hold. autorewrite with s5i_hold s5i_bits. exact Hlv.
    + unfold sR. rewrite code_at_bits, code_at_hold. autorewrite with s5i_hold s5i_bits. exact Hdv.
    + unfold sR. rewrite code_at_bits, code_at_hold. autorewrite with s5i_hold s5i_bits. exact Hlx.
    + unfold sR. rewrite code_at_bits, code_at_hold. autorewrite with s5i_hold s5i_bits. exact Hdx.
  - constructor.
    + change (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r = bnext). exact Hn.
    + change (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r = oput). exact Hp.
    + change (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold r = bhold). exact Hh.
    + change (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits r = bbits). exact Hb.
    + change (arr_len (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf cw) =
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r). exact
      Hol.
    + change (arr_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf cw) obuf 0
      (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r)).
      intros i Hi. destruct (Z_lt_le_dec i (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)); [apply Hor | apply
        Htail]; lia.
  - constructor; cbn [UB.Spec.PngModel.InflateFast.if_st0 UB.Spec.PngModel.InflateFast.f_in
    UB.Spec.PngModel.InflateFast.f_out UB.Spec.PngModel.InflateFast.f_hold UB.Spec.PngModel.InflateFast.f_bits fast_args
    UB.Spec.PngModel.InflateFast.a_next_in
                      UB.Spec.PngModel.InflateFast.a_next_out UB.Spec.PngModel.InflateFast.a_hold
                        UB.Spec.PngModel.InflateFast.a_bits UB.Spec.PngModel.Inflate.q_restore
                        UB.Spec.PngModel.Inflate.qset_st UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.q_br
                        UB.Spec.PngModel.Inflate.q_ob
                      UB.Spec.PngModel.Inflate.set_bits UB.Spec.PngModel.Inflate.set_hold
                        UB.Spec.PngModel.Inflate.s_hold UB.Spec.PngModel.Inflate.s_bits ZBitsIn.br_next ZBitsIn.br_hold
                        ZBitsIn.br_bits UB.Spec.PngModel.Inflate.o_put];
      subst; lia.
  - change (bnext < bnext + (bhave - 5)). lia.
  - change (oput < oput + (oleft - 257)). lia.
  - change (Z.of_nat (S (Z.to_nat (oput + (oleft - 257) - oput))) <= 8 *
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r + 80).
    lia.
  - unfold Q. change (0 <= 8 * bnext - bbits). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Exit: the post-state                                                      *)
(* ------------------------------------------------------------------------- *)

(** The fields of the updated state and call record, by [cbn].  [autorewrite] with the lemmas of [S5IFields] gives the
    same goal, but goes through all clauses of the relation once for each lemma. *)
Local Ltac fields_cbn :=
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode ubsan_halts.ZlibSpec.zmodel.InflateState.is_last
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap ubsan_halts.ZlibSpec.zmodel.InflateState.is_havedict
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags ubsan_halts.ZlibSpec.zmodel.InflateState.is_dmax
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_check ubsan_halts.ZlibSpec.zmodel.InflateState.is_total
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_head
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits ubsan_halts.ZlibSpec.zmodel.InflateState.is_wsize
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_whave ubsan_halts.ZlibSpec.zmodel.InflateState.is_wnext
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_window ubsan_halts.ZlibSpec.zmodel.InflateState.is_window_blk
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_hold ubsan_halts.ZlibSpec.zmodel.InflateState.is_bits
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_length ubsan_halts.ZlibSpec.zmodel.InflateState.is_offset
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_extra ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits ubsan_halts.ZlibSpec.zmodel.InflateState.is_ncode
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_nlen ubsan_halts.ZlibSpec.zmodel.InflateState.is_ndist
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_have ubsan_halts.ZlibSpec.zmodel.InflateState.is_next
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_lens ubsan_halts.ZlibSpec.zmodel.InflateState.is_work
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_codes ubsan_halts.ZlibSpec.zmodel.InflateState.is_sane
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_back
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_was ubsan_halts.ZlibSpec.zmodel.InflateState.is_self_blk
         ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode ubsan_halts.ZlibSpec.zmodel.InflateState.iset_hold
         ubsan_halts.ZlibSpec.zmodel.InflateState.iset_bits
       ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input ubsan_halts.ZlibSpec.zmodel.InflateState.ic_next_in
         ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_in ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf
         ubsan_halts.ZlibSpec.zmodel.InflateState.ic_next_out ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_out
         ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_in
       ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_out ubsan_halts.ZlibSpec.zmodel.InflateState.ic_adler
         ubsan_halts.ZlibSpec.zmodel.InflateState.ic_data_type ubsan_halts.ZlibSpec.zmodel.InflateState.ic_msg
         ubsan_halts.ZlibSpec.zmodel.InflateState.icset_avail_out
         ubsan_halts.ZlibSpec.zmodel.InflateState.icset_avail_in ubsan_halts.ZlibSpec.zmodel.InflateState.icset_next_out
       ubsan_halts.ZlibSpec.zmodel.InflateState.icset_next_in ubsan_halts.ZlibSpec.zmodel.InflateState.icset_outbuf].

Lemma fast_post : forall w q fE s' e mm,
  icore w q -> tviews_blk w q -> xviews_blk w -> ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) <= 8 * ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) ->
  UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LEN -> 6 <= ZBitsIn.br_have
    (UB.Spec.PngModel.Inflate.q_br q) -> 258 <= UB.Spec.PngModel.Inflate.o_left (UB.Spec.PngModel.Inflate.q_ob q) ->
  (e = UB.Spec.PngModel.InflateFast.ExLen /\ mm = None \/ e = UB.Spec.PngModel.InflateFast.ExType /\ mm = Some
    (ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE, None)) ->
  iterZ (ffuel (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w)) (stepS (fx
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w))) (fun f => (f, None))
        (ff0 (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w)) = (fE, mm) ->
  frel (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) +
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)) fE s' -> rng s'
    ->
  Q (UB.Spec.PngModel.InflateFast.if_st0 (fast_args q)) <= Q s' <= 8 * (UB.Spec.PngModel.InflateFast.f_last
    (UB.Spec.PngModel.InflateFast.if_ctx (fast_args q)) + 5) ->
  UB.Spec.PngModel.InflateFast.f_out (UB.Spec.PngModel.InflateFast.if_st0 (fast_args q)) <=
    UB.Spec.PngModel.InflateFast.f_out s' <= ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) ->
  zbytes (UB.Spec.PngModel.InflateFast.f_buf s') ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD (InflateFastU.inflate_fast
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w))) (fast_q5 q (UB.Spec.PngModel.InflateFast.if_finish
    (UB.Spec.PngModel.InflateFast.if_ctx (fast_args q)) s' e))
  /\ tviews_blk (ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD (InflateFastU.inflate_fast
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w))) (fast_q5 q (UB.Spec.PngModel.InflateFast.if_finish
    (UB.Spec.PngModel.InflateFast.if_ctx (fast_args q)) s' e))
  /\ xviews_blk (ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD (InflateFastU.inflate_fast
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w)))
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r
    (ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD (InflateFastU.inflate_fast
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w))))
     <= 8 * ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r
       (ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD (InflateFastU.inflate_fast
       (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w)))).
Proof.
  intros w q fE s' e mm Hc Ht Hx Hbn Hm H6 H258 Hem Hit F' R' HQ HO Hbs. unfold zbytes in Hbs.
  destruct w as [s cw r]. destruct q as [st z [bin bhave bnext bhold bbits] [obuf oput oleft] qin qout qret].
  unfold icore, iw_rel in Hc. cbv zeta in Hc.
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.q_br
    UB.Spec.PngModel.Inflate.q_ob UB.Spec.PngModel.Inflate.q_z UB.Spec.PngModel.Inflate.q_in
    UB.Spec.PngModel.Inflate.q_out UB.Spec.PngModel.Inflate.q_ret ZBitsIn.br_in ZBitsIn.br_have
       ZBitsIn.br_next ZBitsIn.br_hold ZBitsIn.br_bits UB.Spec.PngModel.Inflate.o_buf UB.Spec.PngModel.Inflate.o_put
         UB.Spec.PngModel.Inflate.o_left UB.Spec.PngModel.Inflate.q_mode] in Hc, Hbn, H6, H258, F', HO, Hm.
  destruct Hc as ((Hcore & Hh & Hb & Hn & Hhv & Hn0 & Hhv0 & Hil & Hir & Hp & Hl & Hp0 & Hl0 & Hol & Hor
                   & Hz & Hqi & Hqo & Hqr)
                  & Hret & Hb39 & Hhold & Hbn2 & Hin & Htail & HN31 & Hnh32 & Hout & Htot & Hstot & Hwrap & Hwbits & Hhd
                  & Hsane & Hws & Hwh & Hwn & Hwb & Hflags & Hcodes & Hwbyte & Hobyte).
  unfold tviews_blk in Ht. cbv zeta in Ht. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
    UB.Spec.PngModel.Inflate.q_st] in Ht. destruct Ht as [Hlv Hdv].
  unfold xviews_blk in Hx. cbv zeta in Hx. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s] in Hx. destruct Hx as [Hlx
    Hdx].
  pose proof Hcore as (Hhdr & _).
  assert (Hmode : ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode s = UB.Spec.PngModel.Inflate.m_val
    UB.Spec.PngModel.Inflate.M_LEN) by (rewrite <- Hm; exact (proj1 Hhdr)).
  assert (Hmh : ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode s <> ubsan_halts.ZlibSpec.zmodel.InflateState.HEAD) by
    (rewrite Hmode; discriminate).
  assert (Hmf : ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode s <> ubsan_halts.ZlibSpec.zmodel.InflateState.FLAGS) by
    (rewrite Hmode; discriminate).
  (* the loop's exit values *)
  destruct R' as [RbE RhE RiE RoE].
  pose proof (fr_in _ _ _ F') as FiE. pose proof (fr_out _ _ _ F') as FoE.
  pose proof (fr_hold _ _ _ F') as FhE. pose proof (fr_bits _ _ _ F') as FbE.
  pose proof (fr_len _ _ _ F') as FlE. pose proof (fr_buf _ _ _ F') as FrE.
  unfold Q in HQ. cbn [UB.Spec.PngModel.InflateFast.if_st0 UB.Spec.PngModel.InflateFast.f_in
    UB.Spec.PngModel.InflateFast.f_out UB.Spec.PngModel.InflateFast.f_bits UB.Spec.PngModel.InflateFast.f_last
    UB.Spec.PngModel.InflateFast.if_ctx fast_args UB.Spec.PngModel.InflateFast.a_next_in
                       UB.Spec.PngModel.InflateFast.a_avail_in UB.Spec.PngModel.InflateFast.a_next_out
                         UB.Spec.PngModel.InflateFast.a_bits UB.Spec.PngModel.Inflate.q_restore
                         UB.Spec.PngModel.Inflate.qset_st UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.q_br
                         UB.Spec.PngModel.Inflate.q_ob
                       UB.Spec.PngModel.Inflate.set_bits UB.Spec.PngModel.Inflate.set_hold
                         UB.Spec.PngModel.Inflate.s_bits ZBitsIn.br_next ZBitsIn.br_have ZBitsIn.br_bits
                         UB.Spec.PngModel.Inflate.o_put] in HQ, HO.
  set (N := ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r) in
    *.
  set (BE := UB.Spec.PngModel.InflateFast.f_bits s') in *. set (IE := UB.Spec.PngModel.InflateFast.f_in s') in *.
  set (HE := UB.Spec.PngModel.InflateFast.f_hold s') in *. set (OE := UB.Spec.PngModel.InflateFast.f_out s') in *.
  assert (Hsh : Z.shiftr BE 3 = BE / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (Hsl : Z.shiftl (BE / 8) 3 = BE / 8 * 8) by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  pose proof (Z.div_mod BE 8 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound BE 8 ltac:(lia)) as Hmb.
  assert (Hbits : ep_bits fE = BE mod 8).
  { unfold ep_bits. rewrite FbE, Hsh, Hsl. rewrite ?wrap32_id; lia. }
  assert (Hepin : ep_in fE = IE - BE / 8) by (unfold ep_in; rewrite FiE, FbE, Hsh; reflexivity).
  assert (Hhold' : ep_hold fE = Z.land HE (Z.shiftl 1 (BE mod 8) - 1)).
  { unfold ep_hold. rewrite Hbits, FhE, fk_zmask by lia. reflexivity. }
  rewrite restore_mkW in Hit |- *.
  set (sR := ubsan_halts.ZlibSpec.zmodel.InflateState.iset_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_hold s
    (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold r)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits r)) in *.
  set (cR := ubsan_halts.ZlibSpec.zmodel.InflateState.icset_avail_in
    (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_next_in (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_avail_out
    (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_next_out cw (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r))
                (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
                  r)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r)) in *.
  assert (Hlast : ubsan_halts.ZlibSpec.zmodel.InflateFast.x_last (fx (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW sR cR
    r)) = bnext + (bhave - 5)).
  { change (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r + (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r -
    5) = bnext + (bhave - 5)). rewrite ?wrap32_id; lia. }
  assert (Hend : ubsan_halts.ZlibSpec.zmodel.InflateFast.x_end (fx (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW sR cR
    r)) = N - 257).
  { change (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r + (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r -
    257) = N - 257). rewrite ?wrap32_id; unfold N; lia. }
  assert (Hai : ep_ai (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW sR cR r) fE = bnext + bhave - (IE - BE / 8)).
  { unfold ep_ai. rewrite Hlast, Hepin. destruct (_ <? _); rewrite ?wrap32_id; lia. }
  assert (Hao : ep_ao (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW sR cR r) fE = N - OE).
  { unfold ep_ao. rewrite Hend, FoE. destruct (_ <? _); rewrite ?wrap32_id; unfold N in *; lia. }
  rewrite ff_eq, Hit.
  (* RT's epilogue values *)
  set (Q0 := UB.Spec.PngModel.Inflate.mkInfSt st z (ZBitsIn.mkBR bin bhave bnext bhold bbits)
    (UB.Spec.PngModel.Inflate.mkOB obuf oput oleft) qin qout qret) in *.
  set (c0 := UB.Spec.PngModel.InflateFast.if_ctx (fast_args Q0)) in *.
  assert (Ey_bits : UB.Spec.PngModel.InflateFast.y_bits (UB.Spec.PngModel.InflateFast.if_finish c0 s' e) = BE mod 8).
  { change (Base.u32 (BE - Z.shiftl (Z.shiftr BE 3) 3) = BE mod 8).
    rewrite <- fk_wrap32_u32, Hsh, Hsl, ?wrap32_id; lia. }
  assert (Ey_in : UB.Spec.PngModel.InflateFast.y_in (UB.Spec.PngModel.InflateFast.if_finish c0 s' e) = IE - BE / 8).
  { change (IE - Z.shiftr BE 3 = IE - BE / 8). now rewrite Hsh. }
  assert (Ey_hold : UB.Spec.PngModel.InflateFast.y_hold (UB.Spec.PngModel.InflateFast.if_finish c0 s' e) = Z.land HE
    (Z.shiftl 1 (BE mod 8) - 1)).
  { change (Z.land HE (Z.shiftl 1 (Base.u32 (BE - Z.shiftl (Z.shiftr BE 3) 3)) - 1)
            = Z.land HE (Z.shiftl 1 (BE mod 8) - 1)).
    rewrite <- fk_wrap32_u32, Hsh, Hsl, ?wrap32_id by lia. do 3 f_equal. lia. }
  assert (Ey_ai : UB.Spec.PngModel.InflateFast.y_avail_in (UB.Spec.PngModel.InflateFast.if_finish c0 s' e) = bnext +
    bhave - (IE - BE / 8)).
  { (*         P1: the twin's if_finish has no u32 on avail_in / avail_out *)
    change ((if IE - Z.shiftr BE 3 <? bnext + (bhave - 5)
             then 5 + (bnext + (bhave - 5) - (IE - Z.shiftr BE 3))
             else 5 - (IE - Z.shiftr BE 3 - (bnext + (bhave - 5))))
            = bnext + bhave - (IE - BE / 8)).
    rewrite Hsh. destruct (_ <? _); lia. }
  assert (Ey_ao : UB.Spec.PngModel.InflateFast.y_avail_out (UB.Spec.PngModel.InflateFast.if_finish c0 s' e) = N - OE).
  { change ((if OE <? oput + (oleft - 257) then 257 + (oput + (oleft - 257) - OE)
             else 257 - (OE - (oput + (oleft - 257)))) = N - OE).
    destruct (_ <? _); unfold N in *; lia. }
  assert (Ey_out : UB.Spec.PngModel.InflateFast.y_out (UB.Spec.PngModel.InflateFast.if_finish c0 s' e) = OE) by
    reflexivity.
  assert (Ey_buf : UB.Spec.PngModel.InflateFast.y_buf (UB.Spec.PngModel.InflateFast.if_finish c0 s' e) =
    UB.Spec.PngModel.InflateFast.f_buf s') by reflexivity.
  assert (Ey_exit : UB.Spec.PngModel.InflateFast.y_exit (UB.Spec.PngModel.InflateFast.if_finish c0 s' e) = e) by
    reflexivity.
  destruct Hem as [[-> ->]|[-> ->]].
  - rewrite fepi_len, load_mkW. unfold Q0. rewrite q5_len by exact Ey_exit. fold Q0.
    rewrite Ey_bits, Ey_in, Ey_hold, Ey_ai, Ey_ao, Ey_out, Ey_buf.
    unfold icore, iw_rel, zstrm_rel, tviews_blk, xviews_blk. cbv zeta.
    cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
      ubsan_halts.ZlibSpec.zmodel.InflateState.w_r UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.q_br
      UB.Spec.PngModel.Inflate.q_ob UB.Spec.PngModel.Inflate.q_z UB.Spec.PngModel.Inflate.q_in
      UB.Spec.PngModel.Inflate.q_out UB.Spec.PngModel.Inflate.q_ret ZBitsIn.br_in ZBitsIn.br_have
         ZBitsIn.br_next ZBitsIn.br_hold ZBitsIn.br_bits UB.Spec.PngModel.Inflate.o_buf UB.Spec.PngModel.Inflate.o_put
           UB.Spec.PngModel.Inflate.o_left ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
           ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put
         ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold
           ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in
           ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret].
    unfold ep_s, ep_c. rewrite Hai, Hao, Hepin, Hhold', Hbits.
    unfold sR, cR. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c].
    fields_cbn.
    unfold zstrm_rel in Hz.
    conjs.
    all: try solve [ reflexivity | assumption | (apply icr_hb; apply icr_hb; exact Hcore)
                   | (cbn [UB.Spec.PngModel.Inflate.s_tab UB.Spec.PngModel.Inflate.set_bits
                     UB.Spec.PngModel.Inflate.set_hold]; assumption)
                   | (apply (fclause_keep s); [exact Hflags | exact Hmh | reflexivity ..])
                   | (intros; split; assumption)
                   | (rewrite ?code_at_bits, ?code_at_hold, ?tbl_of_bits, ?tbl_of_hold;
                      cbn [UB.Spec.PngModel.Inflate.s_tab UB.Spec.PngModel.Inflate.set_bits
                        UB.Spec.PngModel.Inflate.set_hold]; assumption)
                   | (rewrite FoE; apply (arr_rel_narrow _ _ 0 N); [lia | lia | exact FrE])
                   | (apply fk_low_range; lia)
                   | exact Hbs
                   | (cbn [UB.Spec.PngModel.Inflate.s_win UB.Spec.PngModel.Inflate.set_bits
                     UB.Spec.PngModel.Inflate.set_hold]; exact Hwbyte) | lia ].
  - rewrite fepi_type, load_mkW. unfold Q0. rewrite q5_type by exact Ey_exit. fold Q0.
    rewrite Ey_bits, Ey_in, Ey_hold, Ey_ai, Ey_ao, Ey_out, Ey_buf.
    unfold icore, iw_rel, zstrm_rel, tviews_blk, xviews_blk. cbv zeta.
    cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
      ubsan_halts.ZlibSpec.zmodel.InflateState.w_r UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.q_br
      UB.Spec.PngModel.Inflate.q_ob UB.Spec.PngModel.Inflate.q_z UB.Spec.PngModel.Inflate.q_in
      UB.Spec.PngModel.Inflate.q_out UB.Spec.PngModel.Inflate.q_ret ZBitsIn.br_in ZBitsIn.br_have
         ZBitsIn.br_next ZBitsIn.br_hold ZBitsIn.br_bits UB.Spec.PngModel.Inflate.o_buf UB.Spec.PngModel.Inflate.o_put
           UB.Spec.PngModel.Inflate.o_left ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
           ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put
         ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold
           ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in
           ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret].
    unfold ep_s, ep_c. rewrite Hai, Hao, Hepin, Hhold', Hbits.
    unfold sR, cR. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c].
    fields_cbn.
    unfold zstrm_rel in Hz.
    conjs.
    all: try solve [ reflexivity | assumption
                   | (apply (icr_mode _ _ UB.Spec.PngModel.Inflate.M_TYPE); apply icr_hb; apply icr_hb; exact Hcore)
                   | (cbn [UB.Spec.PngModel.Inflate.s_tab UB.Spec.PngModel.Inflate.set_mode
                     UB.Spec.PngModel.Inflate.set_bits UB.Spec.PngModel.Inflate.set_hold]; assumption)
                   | (apply (fclause_keep s); [exact Hflags | exact Hmh | reflexivity ..])
                   | (intros; split; assumption)
                   | (rewrite ?code_at_mode, ?code_at_bits, ?code_at_hold, ?tbl_of_mode, ?tbl_of_bits,
                        ?tbl_of_hold; cbn [UB.Spec.PngModel.Inflate.s_tab UB.Spec.PngModel.Inflate.set_mode
                          UB.Spec.PngModel.Inflate.set_bits UB.Spec.PngModel.Inflate.set_hold]; assumption)
                   | (rewrite FoE; apply (arr_rel_narrow _ _ 0 N); [lia | lia | exact FrE])
                   | (apply fk_low_range; lia)
                   | exact Hbs
                   | (cbn [UB.Spec.PngModel.Inflate.s_win UB.Spec.PngModel.Inflate.set_mode
                     UB.Spec.PngModel.Inflate.set_bits UB.Spec.PngModel.Inflate.set_hold]; exact Hwbyte) | lia ].
Qed.

(* ------------------------------------------------------------------------- *)
(* The fast path                                                             *)
(* ------------------------------------------------------------------------- *)

(** RT's [if_model] by exit.  The [Qed] hazard of [UB.Spec.PngModel.InflateFast.if_step_unfold]'s note applies to
    [if_model] too: [unfold]ing it on the concrete [fast_args q] made the kernel hang at
    [Qed] (> 280 s).  Stated over an abstract [a] and rewritten with a [reflexivity]
    lemma, it checks at once. *)
Lemma if_model_eq : forall a, UB.Spec.PngModel.InflateFast.if_model a =
  match UB.Spec.PngModel.InflateFast.if_loop (S (Z.to_nat (UB.Spec.PngModel.InflateFast.f_end
    (UB.Spec.PngModel.InflateFast.if_ctx a) - UB.Spec.PngModel.InflateFast.f_out (UB.Spec.PngModel.InflateFast.if_st0
    a)))) (UB.Spec.PngModel.InflateFast.if_ctx a)
          (UB.Spec.PngModel.InflateFast.if_st0 a) with
  | Some (UB.Spec.PngModel.InflateFast.IfStop s')  => Some (UB.Spec.PngModel.InflateFast.if_finish
    (UB.Spec.PngModel.InflateFast.if_ctx a) s' UB.Spec.PngModel.InflateFast.ExLen)
  | Some (UB.Spec.PngModel.InflateFast.IfEob s')   => Some (UB.Spec.PngModel.InflateFast.if_finish
    (UB.Spec.PngModel.InflateFast.if_ctx a) s' UB.Spec.PngModel.InflateFast.ExType)
  | Some (UB.Spec.PngModel.InflateFast.IfBad s' m) => Some (UB.Spec.PngModel.InflateFast.if_finish
    (UB.Spec.PngModel.InflateFast.if_ctx a) s' (UB.Spec.PngModel.InflateFast.ExBad m))
  | Some (UB.Spec.PngModel.InflateFast.IfCont _)   => None
  | Some UB.Spec.PngModel.InflateFast.IfFuel       => None
  | None                  => None
  end.
Proof. intros a. reflexivity. Qed.

Lemma if_model_cases : forall a y, UB.Spec.PngModel.InflateFast.if_model a = Some y -> (forall m,
  UB.Spec.PngModel.InflateFast.y_exit y <> UB.Spec.PngModel.InflateFast.ExBad m) ->
  exists s', (UB.Spec.PngModel.InflateFast.if_loop (S (Z.to_nat (UB.Spec.PngModel.InflateFast.f_end
    (UB.Spec.PngModel.InflateFast.if_ctx a) - UB.Spec.PngModel.InflateFast.f_out (UB.Spec.PngModel.InflateFast.if_st0
    a)))) (UB.Spec.PngModel.InflateFast.if_ctx a)
                (UB.Spec.PngModel.InflateFast.if_st0 a) = Some (UB.Spec.PngModel.InflateFast.IfStop s') /\ y =
                  UB.Spec.PngModel.InflateFast.if_finish (UB.Spec.PngModel.InflateFast.if_ctx a) s'
                  UB.Spec.PngModel.InflateFast.ExLen)
          \/ (UB.Spec.PngModel.InflateFast.if_loop (S (Z.to_nat (UB.Spec.PngModel.InflateFast.f_end
            (UB.Spec.PngModel.InflateFast.if_ctx a) - UB.Spec.PngModel.InflateFast.f_out
            (UB.Spec.PngModel.InflateFast.if_st0 a)))) (UB.Spec.PngModel.InflateFast.if_ctx a)
                (UB.Spec.PngModel.InflateFast.if_st0 a) = Some (UB.Spec.PngModel.InflateFast.IfEob s') /\ y =
                  UB.Spec.PngModel.InflateFast.if_finish (UB.Spec.PngModel.InflateFast.if_ctx a) s'
                  UB.Spec.PngModel.InflateFast.ExType).
Proof.
  intros a y Hy Hnb. rewrite if_model_eq in Hy.
  destruct (UB.Spec.PngModel.InflateFast.if_loop (S (Z.to_nat (UB.Spec.PngModel.InflateFast.f_end
    (UB.Spec.PngModel.InflateFast.if_ctx a) - UB.Spec.PngModel.InflateFast.f_out (UB.Spec.PngModel.InflateFast.if_st0
    a)))) (UB.Spec.PngModel.InflateFast.if_ctx a)
              (UB.Spec.PngModel.InflateFast.if_st0 a)) as [[s'|s'|s'|s' m|]|]; try discriminate Hy.
  - injection Hy as <-. exists s'. left. split; reflexivity.
  - injection Hy as <-. exists s'. right. split; reflexivity.
  - injection Hy as <-. exfalso. exact (Hnb m eq_refl).
Qed.

(** [inflate_fast_sim] with the two facts it lacks (         N1-N3), both carried to the
    post-state. *)
Lemma inflate_fast_sim_x : forall w q y,
  icore w q -> tviews_blk w q -> xviews_blk w -> ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) <= 8 * ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) ->
  UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LEN ->
  6 <= ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q) -> 258 <= UB.Spec.PngModel.Inflate.o_left
    (UB.Spec.PngModel.Inflate.q_ob q) ->
  UB.Spec.PngModel.InflateFast.if_model (fast_args q) = Some y -> (forall m, UB.Spec.PngModel.InflateFast.y_exit y <>
    UB.Spec.PngModel.InflateFast.ExBad m) ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD (InflateFastU.inflate_fast
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w))) (fast_q5 q y)
  /\ tviews_blk (ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD (InflateFastU.inflate_fast
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w))) (fast_q5 q y)
  /\ xviews_blk (ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD (InflateFastU.inflate_fast
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w)))
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r
    (ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD (InflateFastU.inflate_fast
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w))))
     <= 8 * ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r
       (ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD (InflateFastU.inflate_fast
       (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w)))).
Proof.
  intros w q y Hc Ht Hx Hbn Hm H6 H258 Hy Hnb.
  destruct (fast_entry w q Hc Ht Hx Hbn Hm H6 H258) as (HX & HF0 & HR0 & Hg1 & Hg2 & Hfuel & HQ0).
  assert (Hwb : zbytes (UB.Spec.PngModel.InflateFast.f_window (UB.Spec.PngModel.InflateFast.if_ctx (fast_args q)))).
  { pose proof Hc as Hc'. unfold icore in Hc'. cbv zeta in Hc'.
    repeat match type of Hc' with _ /\ (_ /\ _) => apply proj2 in Hc' end. exact (proj1 Hc'). }
  assert (Hob : zbytes (UB.Spec.PngModel.InflateFast.f_buf (UB.Spec.PngModel.InflateFast.if_st0 (fast_args q)))).
  { pose proof Hc as Hc'. unfold icore in Hc'. cbv zeta in Hc'.
    repeat match type of Hc' with _ /\ (_ /\ _) => apply proj2 in Hc' end. exact (proj2 Hc'). }
  destruct (if_model_cases _ _ Hy Hnb) as (s' & [[Hl ->]|[Hl ->]]).
  - pose proof (fast_loop_bytes _ _ _ _ Hwb Hob Hl) as Hbs. cbn [bstep] in Hbs.
    pose proof (fl_loop _ _ _ _ HX _ _ _ _ _ HF0 HR0 Hg1 Hg2 Hfuel Hl) as HL.
    destruct HL as (fE & Hit & F' & R' & HQ & HO).
    exact (fast_post w q fE s' UB.Spec.PngModel.InflateFast.ExLen None Hc Ht Hx Hbn Hm H6 H258
             (or_introl (conj eq_refl eq_refl)) Hit F' R' HQ HO Hbs).
  - pose proof (fast_loop_bytes _ _ _ _ Hwb Hob Hl) as Hbs. cbn [bstep] in Hbs.
    pose proof (fl_loop _ _ _ _ HX _ _ _ _ _ HF0 HR0 Hg1 Hg2 Hfuel Hl) as HL.
    destruct HL as (fE & Hit & F' & R' & HQ & HO).
    exact (fast_post w q fE s' UB.Spec.PngModel.InflateFast.ExType (Some (ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE,
      None)) Hc Ht Hx Hbn Hm H6 H258
             (or_intror (conj eq_refl eq_refl)) Hit F' R' HQ HO Hbs).
Qed.

(** [IInv.tent] carries [xent], so [tviews_blk] gives [xviews_blk]. *)
Lemma xviews_of_tviews : forall w q, tviews_blk w q -> xviews_blk w.
Proof.
  intros w q [Hl Hd]. split.
  - exact (xview_of_tview _ _ _ _ (tent_xent KLens) Hl).
  - exact (xview_of_tview _ _ _ _ (tent_xent KDists) Hd).
Qed.

(** The fast path, up to the [set_back] that LEN does after it on an end of block.  A
    corollary of [inflate_fast_sim_x]: [icore] gives [ir_bits <= 8 * ir_next] and [tent]
    gives [xviews_blk] (         N1-N3, adopted in IInv). *)
Lemma inflate_fast_sim : forall w q y,
  icore w q -> tviews_blk w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LEN ->
  6 <= ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q) -> 258 <= UB.Spec.PngModel.Inflate.o_left
    (UB.Spec.PngModel.Inflate.q_ob q) ->
  UB.Spec.PngModel.InflateFast.if_model (fast_args q) = Some y -> (forall m, UB.Spec.PngModel.InflateFast.y_exit y <>
    UB.Spec.PngModel.InflateFast.ExBad m) ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD (InflateFastU.inflate_fast
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w))) (fast_q5 q y)
  /\ tviews_blk (ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD (InflateFastU.inflate_fast
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w))) (fast_q5 q y).
Proof.
  intros w q y Hc Ht Hm H6 H258 Hy Hnb.
  assert (Hbn : ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) <= 8 *
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)).
  { pose proof Hc as Hc'. unfold icore in Hc'. cbv zeta in Hc'.
    destruct Hc' as (_ & _ & _ & _ & Hbn & _). exact Hbn. }
  destruct (inflate_fast_sim_x w q y Hc Ht (xviews_of_tviews w q Ht) Hbn Hm H6 H258 Hy Hnb)
    as (Hc' & Ht' & _ & _).
  split; [exact Hc' | exact Ht'].
Qed.

End RtBudS.
