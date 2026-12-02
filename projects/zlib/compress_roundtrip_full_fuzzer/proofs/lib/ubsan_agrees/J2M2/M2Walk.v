(** * J2M2.M2Walk — M2's two walks closed, and the marker calls without premises (J2-M2, RT side;             ,
                )

    [SlowShortSpec] / [FastShortSpec] are M2ShortW's / M2ShortF's short walks, with [ins_small] read out of M2's
    open state; so [SlowWalkSpec] / [FastWalkSpec] hold (M2WalkS / M2CallF), and a flush-marker call from M2's open
    state at a slow or fast configuration ends open, never at Z_STREAM_END ([m2_marker_call_slow_ok],
    [m2_marker_call_fast_ok]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require Import
  DeclIface SwWin SwFill SwTally SwChain SwLm SwInv SwEv SwStep SwDrain SwPend
  ZRTreeState ZREvSnap DfArm DfFast RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.J2M1 Require Import M1Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.J2M2 Require Import
  M2Ledger M2Pend M2Inv M2Open M2Small M2CallS M2CallF M2WalkS M2RunS M2RunF M2ShortW M2ShortF.
Import ListNotations.
Local Open Scope Z_scope.

Theorem slow_short_spec : SlowShortSpec.
Proof.
  intros wbits s fed hdr its slid Ins toks f Hw Hslow Hf Hins.
  pose proof Hw as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsm).
  exact (slow_short_walk wbits s fed hdr its slid Ins toks f Hw Hsm Hslow Hf Hins).
Qed.

Theorem fast_short_spec : FastShortSpec.
Proof.
  intros wbits s fed hdr its slid Ins toks f Hw Hfast Hf Hins.
  pose proof Hw as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsm).
  exact (fast_short_walk wbits s fed hdr its slid Ins toks f Hw Hsm Hfast Hf Hins).
Qed.

Theorem slow_walk_ok : SlowWalkSpec.
Proof. exact (slow_walk_spec slow_short_spec). Qed.

Theorem fast_walk_ok : FastWalkSpec.
Proof. exact (fast_walk_spec fast_short_spec). Qed.

Theorem m2_marker_call_slow_ok : forall wbits t fed extra ao f c t1,
  m2_open wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> mk_flush2 f ->
  cfg_func (dg_level (d_cfg t)) = DfSlow ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m2_open wbits t1 (fed ++ extra) /\ c <> Z_STREAM_END.
Proof. exact (m2_marker_call_slow slow_walk_ok). Qed.

Theorem m2_marker_call_fast_ok : forall wbits t fed extra ao f c t1,
  m2_open wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> mk_flush2 f ->
  cfg_func (dg_level (d_cfg t)) = DfFast ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m2_open wbits t1 (fed ++ extra) /\ c <> Z_STREAM_END.
Proof. exact (m2_marker_call_fast fast_walk_ok). Qed.
