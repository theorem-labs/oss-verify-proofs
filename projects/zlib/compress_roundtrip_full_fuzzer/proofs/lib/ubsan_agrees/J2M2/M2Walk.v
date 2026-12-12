(** * J2M2.M2Walk — M2's two walks closed, and the marker calls without premises (J2-M2, RT side;             ,
                )

    [SlowShortSpec] / [FastShortSpec] are M2ShortW's / M2ShortF's short walks, with [ins_small] read out of M2's
    open state; so [SlowWalkSpec] / [FastWalkSpec] hold (M2WalkS / M2CallF), and a flush-marker call from M2's open
    state at a slow or fast configuration ends open, never at Z_STREAM_END ([m2_marker_call_slow_ok],
    [m2_marker_call_fast_ok]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Checksum plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Bits plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.DeflateSpec plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees
  plain_halts.Spec.PngModel.StreamPos plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.DeclIface plain_halts.SwWin plain_halts.SwFill plain_halts.SwTally plain_halts.SwChain plain_halts.SwLm plain_halts.SwInv plain_halts.SwEv plain_halts.SwStep plain_halts.SwDrain plain_halts.SwPend
  plain_halts.ZRTreeState plain_halts.ZREvSnap plain_halts.DfArm plain_halts.DfFast plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.J2M2.M2Ledger plain_halts.J2M2.M2Pend plain_halts.J2M2.M2Inv ubsan_agrees.J2M2.M2Open plain_halts.J2M2.M2Small ubsan_agrees.J2M2.M2CallS ubsan_agrees.J2M2.M2CallF ubsan_agrees.J2M2.M2WalkS ubsan_agrees.J2M2.M2RunS ubsan_agrees.J2M2.M2RunF ubsan_agrees.J2M2.M2ShortW ubsan_agrees.J2M2.M2ShortF.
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
