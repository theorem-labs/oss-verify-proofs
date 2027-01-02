(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2Top64S — the transported decompress top, STATEMENT ONLY (pc-inflate,           ;        (C) design,
               ). NEW.

    [Z1SMALL64 p]: live Z2IH2's z1_small (l.76-84) at the 64 class: a J1 session whose compressed stream has at most
    2^64 - 6 bytes and whose data with one harness piece of room stays below 2^64, fed from the zero-junk handle at any
    windowBits the harness agreement allows, in pieces of at most RT_PIECE_MAX room each, answers only OK / BUF_ERROR /
    STREAM_END, writes a prefix of the data, and at STREAM_END has written all of it with all input used.

    Stated over LIVE types (ziopF, zrun, zfed, iW, J1Frame, rt_iwb_ok). It is what the (C) transport proves from the
    UB world (UB.ZL2.Z1fW0d.z1_w0_64 and UB.ZL2.Z1fZ31.Z1A_closedz64, read through the session agreement); until then
    it is a Section hypothesis of the IH64       (ZL2/ZzIH64Probe), the rider of the                lock.

    r2 (pc-inflate,           , G4 of the long-stream lift,           (ii)):
    - r1 (be26eae9) Z1SMALL64 is FALSE as stated. It has no feeding discipline, so a session may hand one call 2^32 - 4
      input bytes or more (one piece of a long stream), and live zstep (I4bRun l.25) answers Z_STREAM_ERROR there:
      izc_ok (GzI/IRealS l.66) asks for less than 2^32 - 4. Live z1_small does not meet it: its small asks
      |enc| <= 2^32 - 6. r2 appends zfeed_ok, the zrun form of RtGlueIface ifeed_ok (pieces of at most RT_PIECE_MAX
      bytes, a new piece only when the unread input is empty), after the run premise; every r1 premise keeps its
      position.
    - r2 adds Z1ALL, the every-size statement: Z1SMALL64 without the bound on enc. The (C) transport proves Z1ALL
      (the UB tops hold at every budget instance, the consumer picks rt_bud := max (2^64) (|enc| + 6)), and
      Z1SMALL64 follows (z1all_small64). r9 IH2P carries ifeed_ok, so its consumers discharge zfeed_ok
      (ZL2/ZzIH64Probe r2). *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.RtLoop
  Core.ZL2.RtGlueIface Core.ZL2.I3Init Core.ZL2.I4bRun.
Import ListNotations.
Local Open Scope Z_scope.

(** The harness feeding discipline at the zero-junk handle (r2). *)
Definition zfeed_ok {ptr : Type} (p : ptr) (iwb : Z) (ops : list (@ziopF ptr)) : Prop :=
  Forall (fun o => zlength (zf_extra o) <= RT_PIECE_MAX) ops
  /\ (forall ops1 o ops2, ops = ops1 ++ o :: ops2 -> zf_extra o <> [] ->
        snd (fst (fst (zrun ivar_ref (iW [] p iwb) [] ops1))) = []).

Definition Z1SMALL64 {ptr : Type} (p : ptr) : Prop :=
  forall f w enc X iwb (ops : list (@ziopF ptr)) i' u codes outs,
    zlength enc <= 2 ^ 64 - 6 -> zlength X + RT_PIECE_MAX < 2 ^ 64 ->
    J1Frame f w enc X -> rt_iwb_ok f w iwb ->
    (exists rest, zfed ops ++ rest = enc) ->
    Forall (fun o => 0 < zf_ao o <= RT_PIECE_MAX) ops ->
    Forall (fun o => zf_alloc o <> None) ops ->
    zrun ivar_ref (iW [] p iwb) [] ops = (i', u, codes, outs) ->
    zfeed_ok p iwb ops ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = X)
    /\ (In Z_STREAM_END codes -> outs = X /\ u = [] /\ zfed ops = enc).

(** r2: every size (no bound on enc). *)
Definition Z1ALL {ptr : Type} (p : ptr) : Prop :=
  forall f w enc X iwb (ops : list (@ziopF ptr)) i' u codes outs,
    zlength X + RT_PIECE_MAX < 2 ^ 64 ->
    J1Frame f w enc X -> rt_iwb_ok f w iwb ->
    (exists rest, zfed ops ++ rest = enc) ->
    Forall (fun o => 0 < zf_ao o <= RT_PIECE_MAX) ops ->
    Forall (fun o => zf_alloc o <> None) ops ->
    zrun ivar_ref (iW [] p iwb) [] ops = (i', u, codes, outs) ->
    zfeed_ok p iwb ops ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = X)
    /\ (In Z_STREAM_END codes -> outs = X /\ u = [] /\ zfed ops = enc).

Lemma z1all_small64 : forall (ptr : Type) (p : ptr), Z1ALL p -> Z1SMALL64 p.
Proof.
  intros ptr p H f w enc X iwb ops i' u codes outs _ HX HJ Hrt Hf Hao Ha Er Hfeed.
  exact (H f w enc X iwb ops i' u codes outs HX HJ Hrt Hf Hao Ha Er Hfeed).
Qed.
