(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DinvW — M0 deflate (              ,           , NEW): the zlib between-call invariant [dinvw].

    gzio's [GzDA.Br_pat.dinv] with its pattern [PATG4] (a gzip stream: wrap 2) replaced by             's
    [ZL2D3.Dp4_pat.PATG4w] (a zlib stream: wrap 1, or -1 once the trailer is out), every other conjunct in the same
    position: the kit's [DD], the sizes deflateInit2_(level, 8, 15, 8, strategy) gives at 15 / 8, and the stream's
    own fields in range.  [dinvqw] adds gzio's mode-wise [QZ] (Br_qzd), which reads no wrapper. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflateRel
  ubsan_halts.Z.RefDeflSafeLF ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.BoundFw ubsan_halts.Z.DeflPat2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.Br_qzd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Dp4_pat.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** what a zlib stream's deflate state keeps between calls (gzio's [dinv] at [PATG4w]) *)
Definition dinvw (ds : deflate_state) : Prop :=
  DD ds /\ PATG4w ds /\ ds_w_size ds = 32768 /\ ds_hash_size ds = 32768 /\ ds_lit_bufsize ds = 16384
  /\ zstrm_okP (zstrm_of_cs (ds_strm ds)).

Definition dinvqw (s : deflate_state) : Prop := dinvw s /\ QZ s.

Lemma dinvqw_zok : forall x, dinvqw x -> zstrm_okP (zstrm_of_cs (ds_strm x)).
Proof. intros x ((_ & _ & _ & _ & _ & Z) & _). exact Z. Qed.
