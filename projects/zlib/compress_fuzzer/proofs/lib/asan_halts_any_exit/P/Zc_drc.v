(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2027-01: 8 lemmas that no proof uses are taken out. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefZApi ZApiInst ZApiInstC.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState Inflate HarnessSmall InflateCall.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition cint (v : Z) : Prop := - 2^31 <= v < 2^31.

Definition drc4 (rc : Z) : Prop := rc = Z_OK \/ rc = Z_STREAM_END \/ rc = Z_STREAM_ERROR \/ rc = Z_BUF_ERROR.

Lemma zic_rc : forall inp x aout ok, cint (snd (zic_inflate inp x aout ok)).
Proof.
  intros inp x aout ok. unfold zic_inflate, cint.
  pose proof (inflate_p_rc_range (wans ok) (iz_s x) (mkZCall inp aout (iz_z x)) Z_NO_FLUSH) as H.
  destruct (inflate_p _ _ _ _) as [[s' zr] asked]. cbn [fst snd] in *. exact H.
Qed.
