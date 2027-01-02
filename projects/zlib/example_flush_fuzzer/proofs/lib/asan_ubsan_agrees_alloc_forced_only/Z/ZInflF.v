(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate HarnessSmall ZApiInst.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition zi_inflateF (c : list Z) (x : istream) (ain aout : Z) (ok : bool) (flush : Z) : istream * Z * Z * list Z * Z :=
  let zc := zi_zcall c x ain aout in
  let '((s', zr), _) := inflate_p (wans ok) (iz_s x) zc flush in
  (mkIZ s' (zr_strm zr), zlength (zc_input zc) - zr_consumed zr, aout - zlength (zr_output zr), zr_output zr, zr_rc zr).

Definition zi_wantsF (c : list Z) (x : istream) (ain aout flush : Z) : bool :=
  snd (inflate_p (wans true) (iz_s x) (zi_zcall c x ain aout) flush).

Lemma zi_inflateF_0 : forall c x ain aout ok, zi_inflateF c x ain aout ok Z_NO_FLUSH = zi_inflate c x ain aout ok.
Proof. reflexivity. Qed.
