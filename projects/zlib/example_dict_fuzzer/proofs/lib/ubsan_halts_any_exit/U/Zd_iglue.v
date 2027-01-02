(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApiD ZHarnessD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inflate HarnessSmall
  ZApiInst ZApiInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zg_zlib_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma zdrop_zskipn : forall n (l : list Z), Prelim.zdrop n l = ZIface.zskipn n l.
Proof. reflexivity. Qed.

Lemma zi_inflate_of_zid : forall (c : list Z) (x : istream) (ain aout : Z) (ok : bool),
  ZApiInst.zi_inflate c x ain aout ok =
  (let inp := ZIface.zfirstn ain (ZIface.zskipn (zs_total_in (iz_z x)) c) in
   let '(x', consumed, bs, rc) := zid_inflate inp x aout ok in
   (x', ZIface.zlength inp - consumed, aout - ZIface.zlength bs, bs, rc)).
Proof.
  intros c x ain aout ok. unfold ZApiInst.zi_inflate, zid_inflate, zi_zcall. cbv zeta.
  destruct (inflate_p (wans ok) (iz_s x) _ Z_NO_FLUSH) as [[s' zr] b]. reflexivity.
Qed.

Lemma zi_wantsG_of_zid : forall (c : list Z) (x : istream) (ain aout : Z),
  zi_wantsG c x ain aout = zid_wants_window (ZIface.zfirstn ain (ZIface.zskipn (zs_total_in (iz_z x)) c)) x aout.
Proof. intros. reflexivity. Qed.
