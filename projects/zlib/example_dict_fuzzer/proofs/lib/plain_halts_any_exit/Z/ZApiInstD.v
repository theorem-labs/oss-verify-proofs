(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZApiD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import InflateArms Inflate HarnessSmall ZApiInst ZInflDict HarnessDict.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition zdd_init (p : Z) : dstream := mkDZ (dsD p) (dzD p).

Definition zdd_setdict (x : dstream) (dict : list Z) : dstream * Z :=
  let '(s', zr) := deflateSetDictionary_m (dz_s x) (zc_none (dz_z x)) dict in (mkDZ s' (zr_strm zr), zr_rc zr).

Definition zdd_bound (x : dstream) (sourceLen : Z) : Z := deflateBound_m (dz_s x) sourceLen.

Definition zdd_adler (x : dstream) : Z := zs_adler (dz_z x).

Definition zdd_deflate (inp : list Z) (x : dstream) (aout flush : Z) : dstream * Z * list Z * Z :=
  let '(s', zr) := deflate_m (dz_s x) (mkZCall inp aout (dz_z x)) flush in
  (mkDZ s' (zr_strm zr), zr_consumed zr, zr_output zr, zr_rc zr).

Definition zid_inflate (inp : list Z) (x : istream) (aout : Z) (ok : bool) : istream * Z * list Z * Z :=
  let '(r, _) := inflate_p (wans ok) (iz_s x) (mkZCall inp aout (iz_z x)) Z_NO_FLUSH in
  let '(s', zr) := r in
  (mkIZ s' (zr_strm zr), zr_consumed zr, zr_output zr, zr_rc zr).

Definition zid_wants_window (inp : list Z) (x : istream) (aout : Z) : bool :=
  snd (inflate_p (wans true) (iz_s x) (mkZCall inp aout (iz_z x)) Z_NO_FLUSH).

Definition zinstD : zapiD :=
  mkZapiD dstream istream
    zdd_init zdd_setdict zdd_bound zdd_adler zdd_deflate (fun x => dend_rc (dz_s x))
    zi_init (fun x => zs_total_out (iz_z x)) (fun x => zs_adler (iz_z x)) zid_wants_window zid_inflate
    zi_setdict_asks zi_setdict (fun x => iend_rc (iz_s x)).
