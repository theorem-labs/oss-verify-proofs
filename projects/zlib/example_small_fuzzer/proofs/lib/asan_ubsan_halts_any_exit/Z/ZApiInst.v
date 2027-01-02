(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require ZApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ZProg ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateLz DeflateBlk Deflate.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.Trees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ZProg OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ZIface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.DeflateState OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.Trees OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.DeflateLz OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.DeflateBlk OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require InflateState Inftrees InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Inflate HarnessSmall.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InflateState OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.Inftrees OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InflateFast OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InflateArms OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.Inflate OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.HarnessSmall.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Record dstream : Type := mkDZ { dz_s : deflate_state; dz_z : zstrm }.

(* [comment removed for export] *)
Definition dinit0 : option (option deflate_state * ZRet) := dinit_run (dchs (fun _ => g0)) zstrm0.
Definition ds_dummy : deflate_state := ds_of_oracle g0 0%N (cstrm_of_call (zc_none zstrm0)).
Definition ds0 : deflate_state := match dinit0 with Some (Some s, _) => s | _ => ds_dummy end.
Definition dz0 : zstrm := match dinit0 with Some (_, zr) => zr_strm zr | None => zstrm0 end.

Definition zd_init : dstream := mkDZ ds0 dz0.

(* [comment removed for export] *)
Definition zd_zcall (d : list Z) (x : dstream) (ain aout : Z) : ZCall :=
  mkZCall (zfirstn ain (zskipn (zs_total_in (dz_z x)) d)) aout (dz_z x).

Definition zd_deflate (d : list Z) (x : dstream) (ain aout flush : Z) : dstream * Z * Z * list Z * Z :=
  let zc := zd_zcall d x ain aout in
  let '(s', zr) := deflate_m (dz_s x) zc flush in
  (mkDZ s' (zr_strm zr), zlength (zc_input zc) - zr_consumed zr, aout - zlength (zr_output zr), zr_output zr, zr_rc zr).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record istream : Type := mkIZ { iz_s : inflate_state; iz_z : zstrm }.

Definition iinit0 : option (option inflate_state * ZRet) := iinit_run [Some (5%N, g0)] zstrm0.
Definition is_dummy : inflate_state := is_of_oracle (iv_lay ivar_ref) g0 0%N.
Definition is0 : inflate_state := match iinit0 with Some (Some s, _) => s | _ => is_dummy end.
Definition iz0 : zstrm := match iinit0 with Some (_, zr) => zr_strm zr | None => zstrm0 end.

Definition zi_init : istream := mkIZ is0 iz0.

Definition zi_zcall (c : list Z) (x : istream) (ain aout : Z) : ZCall :=
  mkZCall (zfirstn ain (zskipn (zs_total_in (iz_z x)) c)) aout (iz_z x).

(* [comment removed for export] *)
Definition wans (ok : bool) : option (blk * (Z -> Z)) := if ok then Some (6%N, g0) else None.

Definition zi_inflate (c : list Z) (x : istream) (ain aout : Z) (ok : bool) : istream * Z * Z * list Z * Z :=
  let zc := zi_zcall c x ain aout in
  let '((s', zr), _) := inflate_p (wans ok) (iz_s x) zc Z_NO_FLUSH in
  (mkIZ s' (zr_strm zr), zlength (zc_input zc) - zr_consumed zr, aout - zlength (zr_output zr), zr_output zr, zr_rc zr).

(* [comment removed for export] *)
Definition zi_wants_window (c : list Z) (x : istream) : bool :=
  snd (inflate_p (wans true) (iz_s x) (zi_zcall c x 1 1) Z_NO_FLUSH).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition zinst : ZApi.zapi :=
  ZApi.mkZapi dstream istream compressBound_m
    5968 65536 65536 65536 65536 7176 32768
    zd_init (fun x => zs_total_in (dz_z x)) (fun x => zs_total_out (dz_z x)) zd_deflate (fun x => dend_rc (dz_s x))
    zi_init (fun x => zs_total_in (iz_z x)) (fun x => zs_total_out (iz_z x)) zi_wants_window zi_inflate (fun x => iend_rc (iz_s x)).
