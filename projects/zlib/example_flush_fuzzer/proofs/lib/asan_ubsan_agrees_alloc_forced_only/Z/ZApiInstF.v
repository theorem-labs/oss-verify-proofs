(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require ZApiF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateState Inftrees InflateFast InflateArms Inflate HarnessSmall ZApiInst
  HarnessCompress ZApiInstC ZInflF InflateSync ZSyncInst.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition zinstF : ZApiF.zapiF :=
  ZApiF.mkZapiF dstream istream compressBound_m
    5968 65536 65536 65536 65536 7176 32768
    (zdc_init (-1)) (fun x => zs_total_in (dz_z x)) (fun x => zs_total_out (dz_z x)) zd_deflate (fun x => dend_rc (dz_s x))
    zi_init (fun x => zs_total_in (iz_z x)) (fun x => zs_total_out (iz_z x)) zi_wantsF zi_inflateF zi_sync
    (fun x => iend_rc (iz_s x)).
