(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry P4 (          ): W5B/A/Z_dimgA.v from live:BOA/Z_dimgA.v, source md5                                 , moved md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* reloc-p4gzb 6c5c31c02e1b862137e4f106b07bbc96 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtSymsB. Local Notation symaddr x :=
  ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_SEGTOP : Z := 0x5ff000.
Definition ZA_ZCALLOC : Z := 0x94fe4.
Definition ZA_ZCFREE : Z := 0x94ff4.
Definition ZA_SL_DESC : Z := 0xc0fe0.
Definition ZA_SD_DESC : Z := 0xc1020.
Definition ZA_SBL_DESC : Z := 0xc1060.
Definition ZA_ERRMSG_PTRS : list Z := [(symaddr (RtSymsB.sec_rodata + 0x10f60)); (symaddr (RtSymsB.sec_rodata + 0x10f80)); (symaddr (RtSymsB.sec_rodata + 0x10fa0)); (symaddr (RtSymsB.sec_rodata + 0x10fc0)); (symaddr (RtSymsB.sec_rodata + 0x10fe0)); (symaddr (RtSymsB.sec_rodata + 0x11000)); (symaddr (RtSymsB.sec_rodata + 0x11020)); (symaddr (RtSymsB.sec_rodata + 0x11060)); (symaddr (RtSymsB.sec_rodata + 0x11080)); (symaddr (RtSymsB.sec_rodata + 0x10fa0))].

Definition haI : dimg := mkDimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_SL_DESC ZA_SD_DESC ZA_SBL_DESC ZA_ERRMSG_PTRS.

Definition ZA_GOT_LIB : Z := 0xc1668.

Definition ZA_STATUS_MASK : Z := 0x103c8.
