(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.U.IBrClosedU - the U twin (UBSan round-trip image RtImageU) of plain live                 (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(* unit-d            (M0 inflate bridge): the rt_inflate arm with its model facts discharged. NEW file. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanAgrees.M0J.IBrRTU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanAgrees.M0J.IBrRT2U.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.IBrFacts.
Open Scope Z_scope.

Section C.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Theorem rt_inflate_closed : forall (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool) (istk : Z),
  istk = Z_INFLATE_STACK -> rt_inflate_specU cu u2win istk.
Proof. intros cu u2win istk H. exact (rt_inflate_br cu u2win istk H zfacts_proof). Qed.
End C.
