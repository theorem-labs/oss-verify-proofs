(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.RtcaClosedV — RC_CA and the deflate DONOR at RTCA, CLOSED (              ,           ).  NEW.
    W5D/RtcaRCV at AF := unit-d W5D/RtcArtA.rtca_art_facts (                 ):
    - [rtca_contractsV : rt_contractsV RTCA];
    - [rtca_deflate_donor : DAA_Stmt4.deflate_in_cpsG4 RTCA]. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcArtA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcaRCV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.G.DAA_Stmt4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
#[local] Existing Instance harness_allocator.

Section RtcaClosed.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RTCA := (@RTCA CE__ AR__ LAY).

Theorem rtca_contractsV : rt_contractsV RTCA.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcaRCV.rtca_contractsV_of
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArtA.rtca_art_facts).
Qed.

Theorem rtca_deflate_donor :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.G.DAA_Stmt4.deflate_in_cpsG4 RTCA.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcaRCV.rtca_deflate_donor_of
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArtA.rtca_art_facts).
Qed.
End RtcaClosed.
