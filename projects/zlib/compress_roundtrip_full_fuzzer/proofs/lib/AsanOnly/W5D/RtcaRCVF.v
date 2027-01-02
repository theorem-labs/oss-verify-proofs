(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.RtcaRCVF — the deflate donor at RTCA with NO credit spent (              ,           ; the fake-frame fix,
      leaf spec r5).  NEW.  [rtca_deflate_donorF_of AF] := W5AR/G/DAA_Stmt4F.deflate_in_closedG4F at RTCA over
      W5D/RtcaLiftV's memcpy / memset (given AF), W5D/RtcSmAF.rtca_stack_malloc_1VF (the free frame) and AF itself:
      the twin of                                   with the spend 0.  Once art_facts RTCA is closed, it closes. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtcSmAF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtcaLiftV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AR.G.DAA_Stmt4F.

Section RtcaRCF.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RTCA := (@RTCA CE__ AR__ LAY).

Theorem rtca_deflate_donorF_of : art_facts RTCA ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.G.DAA_Stmt4F.deflate_in_cpsG4F RTCA.
Proof.
  intro AF.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.G.DAA_Stmt4F.deflate_in_closedG4F RTCA
           (rtca_asan_memcpyV AF) (rtca_asan_memsetV AF) rtca_stack_malloc_1VF AF).
Qed.
End RtcaRCF.
