(** * W5D.RtcaRCVF — the deflate donor at RTCA with NO credit spent (              ,           ; the fake-frame fix,
      leaf spec r5).  NEW.  [rtca_deflate_donorF_of AF] := W5AR/G/DAA_Stmt4F.deflate_in_closedG4F at RTCA over
      W5D/RtcaLiftV's memcpy / memset (given AF), W5D/RtcSmAF.rtca_stack_malloc_1VF (the free frame) and AF itself:
      the twin of                                   with the spend 0.  Once art_facts RTCA is closed, it closes. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVF.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcSmAF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaLiftV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.DAA_Stmt4F.
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)

Section RtcaRCF.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RTCA := (@RTCA CE__ AR__ LAY).

Theorem rtca_deflate_donorF_of : art_facts RTCA ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.DAA_Stmt4F.deflate_in_cpsG4F RTCA.
Proof.
  intro AF.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.DAA_Stmt4F.deflate_in_closedG4F RTCA
           (rtca_asan_memcpyV AF) (rtca_asan_memsetV AF) rtca_stack_malloc_1VF AF).
Qed.
End RtcaRCF.
