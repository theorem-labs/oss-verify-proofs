(** * W5D.RtcaRCV — RC_CA : rt_contractsV RTCA and the deflate donor at RTCA, given art_facts RTCA
      (              ,           ;                   RTC for the zlib call).  NEW.
    [rtca_contractsV_of AF] := mkRTCV over:
    - rcv_asan_memcpy / rcv_asan_memset: W5D/RtcaLiftV (I_lift2V at RTCA, given AF);
    - rcv_stack_malloc_1: unit-d W5D/RtcSmA.rtca_stack_malloc_1V (                , unconditional);
    - rcv_facts: AF itself (       W5AB/RTC_art, with unit-d if the TL so rules).
    [rtca_deflate_donor_of AF] := W5AR/G/DAA_Closed4.deflate_in_closedG4 RTCA (rtca_contractsV_of AF): the DONOR of
    my deflate twin                 at RT := RTCA.  Once art_facts RTCA is a closed theorem, both close. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcSmA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaLiftV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.DAA_Stmt4.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.DAA_Closed4.
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)

Section RtcaRC.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RTCA := (@RTCA CE__ AR__ LAY).

Theorem rtca_contractsV_of : art_facts RTCA -> rt_contractsV RTCA.
Proof.
  intro AF.
  exact (mkRTCV RTCA (rtca_asan_memcpyV AF) (rtca_asan_memsetV AF) rtca_stack_malloc_1V AF).
Qed.

Theorem rtca_deflate_donor_of : art_facts RTCA ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.DAA_Stmt4.deflate_in_cpsG4 RTCA.
Proof.
  intro AF.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.DAA_Closed4.deflate_in_closedG4 RTCA (rtca_contractsV_of AF)).
Qed.
End RtcaRC.
