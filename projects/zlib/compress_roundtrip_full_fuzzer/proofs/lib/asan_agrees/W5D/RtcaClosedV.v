(** * W5D.RtcaClosedV — RC_CA and the deflate DONOR at RTCA, CLOSED (              ,           ).  NEW.
    W5D/RtcaRCV at AF := unit-d W5D/RtcArtA.rtca_art_facts (                 ):
    - [rtca_contractsV : rt_contractsV RTCA];
    - [rtca_deflate_donor : DAA_Stmt4.deflate_in_cpsG4 RTCA]. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArtA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaRCV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.DAA_Stmt4.
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)

Section RtcaClosed.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RTCA := (@RTCA CE__ AR__ LAY).

Theorem rtca_contractsV : rt_contractsV RTCA.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaRCV.rtca_contractsV_of
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArtA.rtca_art_facts).
Qed.

Theorem rtca_deflate_donor : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.DAA_Stmt4.deflate_in_cpsG4 RTCA.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaRCV.rtca_deflate_donor_of
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArtA.rtca_art_facts).
Qed.
End RtcaClosed.
