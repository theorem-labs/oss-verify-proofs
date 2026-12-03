(** * ZL2W.RtcaDonorFB — the B deflate K's DONOR at W5E's RTCA (            ,           ;           s3;       's
             witness finding on bx-r4).  NEW.
    RtDeflBXJK's DONOR is W5BR/G/DAA_Stmt4FB.deflate_in_cpsG4FB RT (route (W)). Its closed source deflate_in_closedG4FB
    needs stack_malloc_contractVF RT 1, false at RTBA (class-5 frames only) and proved at W5E's RTCA. This is the B twin
    of A's W5D/RtcaRCVF.rtca_deflate_donorF_of: one application of deflate_in_closedG4FB to live W5E's RTCA records,
    memcpy / memset (W5E/RtcaLiftV, under AF), the free stack_malloc 1 (W5E/RtcSmAF) and AF itself. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVF.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArtA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcaLiftV OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcSmAF.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.DAA_Stmt4FB.

Section RtcaDonorFB.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTCA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.RTCA CE__ AR__ LAY).

(** with AF given (the form RtDeflBXJK's tops close against) *)
Theorem rtca_deflate_donorFB_of : art_facts RTCA ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.DAA_Stmt4FB.deflate_in_cpsG4FB RTCA.
Proof.
  intros AF.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.DAA_Stmt4FB.deflate_in_closedG4FB RTCA
           (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcaLiftV.rtca_asan_memcpyV CE__ AR__ LAY AF)
           (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcaLiftV.rtca_asan_memsetV CE__ AR__ LAY AF)
           (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcSmAF.rtca_stack_malloc_1VF CE__ AR__ LAY)
           AF).
Qed.

(** closed: AF by unit-d's W5E/RtcArtA *)
Theorem rtca_deflate_donorFB :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.DAA_Stmt4FB.deflate_in_cpsG4FB RTCA.
Proof. exact (rtca_deflate_donorFB_of (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArtA.rtca_art_facts CE__ AR__ LAY)). Qed.
End RtcaDonorFB.
