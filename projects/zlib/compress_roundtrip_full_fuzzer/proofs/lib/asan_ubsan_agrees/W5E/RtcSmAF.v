(** * W5E.RtcSmAF — the credit-free stack_malloc contracts at        RTCA (              ,           ;           s1 and
           s1: FIX W5B/A).  NEW.  [stack_malloc_contractVF] (W5B/A/RT_ifaceVF: no credit premise, the credit
    unchanged) for k = 0 / 1 / 2 at RTCA, as unit-d W5D/RtcSmA (           W5E carry) does the old ones: W5BB/RTC_smVF.rtx_stack_malloc_kVF
    at XI := RtcSmA.XI_CA (lay_link /\ drv_consts), kept across a push by RtcSmA.XI_CA_keep. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_fs_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTC_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTC_smVF.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcSmA.
Import ListNotations.
Open Scope Z_scope.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.

Section RTCAsmF.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Context {LAY : layoutA}.

Theorem rtca_stack_malloc_0VF : stack_malloc_contractVF (@RTCA CE__ AR__ LAY) 0.
Proof. exact (rtx_stack_malloc_0VF (@XI_CA CE__ AR__ LAY) (@XI_CA_keep CE__ AR__ LAY)). Qed.

Theorem rtca_stack_malloc_1VF : stack_malloc_contractVF (@RTCA CE__ AR__ LAY) 1.
Proof. exact (rtx_stack_malloc_1VF (@XI_CA CE__ AR__ LAY) (@XI_CA_keep CE__ AR__ LAY)). Qed.

Theorem rtca_stack_malloc_2VF : stack_malloc_contractVF (@RTCA CE__ AR__ LAY) 2.
Proof. exact (rtx_stack_malloc_2VF (@XI_CA CE__ AR__ LAY) (@XI_CA_keep CE__ AR__ LAY)). Qed.

End RTCAsmF.
