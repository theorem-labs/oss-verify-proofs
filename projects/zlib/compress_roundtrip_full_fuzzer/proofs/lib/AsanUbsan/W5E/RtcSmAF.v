(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5E.RtcSmAF — the credit-free stack_malloc contracts at        RTCA (              ,           ;           s1 and
           s1: FIX W5B/A).  NEW.  [stack_malloc_contractVF] (W5B/A/RT_ifaceVF: no credit premise, the credit
    unchanged) for k = 0 / 1 / 2 at RTCA, as unit-d W5D/RtcSmA (           W5E carry) does the old ones: W5BB/RTC_smVF.rtx_stack_malloc_kVF
    at XI := RtcSmA.XI_CA (lay_link /\ drv_consts), kept across a push by RtcSmA.XI_CA_keep. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTC_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTC_smVF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtcSmA.
Import ListNotations.
Open Scope Z_scope.

Section RTCAsmF.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes}.
Context {LAY : layoutA}.

Theorem rtca_stack_malloc_0VF : stack_malloc_contractVF (@RTCA CE__ AR__ LAY) 0.
Proof. exact (rtx_stack_malloc_0VF (@XI_CA CE__ AR__ LAY) (@XI_CA_keep CE__ AR__ LAY)). Qed.

Theorem rtca_stack_malloc_1VF : stack_malloc_contractVF (@RTCA CE__ AR__ LAY) 1.
Proof. exact (rtx_stack_malloc_1VF (@XI_CA CE__ AR__ LAY) (@XI_CA_keep CE__ AR__ LAY)). Qed.

Theorem rtca_stack_malloc_2VF : stack_malloc_contractVF (@RTCA CE__ AR__ LAY) 2.
Proof. exact (rtx_stack_malloc_2VF (@XI_CA CE__ AR__ LAY) (@XI_CA_keep CE__ AR__ LAY)). Qed.

End RTCAsmF.
