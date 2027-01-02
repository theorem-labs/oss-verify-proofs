(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * The harness's fstat(fd, st) at J at RTBA, at the model relation [MRSp] (MRS plus the kernel's THP flag and the
    positive map entries).  NEW.  [FSTATJ_RTBAP] is the fstat slot at MRSp, from the J contract's proof with the two
    model laws the fstat lift asks of the relation: its two models differ in their address space only
    ([MRSp_vmF]), and a stat pin added to both keeps it ([MRSp_pinF]; a stat pin leaves the address space, so the
    kernel flag and the map entries, unchanged). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad
  Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes Core.Lib.NodesRt Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim Asan.ZL2.RtPairA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5D.JInstS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.DrvJRtbaB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.JLiftIoFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.DiagIoIfaceJSB
  AsanUbsan.ZL2W.DiagIoJSB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5D.JInstSP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.DrvJRtbaSB.
Import ListNotations.
Open Scope Z_scope.

Lemma MRSp_vmF : forall mm mo, MRSp mm mo -> mm =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.JLiftIoFB.with_vmF (m_vm mm) mo.
Proof. intros mm mo H. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DrvJRtbaSB.MRS_vmF
  mm mo (MRSp_MRS mm mo H)). Qed.

Lemma MRSp_pinF : forall mm mo id sp, MRSp mm mo -> MRSp (with_statpin id sp mm) (with_statpin id sp mo).
Proof.
  intros mm mo id sp (H & K & M). apply MRSp_intro.
  - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DrvJRtbaSB.MRS_pinF mm mo id sp H).
  - exact K.
  - exact M.
Qed.

Section DrvJRtbaSBP.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RT := (@RTBA CE__ AR__ LAY).

Theorem FSTATJ_RTBAP :
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DiagIoIfaceJSB.fstat_implJ nstep_ok nexit
  mem_node MRSp RT PState.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DiagIoJSB.fstat_implJ_ok nstep_ok nexit
    mem_node MRSp RT
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DrvJRtbaB.djr_AF
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DrvJRtbaB.djr_ARTM_ms
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DrvJRtbaB.djr_ARTM_vm MRSp_mat
             MRSp_vmF MRSp_pinF
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DrvJRtbaB.djr_noexit
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DrvJRtbaSB.djr_fstat_ns
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DrvJRtbaB.djr_fstat).
Qed.

End DrvJRtbaSBP.
