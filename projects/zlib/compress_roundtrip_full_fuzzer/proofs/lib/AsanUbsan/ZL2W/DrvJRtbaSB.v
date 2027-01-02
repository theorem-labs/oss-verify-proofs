(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.DrvJRtbaSB: the harness's fstat(fd, st) at J at RTBA.  NEW.
    [FSTATJ_RTBA]: ZL2W/DiagIoIfaceJSB.fstat_implJ at the driver's instance (step := nstep_ok, silent := mem_node,
    MR := MRS, RT := RTBA), from ZL2W/DiagIoJSB.fstat_implJ_ok with its premises discharged as ZL2W/DrvJRtbaB does
    for the other slots; the two model laws the fstat lift asks of MR hold at MRS: its two models differ in their
    address space only ([MRS_vmF]), and a stat pin added to both keeps it ([MRS_pinF]). *)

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
Import ListNotations.
Open Scope Z_scope.

(** ** MRS's two fstat laws *)
Lemma MRS_vmF : forall mm mo, MRS mm mo -> mm =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.JLiftIoFB.with_vmF (m_vm mm) mo.
Proof.
  intros mm mo (_ & _ & Efd & Eio & Efs & Epr & Eli & Eti & _).
  destruct mm as [fd1 vm1 io1 fs1 pr1 li1 tm1], mo as [fd2 vm2 io2 fs2 pr2 li2 tm2].
  cbn [m_fd m_io m_fsys m_proc m_lim m_time] in Efd, Eio, Efs, Epr, Eli, Eti. subst. reflexivity.
Qed.

Lemma MRS_pinF : forall mm mo id sp, MRS mm mo -> MRS (with_statpin id sp mm) (with_statpin id sp mo).
Proof.
  intros mm mo id sp H. destruct H as (F1 & F2 & Efd & Eio & Efs & Epr & R). unfold MRS.
  split; [exact F1|]. split; [exact F2|]. split; [exact Efd|]. split; [exact Eio|]. split; [exact Efs|].
  split; [|exact R].
  destruct mm as [fd1 vm1 io1 fs1 pr1 li1 tm1], mo as [fd2 vm2 io2 fs2 pr2 li2 tm2].
  cbn [m_proc] in Epr. subst pr2. reflexivity.
Qed.

Section DrvJRtbaSB.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RT := (@RTBA CE__ AR__ LAY).

(** fstat's node is not a memory node *)
Lemma djr_fstat_ns : forall fd sb, ~ mem_node (NFstat fd sb).
Proof. intros fd sb H. exact H. Qed.

(** the harness's fstat(fd, st) at J at RTBA, for the fstat AX instance *)
Theorem FSTATJ_RTBA :
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DiagIoIfaceJSB.fstat_implJ nstep_ok nexit
  mem_node MRS RT PState.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DiagIoJSB.fstat_implJ_ok nstep_ok nexit
    mem_node MRS RT
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DrvJRtbaB.djr_AF
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DrvJRtbaB.djr_ARTM_ms
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DrvJRtbaB.djr_ARTM_vm MRS_mat MRS_vmF
             MRS_pinF
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DrvJRtbaB.djr_noexit djr_fstat_ns
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DrvJRtbaB.djr_fstat).
Qed.

End DrvJRtbaSB.
