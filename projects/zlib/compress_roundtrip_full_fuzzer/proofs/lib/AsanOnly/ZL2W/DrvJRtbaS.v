(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.DrvJRtbaS: the harness's fstat(fd, st) at J at RTBA.  NEW.
    [FSTATJ_RTBA]: ZL2W/DiagIoIfaceJS.fstat_implJ at the driver's instance (step := nstep_ok, silent := mem_node,
    MR := MRS, RT := RTBA), from ZL2W/DiagIoJS.fstat_implJ_ok with its premises discharged as ZL2W/DrvJRtba does
    for the other slots; the two model laws the fstat lift asks of MR hold at MRS: its two models differ in their
    address space only ([MRS_vmF]), and a stat pin added to both keeps it ([MRS_pinF]). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad
  Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Spec.Canon.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2.RtPairA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DrvJRtba.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.JLiftIoF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DiagIoIfaceJS
  AsanOnly.ZL2W.DiagIoJS.
Import ListNotations.
Open Scope Z_scope.

(** ** MRS's two fstat laws *)
Lemma MRS_vmF : forall mm mo, MRS mm mo -> mm =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.JLiftIoF.with_vmF (m_vm mm) mo.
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

Section DrvJRtbaS.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RT := (@RTBA CE__ AR__ LAY).

(** fstat's node is not a memory node *)
Lemma djr_fstat_ns : forall fd sb, ~ mem_node (NFstat fd sb).
Proof. intros fd sb H. exact H. Qed.

(** the harness's fstat(fd, st) at J at RTBA, for the fstat AX instance *)
Theorem FSTATJ_RTBA : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceJS.fstat_implJ
  nstep_ok nexit mem_node MRS RT PState.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoJS.fstat_implJ_ok nstep_ok nexit
    mem_node MRS RT
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DrvJRtba.djr_AF
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DrvJRtba.djr_ARTM_ms
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DrvJRtba.djr_ARTM_vm MRS_mat MRS_vmF
             MRS_pinF
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DrvJRtba.djr_noexit djr_fstat_ns
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DrvJRtba.djr_fstat).
Qed.

End DrvJRtbaS.
