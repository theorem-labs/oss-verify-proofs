(* SPDX-License-Identifier: MIT *)
(** * ZL2W.DrvJRtbaBP — the driver's I/O slots at the J relation [MRSp] (B tree).  NEW.
    Every slot theorem of ZL2W/DrvJRtbaB and ZL2W/DrvJRtbaB2 at MR := MRSp, by the same generic lemma, with MRSp's
    laws (MRSp_mat, _fdfs, _wfds, _std, _chan, _cwd, _unpin) in place of MRS's.  The runtime and node facts are the
    MRS instance's own (they do not name the relation). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes NodesRt RzCPS NodesA Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Canon Stdio Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.BackingAlgebra.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA_madv.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Decode.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_facts0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_consts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_qck.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtPairSim RtPairA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvContractsJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import DiagIoIfaceJB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvRtaConstsB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJHB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoIfaceJFB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJFB.
Import ListNotations.
Open Scope Z_scope.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_vprintf.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_iodefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_xdefs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagStdioJB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstSP.

Section DrvJRtbaBP.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RT := (@RTBA CE__ AR__ LAY).

(** the MRSp laws in place of MRS's, for the slots of the second-tier file 1 *)
Local Ltac djrp_facts_1 :=
  pose proof (@djr_AF CE__ AR__ LAY) as HAF; pose proof djr_RIP as HRIP; pose proof (@djr_SHW CE__ AR__ LAY) as HSHW;
  pose proof (@djr_ICPT CE__ AR__ LAY) as HICPT; pose proof (@djr_ARTM_ms CE__ AR__ LAY) as HMS; pose proof (@djr_ARTM_vm CE__ AR__ LAY) as HVM;
  pose proof MRSp_mat as HMRm; pose proof djr_io_ns as HNS; pose proof MRSp_fdfs as HMRf; pose proof MRSp_wfds as HMRw;
  pose proof djr_close as HCL; pose proof djr_noexit as HNX; pose proof djr_read as HRD; pose proof djr_open as HOP;
  pose proof MRSp_std as HMRs; pose proof MRSp_cwd as HMRc; pose proof MRSp_unpin as HMRu;
  pose proof djr_openR as HOPR; pose proof djr_openR_ns as HNSR;
                       pose proof djr_fstat as HFST; pose proof djr_getcwd as HGCW; pose proof djr_getcwd_ns as HNSG.

Theorem READJ_RTBAP : @read_implJ nstep_ok nexit mem_node MRSp RT PState.
Proof. djrp_facts_1. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJB.read_implJ_ok; eassumption.
Qed.

Theorem OPNJ_RTBAP : @open_implJ nstep_ok nexit mem_node MRSp RT PState.
Proof. djrp_facts_1. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJB.open_implJ_ok; eassumption.
Qed.

Theorem CLSJ_RTBAP : @close_implJ nstep_ok nexit mem_node MRSp RT PState.
Proof. djrp_facts_1. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJB.close_implJ_ok; eassumption.
Qed.

Theorem READJH_RTBAP : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJHB.read_implJH nstep_ok nexit mem_node MRSp RT PState.
Proof.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJHB.read_implJH_ok nstep_ok nexit mem_node MRSp RT PState (@djr_AF CE__ AR__ LAY)
           (@djr_ICPT CE__ AR__ LAY) (@djr_SHW CE__ AR__ LAY) djr_RIP (@djr_ARTM_ms CE__ AR__ LAY) (@djr_ARTM_vm CE__ AR__ LAY) MRSp_mat djr_io_ns MRSp_fdfs MRSp_wfds djr_noexit djr_read).
Qed.

Theorem OPNJF_RTBAP : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoIfaceJFB.open_implJF nstep_ok nexit mem_node MRSp RT PState.
Proof. djrp_facts_1. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJFB.open_implJF_ok; eassumption.
Qed.

(** the MRSp laws in place of MRS's, for the slots of the second-tier file 2 *)
Local Ltac djrp_facts_2 :=
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_AF CE__ AR__ LAY) as HAF;
  pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_RIP as HRIP;
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_SHW CE__ AR__ LAY) as HSHW;
  pose proof (@djr_PF CE__ AR__ LAY) as HPF;
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_ICPT CE__ AR__ LAY) as HICPT;
  pose proof (@djr_XIT CE__ AR__ LAY) as HXIT;
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_ARTM_ms CE__ AR__ LAY) as HMS;
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_ARTM_vm CE__ AR__ LAY) as HVM;
  pose proof MRSp_mat as HMRm; pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_io_ns as HNS;
  pose proof MRSp_fdfs as HMRf; pose proof MRSp_wfds as HMRw;
  pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_close as HCL;
  pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_noexit as HNX;
  pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_read as HRD;
  pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_open as HOP;
  pose proof MRSp_std as HMRs; pose proof djr_writev as HWV; pose proof MRSp_chan as HMRc; pose proof djr_ioctl as HIO;
  pose proof djr_exitN as HXN; pose proof djr_exitS as HXS.

Theorem VPRJ_RTBAP : vprintf_emit0_implJ nstep_ok nexit mem_node MRSp RT OUT_repA ERR_repA IO_FPA ps_so set_so_ps.
Proof. djrp_facts_2. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagStdioJB.vprintf_emit0_implJ_ok; eassumption.
Qed.

Theorem FPRJ_RTBAP : @fprintf_diag_implJ nstep_ok nexit mem_node MRSp RT OUT_repA ERR_repA IO_FPA PState.
Proof. djrp_facts_2. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagStdioJB.fprintf_diag_implJ_ok; eassumption.
Qed.

Theorem FWRJ_RTBAP : @fwrite_diag_implJ nstep_ok nexit mem_node MRSp RT OUT_repA ERR_repA IO_FPA PState.
Proof. djrp_facts_2. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagStdioJB.fwrite_diag_implJ_ok; eassumption.
Qed.

Theorem EXITJ_RTBAP : @exit_implJ nstep_ok nexit mem_node MRSp RT OUT_repA ERR_repA XENVA PState ps_so set_so_ps.
Proof. djrp_facts_2. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagStdioJB.exit_implJ_ok; eassumption.
Qed.
End DrvJRtbaBP.
