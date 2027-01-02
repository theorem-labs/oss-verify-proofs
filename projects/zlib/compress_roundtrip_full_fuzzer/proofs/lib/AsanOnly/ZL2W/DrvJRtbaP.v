(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * The driver's I/O slots at the J relation [MRSp] (A tree).  NEW.
    The same nine slot theorems as the MRS instance (vprintf / fprintf / fwrite, read, open, close, exit, the stream
    open, getcwd) and the read into a client buffer, each from the same generic lemma, with the relation [MRSp] and
    its laws by the same statements (MRSp_mat, _fdfs, _wfds, _std, _chan, _cwd, _unpin) in place of MRS's.  The
    runtime and node facts are the MRS instance's (they do not name the relation). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad
  Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes Core.Lib.NodesRt Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.BackingAlgebra.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Lib.NodesA_madv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_vprintf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_iodefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_xdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim Asan.ZL2.RtPairA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvContractsJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.DiagIoIfaceJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtbaSlotsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.MemcpyEvtRtba.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DrvRtaConstsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DiagIoJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DiagStdioJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DiagIoIfaceJF
  AsanOnly.ZL2W.DiagIoJF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DiagIoIfaceJG
  AsanOnly.ZL2W.DiagIoJG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DrvRtaGcwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstSP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.DrvJRtba.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DiagIoJH.

Section DrvJRtbaP.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RT := (@RTBA CE__ AR__ LAY).

(** every premise of the J theorems, at the instance, as hypotheses: the runtime / node facts of the MRS instance and
    the MRSp laws *)
Local Ltac djrp_facts :=
  pose proof (@djr_AF CE__ AR__ LAY) as HAF; pose proof djr_RIP as HRIP; pose proof (@djr_SHW CE__ AR__ LAY) as HSHW;
  pose proof (@djr_PF CE__ AR__ LAY) as HPF; pose proof (@djr_ICPT CE__ AR__ LAY) as HICPT;
  pose proof (@djr_XIT CE__ AR__ LAY) as HXIT; pose proof (@djr_ARTM_ms CE__ AR__ LAY) as HMS;
  pose proof (@djr_ARTM_vm CE__ AR__ LAY) as HVM;
  pose proof MRSp_mat as HMRm; pose proof djr_io_ns as HNS; pose proof MRSp_fdfs as HMRf; pose proof MRSp_wfds as HMRw;
  pose proof djr_close as HCL; pose proof djr_noexit as HNX; pose proof djr_read as HRD; pose proof djr_open as HOP;
  pose proof MRSp_std as HMRs; pose proof djr_writev as HWV; pose proof MRSp_chan as HMRc; pose proof djr_ioctl as HIO;
  pose proof djr_exitN as HXN; pose proof djr_exitS as HXS;
  pose proof MRSp_cwd as HMRcw; pose proof MRSp_unpin as HMRu; pose proof djr_openR as HOPR;
  pose proof djr_openR_ns as HNSR; pose proof djr_fstat as HFST; pose proof djr_getcwd as HGCW;
  pose proof djr_getcwd_ns as HNSG.

Theorem VPRJ_RTBAP : vprintf_emit0_implJ nstep_ok nexit mem_node MRSp RT OUT_repA ERR_repA IO_FPA ps_so set_so_ps.
Proof. djrp_facts. eapply
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagStdioJ.vprintf_emit0_implJ_ok; eassumption.
  Qed.

Theorem FPRJ_RTBAP : @fprintf_diag_implJ nstep_ok nexit mem_node MRSp RT OUT_repA ERR_repA IO_FPA PState.
Proof. djrp_facts. eapply
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagStdioJ.fprintf_diag_implJ_ok; eassumption.
  Qed.

Theorem FWRJ_RTBAP : @fwrite_diag_implJ nstep_ok nexit mem_node MRSp RT OUT_repA ERR_repA IO_FPA PState.
Proof. djrp_facts. eapply
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagStdioJ.fwrite_diag_implJ_ok; eassumption.
  Qed.

Theorem READJ_RTBAP : @read_implJ nstep_ok nexit mem_node MRSp RT PState.
Proof. djrp_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoJ.read_implJ_ok;
  eassumption. Qed.

Theorem OPNJ_RTBAP : @open_implJ nstep_ok nexit mem_node MRSp RT PState.
Proof. djrp_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoJ.open_implJ_ok;
  eassumption. Qed.

Theorem CLSJ_RTBAP : @close_implJ nstep_ok nexit mem_node MRSp RT PState.
Proof. djrp_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoJ.close_implJ_ok;
  eassumption. Qed.

Theorem EXITJ_RTBAP : @exit_implJ nstep_ok nexit mem_node MRSp RT OUT_repA ERR_repA XENVA PState ps_so set_so_ps.
Proof. djrp_facts. eapply
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagStdioJ.exit_implJ_ok; eassumption. Qed.

Theorem OPNJF_RTBAP : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceJF.open_implJF
  nstep_ok nexit mem_node MRSp RT PState.
Proof. djrp_facts. eapply
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoJF.open_implJF_ok; eassumption. Qed.

Theorem GETCWDJ_RTBAP :
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceJG.getcwd_implJ nstep_ok nexit
  mem_node MRSp RT PState.
Proof.
  djrp_facts. pose proof (@djr_GCW CE__ AR__ LAY) as HGCWc.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoJG.getcwd_implJ_ok; eassumption.
Qed.

Theorem READJH_RTBAP : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoJH.read_implJH
  nstep_ok nexit mem_node MRSp RT PState.
Proof.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoJH.read_implJH_ok nstep_ok nexit
    mem_node MRSp RT PState
           (@djr_AF CE__ AR__ LAY) (@djr_ICPT CE__ AR__ LAY) (@djr_SHW CE__ AR__ LAY) djr_RIP (@djr_ARTM_ms CE__ AR__ LAY)
           (@djr_ARTM_vm CE__ AR__ LAY) MRSp_mat djr_io_ns MRSp_fdfs MRSp_wfds djr_noexit djr_read).
Qed.
End DrvJRtbaP.
