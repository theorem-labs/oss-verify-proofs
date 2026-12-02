(** * The driver's I/O slots at the J relation [MRSp] (A tree).  NEW.
    The same nine slot theorems as the MRS instance (vprintf / fprintf / fwrite, read, open, close, exit, the stream
    open, getcwd) and the read into a client buffer, each from the same generic lemma, with the relation [MRSp] and
    its laws by the same statements (MRSp_mat, _fdfs, _wfds, _std, _chan, _cwd, _unpin) in place of MRS's.  The
    runtime and node facts are the MRS instance's (they do not name the relation). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad
  Specs Run.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.ITree OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Nodes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.NodesRt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.RzCPS OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.NodesA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prelim OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Canon OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Stdio OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.BackingAlgebra.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.NodesA_madv.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Decode.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_facts0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_consts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_qck.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_vprintf.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_iodefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_xdefs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairSim OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvContractsJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoIfaceJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MemcpyEvtRtba.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DrvRtaConstsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagStdioJ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoIfaceJF OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJF.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoIfaceJG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DrvRtaGcwA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtSymsA.
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DrvJRtba.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJH.

Section DrvJRtbaP.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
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
Proof. djrp_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagStdioJ.vprintf_emit0_implJ_ok; eassumption. Qed.

Theorem FPRJ_RTBAP : @fprintf_diag_implJ nstep_ok nexit mem_node MRSp RT OUT_repA ERR_repA IO_FPA PState.
Proof. djrp_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagStdioJ.fprintf_diag_implJ_ok; eassumption. Qed.

Theorem FWRJ_RTBAP : @fwrite_diag_implJ nstep_ok nexit mem_node MRSp RT OUT_repA ERR_repA IO_FPA PState.
Proof. djrp_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagStdioJ.fwrite_diag_implJ_ok; eassumption. Qed.

Theorem READJ_RTBAP : @read_implJ nstep_ok nexit mem_node MRSp RT PState.
Proof. djrp_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJ.read_implJ_ok; eassumption. Qed.

Theorem OPNJ_RTBAP : @open_implJ nstep_ok nexit mem_node MRSp RT PState.
Proof. djrp_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJ.open_implJ_ok; eassumption. Qed.

Theorem CLSJ_RTBAP : @close_implJ nstep_ok nexit mem_node MRSp RT PState.
Proof. djrp_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJ.close_implJ_ok; eassumption. Qed.

Theorem EXITJ_RTBAP : @exit_implJ nstep_ok nexit mem_node MRSp RT OUT_repA ERR_repA XENVA PState ps_so set_so_ps.
Proof. djrp_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagStdioJ.exit_implJ_ok; eassumption. Qed.

Theorem OPNJF_RTBAP : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoIfaceJF.open_implJF nstep_ok nexit mem_node MRSp RT PState.
Proof. djrp_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJF.open_implJF_ok; eassumption. Qed.

Theorem GETCWDJ_RTBAP : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoIfaceJG.getcwd_implJ nstep_ok nexit mem_node MRSp RT PState.
Proof.
  djrp_facts. pose proof (@djr_GCW CE__ AR__ LAY) as HGCWc.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJG.getcwd_implJ_ok; eassumption.
Qed.

Theorem READJH_RTBAP : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJH.read_implJH nstep_ok nexit mem_node MRSp RT PState.
Proof.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJH.read_implJH_ok nstep_ok nexit mem_node MRSp RT PState
           (@djr_AF CE__ AR__ LAY) (@djr_ICPT CE__ AR__ LAY) (@djr_SHW CE__ AR__ LAY) djr_RIP (@djr_ARTM_ms CE__ AR__ LAY)
           (@djr_ARTM_vm CE__ AR__ LAY) MRSp_mat djr_io_ns MRSp_fdfs MRSp_wfds djr_noexit djr_read).
Qed.
End DrvJRtbaP.
