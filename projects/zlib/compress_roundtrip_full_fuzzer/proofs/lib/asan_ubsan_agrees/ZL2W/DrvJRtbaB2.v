(** * ZL2W.DrvJRtbaB2 (       ,           ;           s5: step 4's finding,            part (b)).  NEW.
    The four driver slots that ZL2W/DrvJRtbaB does not hold, at W5E's RTBA, each in unit-d's ZL2W/DrvJRtba form
    (step := nstep_ok, silent := mem_node, MR := MRS, RT := RTBA at the run's ceiling / ASan reservation / layout,
    St := PState), so that the B A5EndA's rest_of_fuzz has all seven of A5InstA's driver slots:
    - [VPRJ_RTBA] / [FPRJ_RTBA] / [FWRJ_RTBA] / [EXITJ_RTBA]: ZL2W/DiagStdioJB's vprintf_emit0_ / fprintf_diag_ /
      fwrite_diag_ / exit_implJ_ok (slice 3g: the carry of ZL2W/DiagStdioJ over DiagVprB / DiagFprB / DiagFwrB /
      DiagExitB / JStdioIoB);
    - their premises at the instance: the 11 runtime / node facts DrvJRtbaB already proves (Required, named in full),
      the model laws W5D/JInstS.MRS_mat / MRS_fdfs / MRS_wfds / MRS_std / MRS_chan as is (as DrvJRtbaB uses them), and
      the 6 facts below that DrvJRtbaB lacks, each proved as A's ZL2W/DrvJRtba proves it, re-pointed to B
      (djr_PF / djr_XIT through ZL2W/DrvRtaConstsB and W5E/RtbaLiftV.rtba_ART_A, as DrvJRtbaB's djr_ICPT;
      djr_writev / djr_ioctl / djr_exitN / djr_exitS image-free, word for word).
    No REPLACE of DrvJRtbaB (          s5). No Module alias: every name is written in full. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad
  Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes NodesRt RzCPS NodesA Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Canon Stdio Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Decode.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_consts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_qck.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_vprintf.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_iodefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_xdefs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtPairSim RtPairA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvContractsJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import DiagIoIfaceJB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvRtaConstsB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagStdioJB.
Import ListNotations.
Open Scope Z_scope.

Section DrvJRtbaB2.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RT := (@RTBA CE__ AR__ LAY).

(** ** the 6 facts DrvJRtbaB lacks (A's ZL2W/DrvJRtba l.75-123, at B) *)
Lemma djr_PF : forall (B : rts RT) (m : mem), ART RT B m -> pf_consts m.
Proof.
  intros B m H.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvRtaConstsB.rtaD_pf (fst B) m
           (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.rtba_ART_A CE__ AR__ LAY B m H)).
Qed.

Lemma djr_XIT : forall (B : rts RT) (m : mem), ART RT B m -> xit_rt m.
Proof.
  intros B m H.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvRtaConstsB.rtaD_xit (fst B) m
           (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.rtba_ART_A CE__ AR__ LAY B m H)).
Qed.

Lemma djr_writev : forall fd bufs mo rsp mo' evs,
  nstep_ok (NWritev fd bufs) mo rsp mo' evs <-> nstep_rt (NWritev fd bufs) mo rsp mo' evs.
Proof. intros. unfold nstep_ok. cbn [mem_granted]. tauto. Qed.
Lemma djr_ioctl : forall fd req mo rsp mo' evs, nstep_ok (NIoctl fd req) mo rsp mo' evs <-> nstep_rt (NIoctl fd req) mo rsp mo' evs.
Proof. intros. unfold nstep_ok. cbn [mem_granted]. tauto. Qed.

Lemma djr_exitN : forall c mo code mo', nexit (NExit c) mo code mo' <->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Nodes.nexit (NExit c) mo code mo'.
Proof. intros. tauto. Qed.
Lemma djr_exitS : forall c mo rsp mo' evs, ~ nstep_ok (NExit c) mo rsp mo' evs.
Proof.
  intros c mo rsp mo' evs [H _]. cbn [nstep_rt] in H.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Decode.nstep_exit_none c mo rsp mo' evs H).
Qed.

(** every premise of DiagStdioJB's J theorems, at the instance, as hypotheses (A's djr_facts, l.126-132) *)
Local Ltac djr_facts :=
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_AF CE__ AR__ LAY) as HAF;
  pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_RIP as HRIP;
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_SHW CE__ AR__ LAY) as HSHW;
  pose proof djr_PF as HPF;
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_ICPT CE__ AR__ LAY) as HICPT;
  pose proof djr_XIT as HXIT;
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_ARTM_ms CE__ AR__ LAY) as HMS;
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_ARTM_vm CE__ AR__ LAY) as HVM;
  pose proof MRS_mat as HMRm; pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_io_ns as HNS;
  pose proof MRS_fdfs as HMRf; pose proof MRS_wfds as HMRw;
  pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_close as HCL;
  pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_noexit as HNX;
  pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_read as HRD;
  pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.djr_open as HOP;
  pose proof MRS_std as HMRs; pose proof djr_writev as HWV; pose proof MRS_chan as HMRc; pose proof djr_ioctl as HIO;
  pose proof djr_exitN as HXN; pose proof djr_exitS as HXS.

(** ** the four slots, each in A5InstA's text at the instance (A's ZL2W/DrvJRtba l.135-153) *)
Theorem VPRJ_RTBA : vprintf_emit0_implJ nstep_ok nexit mem_node MRS RT OUT_repA ERR_repA IO_FPA ps_so set_so_ps.
Proof. djr_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagStdioJB.vprintf_emit0_implJ_ok; eassumption. Qed.

Theorem FPRJ_RTBA : @fprintf_diag_implJ nstep_ok nexit mem_node MRS RT OUT_repA ERR_repA IO_FPA PState.
Proof. djr_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagStdioJB.fprintf_diag_implJ_ok; eassumption. Qed.

Theorem FWRJ_RTBA : @fwrite_diag_implJ nstep_ok nexit mem_node MRS RT OUT_repA ERR_repA IO_FPA PState.
Proof. djr_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagStdioJB.fwrite_diag_implJ_ok; eassumption. Qed.

Theorem EXITJ_RTBA : @exit_implJ nstep_ok nexit mem_node MRS RT OUT_repA ERR_repA XENVA PState ps_so set_so_ps.
Proof. djr_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagStdioJB.exit_implJ_ok; eassumption. Qed.

End DrvJRtbaB2.
