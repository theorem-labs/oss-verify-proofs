(** * ZL2W.DrvJRtba (unit-d,           ; row 1's HTOP slots VPRJ, FPRJ, FWRJ, READJ, OPNJ, CLSJ, EXITJ).  NEW.
    The seven driver slots of W5D/A5InstA, each in A5InstA's own text at its instance (step := nstep_ok,
    silent := mem_node, MR := MRS, RT := RTBA at the run's ceiling / ASan reservation / layout, the ASan image's
    OUT_repA / ERR_repA / IO_FPA / XENVA, PState with ps_so / set_so_ps).  Each is my section-parametric J theorem
    (ZL2W/DiagIoJ, ZL2W/DiagStdioJ) with its premises discharged at the instance:
    - the runtime facts: AF := RtbaSlotsA.AF_RTBA (g-residue; carries drv_consts, so no AF_DRV frame line is left),
      RIP := R_isPoisoned.rip_proof, AF_SHW := MemcpyEvtRtba.rtba_shw (       ), AF_PF / AF_ICPT / AF_XIT from
      ZL2W/DrvRtaConstsA through rtba_ART_A, ARTM_ms := RT_facts0.rta_mat_stable, ARTM_vm below (ARTM_A reads only
      the VM maps and the lazy list, which vm_same equates);
    - the model laws:       's JInstS.MRS_mat / MRS_fdfs / MRS_wfds / MRS_std / MRS_chan;
    - the node facts at nstep_ok (= nstep_rt /\ mem_granted, True at the io nodes) and Lib/Nodes' nexit. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad
  Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes NodesRt RzCPS NodesA Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Canon Stdio Prog.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtPairSim RtPairA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvContractsJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import DiagIoIfaceJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MemcpyEvtRtba.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DrvRtaConstsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagStdioJ.
(*           : the stream open's J text and its discharge (OPNJF_RTBA) *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoIfaceJF OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJF.
(*           : getcwd's J text and its discharge (GETCWDJ_RTBA), REAL(getcwd)'s cell at ART_A (djr_GCW) *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoIfaceJG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DrvRtaGcwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtSymsA.
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA expanded *)
(* kitfix4 alias stage: Module MER := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MemcpyEvtRtba expanded *)
(* kitfix4 alias stage: Module DRC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DrvRtaConstsA expanded *)
(* kitfix4 alias stage: Module DIJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJ expanded *)
(* kitfix4 alias stage: Module DSJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagStdioJ expanded *)
Import ListNotations.
Open Scope Z_scope.

Section DrvJRtba.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RT := (@RTBA CE__ AR__ LAY).

(** ** the runtime facts at RTBA *)
Lemma djr_AF : art_facts RT.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.AF_RTBA CE__ AR__ LAY). Qed.

Lemma djr_RIP : rip_stmt.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.rip_proof. Qed.

Lemma djr_SHW : forall (B : rts RT) (m : mem) p n, ART RT B m -> 0 < n -> rng_class RT B p n -> qc_words m p n /\ region_in_mem p n.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MemcpyEvtRtba.rtba_shw CE__ AR__ LAY). Qed.

Lemma djr_PF : forall (B : rts RT) (m : mem), ART RT B m -> pf_consts m.
Proof. intros B m H. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DrvRtaConstsA.rtaD_pf (fst B) m (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MemcpyEvtRtba.rtba_ART_A CE__ AR__ LAY B m H)). Qed.

Lemma djr_ICPT : forall (B : rts RT) (m : mem), ART RT B m -> icpt_consts m.
Proof. intros B m H. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DrvRtaConstsA.rtaD_icpt (fst B) m (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MemcpyEvtRtba.rtba_ART_A CE__ AR__ LAY B m H)). Qed.

Lemma djr_XIT : forall (B : rts RT) (m : mem), ART RT B m -> xit_rt m.
Proof. intros B m H. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DrvRtaConstsA.rtaD_xit (fst B) m (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MemcpyEvtRtba.rtba_ART_A CE__ AR__ LAY B m H)). Qed.

(*           : AF_GCW of ZL2W/DiagIoJG, from TopA_iodefs' io_ro row (ZL2W/DrvRtaGcwA) *)
Lemma djr_GCW : forall (B : rts RT) (m : mem), ART RT B m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.ro_cells asegs m
    (symaddr (RtSymsA.s__ZN14__interception11real_getcwdE + 0x0))
    [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.C8 (Z_to_bv 64 (symaddr (RtSymsA.s_getcwd + 0x0)))].
Proof. intros B m H. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DrvRtaGcwA.rtaD_gcw (fst B) m (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MemcpyEvtRtba.rtba_ART_A CE__ AR__ LAY B m H)). Qed.

Lemma djr_ARTM_ms : forall (B : rts RT), mat_stable (ARTM RT B).
Proof. intros B. exact (rta_mat_stable (fst B)). Qed.

(** ARTM at RTBA is ARTM_A of the RTA half, which reads the VM maps and the lazy list only *)
Lemma djr_ARTM_vm : forall (B : rts RT) mo mo', vm_same mo mo' -> ARTM RT B mo -> ARTM RT B mo'.
Proof.
  intros B mo mo' VS H. change (ARTM_A (fst B) mo'). change (ARTM_A (fst B) mo) in H.
  pose proof (eager_used_vm_same mo mo' VS) as EU. destruct VS as (E1 & E2 & _ & _ & _ & EK).
  (*           : ARTM_A's artm_sys gained maps_res_apart (       ,     route a), which reads only the VM maps *)
  unfold ARTM_A, artm_sys, lazy_in_maps_A, confined0, shadow_lazy, maps_zbound, maps_res_apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.NodesA_madv.noaccess_pos,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.BackingAlgebra.model_ivs_wf in *.
  rewrite EU, E1, E2, EK. exact H. (* EK carries the kernel *)
Qed.

(** ** the node facts at nstep_ok / mem_node / Lib.Nodes.nexit *)
Lemma djr_io_ns : forall n,
  match n with NWritev _ _ | NOpen _ | NRead _ _ _ | NClose _ | NIoctl _ _ | NExit _ => ~ mem_node n | _ => True end.
Proof. intros n. destruct n; cbn; tauto. Qed.

Lemma djr_close : forall fd mo rsp mo' evs, nstep_ok (NClose fd) mo rsp mo' evs <-> nstep_rt (NClose fd) mo rsp mo' evs.
Proof. intros. unfold nstep_ok. cbn [mem_granted]. tauto. Qed.
Lemma djr_read : forall fd buf count mo rsp mo' evs,
  nstep_ok (NRead fd buf count) mo rsp mo' evs <-> nstep_rt (NRead fd buf count) mo rsp mo' evs.
Proof. intros. unfold nstep_ok. cbn [mem_granted]. tauto. Qed.
(*            (    (a) /     section 4): the harness's stream open NOpen is guarded as NOpenR (RtPairA.nstep_ok);
   this is ZL2W/DiagIoJF's H_open.             (    section 1, JK5g): the guard is Lib/NodesRt's nsafe_rt now *)
Lemma djr_open : forall path mo rsp mo' evs,
  nstep_ok (NOpen path) mo rsp mo' evs <-> nsafe_rt (NOpen path) mo /\ nstep_rt (NOpen path) mo rsp mo' evs.
Proof. intros. unfold nstep_ok. split; intros [X Y]; split; assumption. Qed.
(*           : fstat at NFstat, guarded by Lib/Nodes' nsafe (fstat_safe) *)
Lemma djr_fstat : forall fd sb mo rsp mo' evs,
  nstep_ok (NFstat fd sb) mo rsp mo' evs <-> nsafe (NFstat fd sb) mo /\ nstep_rt (NFstat fd sb) mo rsp mo' evs.
Proof. intros. unfold nstep_ok. split; intros [X Y]; split; assumption. Qed.
(*           : getcwd at NGetcwd (mem_granted is True there): ZL2W/JLiftIoGP's H_getcwd / H_getcwd_ns *)
Lemma djr_getcwd : forall buf size mo rsp mo' evs,
  nstep_ok (NGetcwd buf size) mo rsp mo' evs <-> nstep_rt (NGetcwd buf size) mo rsp mo' evs.
Proof. intros. unfold nstep_ok. cbn [mem_granted]. tauto. Qed.
Lemma djr_getcwd_ns : forall buf size, ~ mem_node (NGetcwd buf size).
Proof. intros buf size H. exact H. Qed.
(**          (   , A twin of         's DrvJRtbaB lines): the v6 driver's open NOpenR: a granted step is a safe one
    (RtPairA.nstep_ok's guard), and NOpenR is not a memory node; with MRS_cwd and MRS_unpin (W5D/JInstS) these are
    JLiftIo's open facts *)
Lemma djr_openR : forall path mo rsp mo' evs,
  nstep_ok (NOpenR path) mo rsp mo' evs <-> nsafe (NOpenR path) mo /\ nstep_rt (NOpenR path) mo rsp mo' evs.
Proof. intros. unfold nstep_ok. split; intros [X Y]; split; assumption. Qed.
Lemma djr_openR_ns : forall path, ~ mem_node (NOpenR path).
Proof. intros path H. exact H. Qed.
Lemma djr_writev : forall fd bufs mo rsp mo' evs,
  nstep_ok (NWritev fd bufs) mo rsp mo' evs <-> nstep_rt (NWritev fd bufs) mo rsp mo' evs.
Proof. intros. unfold nstep_ok. cbn [mem_granted]. tauto. Qed.
Lemma djr_ioctl : forall fd req mo rsp mo' evs, nstep_ok (NIoctl fd req) mo rsp mo' evs <-> nstep_rt (NIoctl fd req) mo rsp mo' evs.
Proof. intros. unfold nstep_ok. cbn [mem_granted]. tauto. Qed.

Lemma djr_noexit : forall n mo code mo', match n with NExit _ => False | _ => True end -> ~ nexit n mo code mo'.
Proof. intros n mo code mo' Hn H. destruct n; cbn [nexit] in H; tauto. Qed.
Lemma djr_exitN : forall c mo code mo', nexit (NExit c) mo code mo' <->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Nodes.nexit (NExit c) mo code mo'.
Proof. intros. tauto. Qed.
Lemma djr_exitS : forall c mo rsp mo' evs, ~ nstep_ok (NExit c) mo rsp mo' evs.
Proof.
  intros c mo rsp mo' evs [H _]. cbn [nstep_rt] in H.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Decode.nstep_exit_none c mo rsp mo' evs H).
Qed.

(** every premise of my J theorems, at the instance, as hypotheses *)
Local Ltac djr_facts :=
  pose proof djr_AF as HAF; pose proof djr_RIP as HRIP; pose proof djr_SHW as HSHW; pose proof djr_PF as HPF;
  pose proof djr_ICPT as HICPT; pose proof djr_XIT as HXIT; pose proof djr_ARTM_ms as HMS; pose proof djr_ARTM_vm as HVM;
  pose proof MRS_mat as HMRm; pose proof djr_io_ns as HNS; pose proof MRS_fdfs as HMRf; pose proof MRS_wfds as HMRw;
  pose proof djr_close as HCL; pose proof djr_noexit as HNX; pose proof djr_read as HRD; pose proof djr_open as HOP;
  pose proof MRS_std as HMRs; pose proof djr_writev as HWV; pose proof MRS_chan as HMRc; pose proof djr_ioctl as HIO;
  pose proof djr_exitN as HXN; pose proof djr_exitS as HXS;
  pose proof MRS_cwd as HMRcw; pose proof MRS_unpin as HMRu; pose proof djr_openR as HOPR; pose proof djr_openR_ns as HNSR;
  (*            *) pose proof djr_fstat as HFST; pose proof djr_getcwd as HGCW; pose proof djr_getcwd_ns as HNSG.

(** ** the seven slots, each in A5InstA's text at the instance *)
Theorem VPRJ_RTBA : vprintf_emit0_implJ nstep_ok nexit mem_node MRS RT OUT_repA ERR_repA IO_FPA ps_so set_so_ps.
Proof. djr_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagStdioJ.vprintf_emit0_implJ_ok; eassumption. Qed.

Theorem FPRJ_RTBA : @fprintf_diag_implJ nstep_ok nexit mem_node MRS RT OUT_repA ERR_repA IO_FPA PState.
Proof. djr_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagStdioJ.fprintf_diag_implJ_ok; eassumption. Qed.

Theorem FWRJ_RTBA : @fwrite_diag_implJ nstep_ok nexit mem_node MRS RT OUT_repA ERR_repA IO_FPA PState.
Proof. djr_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagStdioJ.fwrite_diag_implJ_ok; eassumption. Qed.

Theorem READJ_RTBA : @read_implJ nstep_ok nexit mem_node MRS RT PState.
Proof. djr_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJ.read_implJ_ok; eassumption. Qed.

Theorem OPNJ_RTBA : @open_implJ nstep_ok nexit mem_node MRS RT PState.
Proof. djr_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJ.open_implJ_ok; eassumption. Qed.

Theorem CLSJ_RTBA : @close_implJ nstep_ok nexit mem_node MRS RT PState.
Proof. djr_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJ.close_implJ_ok; eassumption. Qed.

Theorem EXITJ_RTBA : @exit_implJ nstep_ok nexit mem_node MRS RT OUT_repA ERR_repA XENVA PState ps_so set_so_ps.
Proof. djr_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagStdioJ.exit_implJ_ok; eassumption. Qed.

(*            (    /     section 4): the harness's STREAM open at J at RTBA (DiagIoJF.open_implJF_ok at the guarded
   NOpen step, H_open := djr_open), for ZL2W/RtOpenAXJK's OPNJ and ZL2W/RtM2FileAX's OPNJ *)
Theorem OPNJF_RTBA : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoIfaceJF.open_implJF nstep_ok nexit mem_node MRS RT PState.
Proof. djr_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJF.open_implJF_ok; eassumption. Qed.

(*            (    item 4 /                     item 1): the harness's getcwd(buf, 2) at J at RTBA
   (DiagIoJG.getcwd_implJ_ok; AF_GCW := djr_GCW, H_getcwd := djr_getcwd, H_getcwd_ns := djr_getcwd_ns), for the
   getcwd AX instance *)
Theorem GETCWDJ_RTBA : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoIfaceJG.getcwd_implJ nstep_ok nexit mem_node MRS RT PState.
Proof.
  djr_facts. pose proof djr_GCW as HGCWc.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJG.getcwd_implJ_ok; eassumption.
Qed.

End DrvJRtba.
