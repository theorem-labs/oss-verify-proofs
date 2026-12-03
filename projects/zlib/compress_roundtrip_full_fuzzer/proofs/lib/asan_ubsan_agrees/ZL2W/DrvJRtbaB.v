(** * ZL2W.DrvJRtbaB (       ,           ;           s2: the DrvJRtba twin at B).  NEW.
    FileBX's three driver slots at W5E's RTBA, each in unit-d's ZL2W/DrvJRtba form (step := nstep_ok,
    silent := mem_node, MR := MRS, RT := RTBA at the run's ceiling / ASan reservation / layout, St := PState), plus
    mmap-port's DrvJRtbaH read-into-a-client-buffer slot:
    - [OPNJ_RTBA] / [CLSJ_RTBA] / [READJ_RTBA]: ZL2W/DiagIoJB's open_ / close_ / read_implJ_ok (the carry of
      ZL2W/DiagIoJ over DiagIoB / DiagIoIfaceB and the gated        JLiftIoB / DiagIoIfaceJB);
    - [READJH_RTBA]: ZL2W/DiagIoJHB.read_implJH_ok (      ).
    Their premises at the instance:
    - the runtime facts: AF := W5E/RtbaSlotsA.AF_RTBA; RIP := W5B/A/R_isPoisoned.rip_proof; AF_SHW :=
      W5E/RtbaLiftV.rtba_shw; AF_ICPT := ZL2W/DrvRtaConstsB.rtaD_icpt through W5E/RtbaLiftV.rtba_ART_A;
      ARTM_ms := W5B/A/RT_facts0.rta_mat_stable; ARTM_vm below (as DrvJRtba's);
    - the model laws:       's W5D/JInstS.MRS_mat / MRS_fdfs / MRS_wfds / MRS_std, as is (MRS reads only Layout's
      four shadow bounds, and W5A/A and W5B/A Layout give them the same values);
    - the node facts at nstep_ok and Lib/Nodes' nexit (image-free; DrvJRtba's own lemmas).
    No Module alias: every name is written in full. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad
  Specs Run.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_consts. Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_qck.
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
(*          (    s1, as           ): the stream open's J text and its discharge (OPNJF_RTBA) *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoIfaceJFB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJFB.
Import ListNotations.
Open Scope Z_scope.

Section DrvJRtbaB.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RT := (@RTBA CE__ AR__ LAY).

(** ** the runtime facts at RTBA *)
Lemma djr_AF : art_facts RT.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.AF_RTBA CE__ AR__ LAY). Qed.

Lemma djr_RIP : rip_stmt.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.rip_proof. Qed.

Lemma djr_SHW : forall (B : rts RT) (m : mem) p n, ART RT B m -> 0 < n -> rng_class RT B p n -> qc_words m p n /\ region_in_mem p n.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.rtba_shw CE__ AR__ LAY). Qed.

Lemma djr_ICPT : forall (B : rts RT) (m : mem), ART RT B m -> icpt_consts m.
Proof.
  intros B m H.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvRtaConstsB.rtaD_icpt (fst B) m
           (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.rtba_ART_A CE__ AR__ LAY B m H)).
Qed.

Lemma djr_ARTM_ms : forall (B : rts RT), mat_stable (ARTM RT B).
Proof. intros B. exact (rta_mat_stable (fst B)). Qed.

(** ARTM at RTBA is ARTM_A of the RTA half, which reads the VM maps and the lazy list only *)
Lemma djr_ARTM_vm : forall (B : rts RT) mo mo', vm_same mo mo' -> ARTM RT B mo -> ARTM RT B mo'.
Proof.
  intros B mo mo' VS H. change (ARTM_A (fst B) mo'). change (ARTM_A (fst B) mo) in H.
  pose proof (eager_used_vm_same mo mo' VS) as EU. destruct VS as (E1 & E2 & _ & _ & _ & EK).
  unfold ARTM_A, artm_sys, lazy_in_maps_A, confined0, shadow_lazy, maps_zbound, maps_res_apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA_madv.noaccess_pos,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.BackingAlgebra.model_ivs_wf in *.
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
(*          (    s1, the B twin of           's A lines): the harness's stream open NOpen is guarded as NOpenR
   (RtPairA.nstep_ok); this is ZL2W/DiagIoJFB's H_open *)
Lemma djr_open : forall path mo rsp mo' evs,
  nstep_ok (NOpen path) mo rsp mo' evs <-> nsafe_rt (NOpen path) mo /\ nstep_rt (NOpen path) mo rsp mo' evs.
Proof. intros. unfold nstep_ok. split; intros [X Y]; split; assumption. Qed.
(*          (   , as           ): fstat at NFstat, guarded by Lib/Nodes' nsafe (fstat_safe) *)
Lemma djr_fstat : forall fd sb mo rsp mo' evs,
  nstep_ok (NFstat fd sb) mo rsp mo' evs <-> nsafe (NFstat fd sb) mo /\ nstep_rt (NFstat fd sb) mo rsp mo' evs.
Proof. intros. unfold nstep_ok. split; intros [X Y]; split; assumption. Qed.
(*          (   , as           ): getcwd at NGetcwd (mem_granted is True there) *)
Lemma djr_getcwd : forall buf size mo rsp mo' evs,
  nstep_ok (NGetcwd buf size) mo rsp mo' evs <-> nstep_rt (NGetcwd buf size) mo rsp mo' evs.
Proof. intros. unfold nstep_ok. cbn [mem_granted]. tauto. Qed.
Lemma djr_getcwd_ns : forall buf size, ~ mem_node (NGetcwd buf size).
Proof. intros buf size H. exact H. Qed.
(**          (   , CALL C): the v6 driver's open NOpenR: a granted step is a safe one (RtPairA.nstep_ok's guard), and
    NOpenR is not a memory node; with MRS_cwd and MRS_unpin (W5D/JInstS) these are JLiftIoB's open facts *)
Lemma djr_openR : forall path mo rsp mo' evs,
  nstep_ok (NOpenR path) mo rsp mo' evs <-> nsafe (NOpenR path) mo /\ nstep_rt (NOpenR path) mo rsp mo' evs.
Proof. intros. unfold nstep_ok. split; intros [X Y]; split; assumption. Qed.
Lemma djr_openR_ns : forall path, ~ mem_node (NOpenR path).
Proof. intros path H. exact H. Qed.

Lemma djr_noexit : forall n mo code mo', match n with NExit _ => False | _ => True end -> ~ nexit n mo code mo'.
Proof. intros n mo code mo' Hn H. destruct n; cbn [nexit] in H; tauto. Qed.

(** every premise of the J theorems, at the instance, as hypotheses *)
Local Ltac djr_facts :=
  pose proof djr_AF as HAF; pose proof djr_RIP as HRIP; pose proof djr_SHW as HSHW;
  pose proof djr_ICPT as HICPT; pose proof djr_ARTM_ms as HMS; pose proof djr_ARTM_vm as HVM;
  pose proof MRS_mat as HMRm; pose proof djr_io_ns as HNS; pose proof MRS_fdfs as HMRf; pose proof MRS_wfds as HMRw;
  pose proof djr_close as HCL; pose proof djr_noexit as HNX; pose proof djr_read as HRD; pose proof djr_open as HOP;
  pose proof MRS_std as HMRs; pose proof MRS_cwd as HMRc; pose proof MRS_unpin as HMRu;
  pose proof djr_openR as HOPR; pose proof djr_openR_ns as HNSR;
                       pose proof djr_fstat as HFST; pose proof djr_getcwd as HGCW; pose proof djr_getcwd_ns as HNSG.

(** ** FileBX's slots *)
Theorem READJ_RTBA : @read_implJ nstep_ok nexit mem_node MRS RT PState.
Proof. djr_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJB.read_implJ_ok; eassumption. Qed.

Theorem OPNJ_RTBA : @open_implJ nstep_ok nexit mem_node MRS RT PState.
Proof. djr_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJB.open_implJ_ok; eassumption. Qed.

Theorem CLSJ_RTBA : @close_implJ nstep_ok nexit mem_node MRS RT PState.
Proof. djr_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJB.close_implJ_ok; eassumption. Qed.

Theorem READJH_RTBA : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJHB.read_implJH nstep_ok nexit mem_node MRS RT PState.
Proof.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJHB.read_implJH_ok nstep_ok nexit mem_node MRS RT PState djr_AF
           djr_ICPT djr_SHW djr_RIP djr_ARTM_ms djr_ARTM_vm MRS_mat djr_io_ns MRS_fdfs MRS_wfds djr_noexit djr_read).
Qed.

(*          (    s1, the B twin of           's OPNJF_RTBA): the harness's STREAM open at J at RTBA
   (DiagIoJFB.open_implJF_ok at the guarded NOpen step, H_open := djr_open), for ZL2W/RtOpenBXJK's OPNJ and
   ZL2W/RtM2FileBX's OPNJ *)
Theorem OPNJF_RTBA : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoIfaceJFB.open_implJF nstep_ok nexit mem_node MRS RT PState.
Proof. djr_facts. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJFB.open_implJF_ok; eassumption. Qed.

End DrvJRtbaB.
