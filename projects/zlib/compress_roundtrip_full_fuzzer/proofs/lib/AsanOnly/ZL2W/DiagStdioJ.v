(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.DiagStdioJ (unit-d,           ; R1 option 2, the stdio twins at J).  NEW.
    W5D/DrvContractsJ's VPR / FPR / FWR / EXIT (      ,         ), each the corollary of my A-world implM theorem
    (ZL2W/DiagVprA, DiagFprA, DiagFwrA, DiagExitA) by ZL2W/JLiftIo's lift [JM_of_implM]: the callee models issue only
    writev on fd 1 / 2, stdout's TIOCGWINSZ ioctl and the exit (ZL2W/JStdioIo's [allM_*]).
    The J instance is a parameter under JLiftIo's instance facts (      's MRJ laws, W5D/JInstA, and A4's nstep_ok). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes Core.Lib.NodesRt Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Driver.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_vprintf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_iodefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_xdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.F_printf_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.DrvContractsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.DrvContractsJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.JLiftIo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.JStdioIo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DiagVprA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DiagFprA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DiagFwrA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DiagExitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.

Section DiagStdioJ.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
(** the A-world facts of my implA theorems *)
Hypothesis AF : art_facts RT.
Hypothesis RIP : rip_stmt.
Hypothesis AF_SHW : forall Σ m p n, ART RT Σ m -> 0 < n -> rng_class RT Σ p n -> qc_words m p n /\ region_in_mem p n.
Hypothesis AF_PF : forall Σ m, ART RT Σ m -> pf_consts m.
Hypothesis AF_ICPT : forall Σ m, ART RT Σ m -> icpt_consts m.
Hypothesis AF_XIT : forall Σ m, ART RT Σ m -> xit_rt m.
(** JLiftIo's instance facts *)
Hypothesis ARTM_ms : forall Σ, mat_stable (ARTM RT Σ).
Hypothesis ARTM_vm : forall Σ mo mo', vm_same mo mo' -> ARTM RT Σ mo -> ARTM RT Σ mo'.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis H_io_ns : forall n,
  match n with NWritev _ _ | NOpen _ | NRead _ _ _ | NClose _ | NIoctl _ _ | NExit _ => ~ silent n | _ => True end.
(** r3 (      's MRS,          ): MR equates the fd tables and the files, and is kept by an fd-table update
    that leaves fds 1 and 2 alone; true of MRJ and of MRS (whose VM maps may differ) *)
Hypothesis MR_fdfs : forall mm mo, MR mm mo -> m_fds mo = m_fds mm /\ m_fs mo = m_fs mm.
Hypothesis MR_wfds : forall mm mo f, MR mm mo ->
  fd_lookup f (Z_to_bv 64 1) = fd_lookup (m_fds mo) (Z_to_bv 64 1) ->
  fd_lookup f (Z_to_bv 64 2) = fd_lookup (m_fds mo) (Z_to_bv 64 2) -> MR (with_fds f mm) (with_fds f mo).
Hypothesis H_close : forall fd mo rsp mo' evs, step (NClose fd) mo rsp mo' evs <-> nstep_rt (NClose fd) mo rsp mo' evs.
Hypothesis H_noexit : forall n mo code mo', match n with NExit _ => False | _ => True end -> ~ nexit n mo code mo'.
Hypothesis H_read : forall fd buf count mo rsp mo' evs,
  step (NRead fd buf count) mo rsp mo' evs <-> nstep_rt (NRead fd buf count) mo rsp mo' evs.
(*            (team-lead     item 2): the Section hypothesis H_open (the UNGUARDED NOpen form) is dropped: no proof
   here uses it (it stood only in the Proof using lists), and since JK4 the instance's step at NOpen is guarded
   (RtPairA.nstep_ok; DrvJRtba.djr_open), so no instance could give the unguarded form. *)
Hypothesis MR_std : forall mm mo, MR mm mo ->
  fd_lookup (m_fds mo) (Z_to_bv 64 1) <> None /\ fd_lookup (m_fds mo) (Z_to_bv 64 2) <> None.
Hypothesis H_writev : forall fd bufs mo rsp mo' evs,
  step (NWritev fd bufs) mo rsp mo' evs <-> nstep_rt (NWritev fd bufs) mo rsp mo' evs.
Hypothesis MR_chan : forall mm mo, MR mm mo -> forall k, (k = 1 \/ k = 2) ->
  fd_lookup (m_fds mo) (Z_to_bv 64 k) = Some (FdChannel (Z_to_bv 64 k)).
Hypothesis H_ioctl : forall fd req mo rsp mo' evs,
  step (NIoctl fd req) mo rsp mo' evs <-> nstep_rt (NIoctl fd req) mo rsp mo' evs.
Hypothesis H_exitN : forall c mo code mo', nexit (NExit c) mo code mo' <->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Nodes.nexit (NExit c) mo code mo'.
Hypothesis H_exitS : forall c mo rsp mo' evs, ~ step (NExit c) mo rsp mo' evs.

Local Ltac lift :=
  apply (JM_of_implM step nexit silent MR RT ARTM_ms ARTM_vm MR_mat H_io_ns MR_fdfs MR_wfds H_close H_noexit H_read
           H_writev MR_chan H_ioctl H_exitN H_exitS).

Theorem vprintf_emit0_implJ_ok : forall (St : Type) (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.DrvContractsJ.vprintf_emit0_implJ step nexit
    silent MR RT OUT_repA ERR_repA IO_FPA
    get_so set_so.
Proof using AF RIP AF_SHW AF_PF ARTM_ms ARTM_vm MR_mat H_io_ns MR_fdfs MR_wfds H_close H_noexit H_read MR_std H_writev
  MR_chan H_ioctl H_exitN H_exitS.
  intros St get_so set_so. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.DrvContractsJ.vprintf_emit0_implJ. intros.
  lift; [apply allM_stdout_vprintf|].
  eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagVprA.vprintf_emit0_implA_ok RT AF
    RIP AF_SHW AF_PF St get_so set_so);
    eassumption.
Qed.

Theorem fprintf_diag_implJ_ok : forall (St : Type),
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.DrvContractsJ.fprintf_diag_implJ step nexit
    silent MR RT OUT_repA ERR_repA IO_FPA St.
Proof using AF RIP AF_SHW AF_PF ARTM_ms ARTM_vm MR_mat H_io_ns MR_fdfs MR_wfds H_close H_noexit H_read MR_std H_writev
  MR_chan H_ioctl H_exitN H_exitS.
  intros St. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.DrvContractsJ.fprintf_diag_implJ. intros.
  lift; [apply allM_s_diag|].
  eapply (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagFprA.fprintf_diag_implA_ok RT AF
    RIP AF_SHW AF_PF St); eassumption.
Qed.

Theorem fwrite_diag_implJ_ok : forall (St : Type),
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.DrvContractsJ.fwrite_diag_implJ step nexit
    silent MR RT OUT_repA ERR_repA IO_FPA St.
Proof using AF AF_ICPT ARTM_ms ARTM_vm MR_mat H_io_ns MR_fdfs MR_wfds H_close H_noexit H_read MR_std H_writev
  MR_chan H_ioctl H_exitN H_exitS.
  intros St. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.DrvContractsJ.fwrite_diag_implJ. intros.
  lift; [apply allM_stderr_fwrite|].
  eapply (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagFwrA.fwrite_diag_implA_ok RT AF
    AF_ICPT St); eassumption.
Qed.

Theorem exit_implJ_ok : forall (St : Type) (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.DrvContractsJ.exit_implJ step nexit silent MR RT
    OUT_repA ERR_repA XENVA
    get_so set_so.
Proof using AF AF_XIT ARTM_ms ARTM_vm MR_mat H_io_ns MR_fdfs MR_wfds H_close H_noexit H_read MR_std H_writev
  MR_chan H_ioctl H_exitN H_exitS.
  intros St get_so set_so. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.DrvContractsJ.exit_implJ.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st code lo Q.
  intros.
  apply (JM_mono step nexit silent MR RT _ st (fun a s' Σ' ms' => Σ' = Σ /\ (fun (_ : Empty_set) (_ : St) (_ : machine_state) => False) a s' ms')).
  - lift; [apply allM_exit_model|].
    eapply (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagExitA.exit_implA_ok RT AF AF_XIT
      St get_so set_so); eassumption.
  - intros [].
Qed.

End DiagStdioJ.
