(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp.bitvector Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ITree Nodes NodesEvs Decode RelSpecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Sim MPaths STree Malloc Stdio PState Driver Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DriverD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ProgD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import ExitIn VmNoExit NoExitDrv InstNoExit RunStatus ReadFrame MainCode.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Definition S3 : list word := [Z_to_bv 64 0; Z_to_bv 64 2; Z_to_bv 64 3].

Lemma exit_in_S3 : forall code mo, code = 0 \/ code = 2 \/ code = 3 -> exit_in S3 (NExit code) mo.
Proof.
  intros code mo H. unfold exit_in, S3. destruct H as [H|[H|H]]; subst code;
    [left| right; left| right; right; left]; apply bv_eq; vm_compute; reflexivity.
Qed.

 
Lemma startup_fsys : forall s mo tr x mo',
  tpath nstep (startup s) mo tr x mo' -> m_fsys mo' = m_fsys mo.
Proof.
  intros s mo tr x mo' Hp. unfold startup in Hp.
  apply tpath_sys_then' in Hp as (rsp & mo1 & evs & Hst & HC).
  assert (E1 : m_fsys mo1 = m_fsys mo).
  { cbn [nstep] in Hst. destruct Hst as (_ & t' & -> & Ht).
    destruct (m_tid mo); destruct Ht as [_ ->]; reflexivity. }
  destruct HC as [(_ & _ & -> & _)|(a & tr2 & _ & Hp & _)]; [exact E1|].
  cbv beta in Hp. apply (tpath_mret (st:=nstep)) in Hp as (_ & -> & _). exact E1.
Qed.

Section Prog.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
  Hypothesis LAWI : ARM_NOEXIT_lawS zstepD zkill_def zkill_inf zkill_gz.
  Hypothesis HSER : forall k p n,
    noexitD (DslZlibDS.z_serS (ptr:=bptr) ps_so set_so_ps zser_def zser_inf zser_gz zser_fd k p n).
  Variable rs : Z.

  #[local] Abbreviation RUN := (ProgD.runDP zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).

  Lemma nx_RUN : forall bitmap config payload, noexitM (RUN bitmap config payload).
  Proof.
    intros. destruct LAWI as (HS & HKD & HKI & HKG).
    unfold ProgD.runDP, DslZlibDS.runD_zlibSP, DslZlibDS.runD_zlibS.
    apply (nx_runD_zlibS_e raw_malloc raw_free ps_so set_so_ps zstepD zkill_def zkill_inf zkill_gz
             zser_def zser_inf zser_gz zser_fd nx_raw_malloc nx_raw_free HS HKD HKI HKG HSER).
  Qed.

  Lemma nx_main : forall argv, noexitM (main_modelD Prog.io raw_malloc raw_free rs RUN argv).
  Proof.
    intros argv. unfold main_modelD. cbv zeta. nxM.
    all: first [ apply nx_io_diag | apply nx_read_all | apply nx_raw_free | apply nx_RUN | idtac ].
  Qed.

  Lemma RUN_status : forall bitmap config payload s,
    tall (fun p => fst (fst p) = 0 \/ fst (fst p) = 3) (RUN bitmap config payload s).
  Proof. intros. unfold ProgD.runDP. apply runD_zlibSP_status. Qed.

  Theorem tree_exit_in : forall segs inp en lim,
    ~ counting_requested_fs (in_fs inp) (in_cwd inp) (in_argv inp) ->
    tsafe nstep nsafe (ProgD.progDsl zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd segs rs inp en)
      (mo0 segs lim en inp) ->
    tsafe nstep (exit_in S3)
      (ProgD.progDsl zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd segs rs inp en) (mo0 segs lim en inp).
  Proof.
    intros segs inp en lim HC HS.
    unfold ProgD.progDsl, ProgD.progD_itree in HS |- *.
    apply tsafe_ebind in HS as [HS _]. apply tsafe_ebind. split; [| intros tr [[] s'] mo' _].
    unfold ProgD.prog_withD in HS |- *.
    unfold mbind at 1 in HS. unfold mbind at 1.
    apply tsafe_ebind in HS as [_ HS2]. apply tsafe_ebind. split; [apply noexit_exit_in, nx_startup|].
    intros tr1 [u s1] mo1 Hp1. specialize (HS2 _ _ _ Hp1). cbv beta in HS2 |- *. cbn [fst snd] in HS2 |- *.
    pose proof (startup_fsys _ _ _ _ _ Hp1) as EF1.
    unfold mbind at 1 in HS2. unfold mbind at 1.
    apply tsafe_ebind in HS2 as [HSm _]. apply tsafe_ebind. split; [apply noexit_exit_in, nx_main|].
    intros tr2 [code s2] mo2 Hp2. cbv beta. cbn [fst snd].
    assert (HCODE : code = 0 \/ code = 2 \/ code = 3).
    { apply (main_code_not_counting rs RUN RUN_status (in_argv inp) s1 mo1 tr2 code s2 mo2); [| exact HSm| exact Hp2].
      rewrite (m_fs_of_fsys _ _ EF1), (m_cwd_of_fsys _ _ EF1). exact HC. }
    unfold exit_model. unfold mbind. apply tsafe_ebind. split; [apply noexit_exit_in, nx_io_exit|].
    intros tr3 [u3 s3] mo3 _. cbv beta. cbn [fst snd]. unfold msys, enode. cbn [tsafe].
    split; [apply exit_in_S3; exact HCODE|]. intros rsp mo4 evs Hst. cbn [nstep] in Hst. destruct Hst.
  Qed.
End Prog.
