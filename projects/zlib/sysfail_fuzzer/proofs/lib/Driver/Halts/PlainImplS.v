(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate PlainImplS to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Plain/PlainImpl.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Exec Step Frame Tac ITree Nodes Decode RegsEquiv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import StartupM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg StdioFiles Startup_A Startup Exit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Malloc PState Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DriverD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ProgD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
Section StartupMS.
  Variable segs : list Segment.
  Lemma startup_implM_ofS : forall {St B : Type} (s : St) (k : unit -> @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M St B)
      (Q : B -> St -> machine_state -> Prop) (P : machine_state -> Prop) ms0,
    impl segs (at_node segs) (enode NSetTid dec_set_tid) (epost (fun _ => P)) ms0 ->
    (forall ms', P ms' -> implM segs (k tt) s Q ms') ->
    implM segs (mbind (mbind (msys NSetTid dec_set_tid) (fun _ => mret tt)) k) s Q ms0.
  Proof.
    intros St B s k Q P ms0 H K.
    eapply implM_bind with (Q1 := fun _ s' ms' => P ms' /\ s' = s).
    - eapply implM_bind with (Q1 := fun _ s' ms' => P ms' /\ s' = s).
      + unfold implM, msys. eapply impl_epost_mono; [eapply (impl_enode_state segs NSetTid dec_set_tid s (fun _ => P)); exact H|].
        intros [t s'] ms' [HP Hs]; cbn in *. split; assumption.
      + intros t s' ms' [HP ->]. apply implM_ret. apply evt_done. split; [exact HP | reflexivity].
    - intros [] s' ms' [HP ->]. apply K. exact HP.
  Qed.
End StartupMS.

Section ComposeS.
  Variable zstepD : N -> DslMonad.MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> DslMonad.MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> DslMonad.MD PState bptr zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> DslMonad.MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
  #[local] Notation RUN := (ProgD.runDP zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).

   
  Hypothesis STDIO_EXIT : stdio_exit_spec_stmt ps_so set_so_ps.
   
  Hypothesis MAIN : forall (rc : runConstT) (rl : runLaunchT), @pmain_stmt rc rl RUN.

   
  Lemma pexit_from_pat_exitS : forall (rc : runConstT) (s : PState) (Q : Empty_set -> PState -> machine_state -> Prop) code ms,
    pat_exit code s ms -> implM psegsS (Driver.exit_model Prog.io code) s Q ms.
  Proof.
    intros rc s Q code ms H.
    destruct H as (ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
                   s2 & s3 & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & t &
                   td0 & td1 & td2 & td3 & guard & cdt & thr & sec & tm1 & -> & H).
    destruct H as (ST & TD & EXL & GF & FA & FIN & GCX & LCH & OFL & SIN & SOU & SEU & SOF & SEF & GG & GU & MI & Htp & Ha0 & Ht & LO & LOLO & SP47).
    unfold Prog.io.
    eapply (Exit.exit_spec ps_so set_so_ps STDIO_EXIT s Q);
      [exact ST | exact TD | exact EXL | exact GF | exact FA | exact FIN | exact GCX | exact LCH | exact OFL | exact SIN | exact SOU | exact SEU | exact SOF | exact SEF | exact GG | exact GU | exact MI | exact Htp | exact Ha0 | exact Ht | exact LO | exact LOLO | exact SP47].
  Qed.

   
  Lemma pmain_exit_from_pat_mainS : forall (rc : runConstT) (rl : runLaunchT) (sp0 : word) (argv envp : list (list BvBase.byte)) (uid hw : word) (draw : EntryDraw) (ms : machine_state)
      (Q : Empty_set -> PState -> machine_state -> Prop),
    dvalid_sp sp0 argv envp -> valid_argv argv -> valid_envp envp -> SECRET = InitMem.draw_secret draw ->
    pat_main sp0 argv envp uid hw draw CAN ms ->
    implM psegsS
      (mbind (main_modelD Prog.io raw_malloc raw_free PREAD_STAGE RUN (argv_Z argv))
             (fun code => exit_model Prog.io code))
      (ps_init (reservedZ psegsS) ATOP) Q ms.
  Proof.
    intros rc rl sp0 argv envp uid hw draw ms Q VSP VARGV VENVP HSEC AM.
    eapply (Monad.implM_bind psegsS).
    - exact (MAIN rc rl sp0 argv envp uid hw draw ms VSP VARGV VENVP HSEC AM).
    - intros code s' ms'' AE. cbn in AE. apply (pexit_from_pat_exitS rc). exact AE.
  Qed.

   
  Theorem plain_impl_from_mainS : forall (en : ExecEntry) (inp : ProcInput),
      valid_entry (mkImage psegsS p_init_pc p_phdrs) en inp ->
      valid_input_either inp ->
      impl psegsS (at_node psegsS)
           (ProgD.progDsl zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd psegsS PREAD_STAGE inp en)
           (epost (fun (_ : unit) (_ : machine_state) => True))
           (ms0 psegsS p_init_pc p_phdrs en inp).
  Proof.
    intros [sp0 brk mb draw] inp VE VI.
    rewrite (valid_entry_either _ _ _ _ _ _ _ _ VI) in VE.
    destruct VE as (VSP & _ & _ & VFIT & LOK).
    pose proof (valid_input_either_launch _ VI) as VLAUNCH.
    destruct VI as (VARGV & VENVP & _).
    unfold ms0. cbn [en_sp en_draw en_mmap_base en_brk].
    unfold ProgD.progDsl, ProgD.progD_itree.
    set (rc := run_consts_of (mkEntry sp0 brk mb draw) (pcanary draw) VSP).
    change (entry_atop (mkEntry sp0 brk mb draw)) with (@ATOP rc).
    set (s0 := PState.ps_init (Image.reservedZ psegsS) (@ATOP rc)).
    eapply (impl_ebind _ _ _ _ _ (fun (_ : Empty_set * PState) (_ : machine_state) => True)).
    2:{ intros [v ?] ms' _. destruct v. }
    unfold ProgD.prog_withD, Prog.startup.
    change (implM psegsS
              (mbind (mbind (msys NSetTid dec_set_tid) (fun _ => mret tt))
                     (fun _ => mbind (main_modelD Prog.io raw_malloc raw_free PREAD_STAGE RUN (argv_Z (in_argv inp)))
                                     (fun code => exit_model Prog.io code)))
              s0 (fun _ _ _ => True) (init_ms psegsS p_init_pc p_phdrs sp0 mb draw inp)).
    set (rl := run_launch_of inp sp0 mb draw).
    eapply (startup_implM_ofS psegsS s0 _ _
              (@pat_main rl sp0 (in_argv inp) (in_envp inp) (in_uid inp) (in_hwcap inp) draw (pcanary draw))).
    - eapply pstartup_spec; eassumption.
    - intros ms' AM.
      assert (VD : @dvalid_sp rc rl sp0 (in_argv inp) (in_envp inp)).
      { split; [exact VSP|]. split; [reflexivity|]. split; [exact VFIT|].
        subst rl. eapply run_launch_ok; eassumption. }
      apply (pmain_exit_from_pat_mainS rc rl sp0 (in_argv inp) (in_envp inp) (in_uid inp) (in_hwcap inp) draw ms' _ VD VARGV VENVP eq_refl AM).
  Qed.
End ComposeS.
