(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]




 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Tac ITree Nodes Decode RegsEquiv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StartupM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg StdioFiles Startup_A Startup Exit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Image.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Malloc PState Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DriverD ProgD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** the start-up ([msys NSetTid] then [mret tt]) followed by an ordinary program [k] (the fit/F1u2 pool kept only the choice variant
    Common/StartupMC.startup_implMC_of; this is Common/StartupM.startup_implM_of of the full trees, e.g. fit/F1a, verbatim) *)
Section StartupM.
  Variable segs : list Segment.
  Lemma startup_implM_of : forall {St B : Type} (s : St) (k : unit -> @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M St B)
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
End StartupM.

(** ** Composition *)
Section Compose.
  (** the abstract target actions of gs's DslSpec/ProgD (the VM's model [runDP] is fixed by them) *)
  Variable zstepD : N -> DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : ZIface.zstrm -> DeflateState.deflate_state -> DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : ZIface.zstrm -> InflateState.inflate_state -> DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> ZIface.zstrm -> InflateState.inflate_state -> list Z.
  #[local] Notation RUN := (runDP zstepD zkill_def zkill_inf zser_def zser_inf).

  Hypothesis STDIO_EXIT : stdio_exit_spec_stmt ps_so set_so_ps.
  (** [main]'s obligation is indexed by the run constants (canary / secret / grant top, DP/RunDraw); the driver proves it for EVERY
      instance (DP/RF_main.plain_main_proof), this file instantiates it per entry ([RunConst.run_consts_of]). *)
  (* port727 (       , the class text): the main statement takes the launch class too (this driver's ported
     RDriver_iface pmain_stmt, Context {rc} {rl} then runD), as row 14's Plain/PlainImpl port states it. *)
  Hypothesis MAIN : forall (rc : runConstT) (rl : runLaunchT), @pmain_stmt rc rl RUN.

  (** exit from its entry predicate [pat_exit] (= DP/Exit.exit_spec's PRE) *)
  Lemma pexit_from_pat_exit : forall (rc : runConstT) (s : PState) (Q : Empty_set -> PState -> machine_state -> Prop) code ms,
    pat_exit code s ms -> implM psegs (Driver.exit_model Prog.io code) s Q ms.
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

  (** main ;; exit from [pat_main], at the run-constant instance [rc] of this entry *)
  Lemma pmain_exit_from_pat_main : forall (rc : runConstT) (rl : runLaunchT) (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) ms
      (Q : Empty_set -> PState -> machine_state -> Prop),
    dvalid_sp sp0 argv envp -> valid_argv argv -> valid_envp envp -> SECRET = InitMem.draw_secret draw ->
    pat_main sp0 argv envp uid hw draw CAN ms ->
    implM psegs
      (mbind (main_modelD Prog.io raw_malloc raw_free PREAD_STAGE RUN (argv_Z argv))
             (fun code => exit_model Prog.io code))
      (ps_init (reservedZ psegs) ATOP) Q ms.
  Proof.
    intros rc rl sp0 argv envp uid hw draw ms Q VSP VARGV VENVP HSEC AM.
    eapply (Monad.implM_bind psegs).
    - exact (MAIN rc rl sp0 argv envp uid hw draw ms VSP VARGV VENVP HSEC AM).
    - intros code s' ms'' AE. cbn in AE. apply (pexit_from_pat_exit rc). exact AE.
  Qed.

  (** THE per-image [impl] conjunct for the DSL program tree [ProgD.progDsl] *)
  Theorem plain_impl_from_main : forall (en : ExecEntry) (inp : ProcInput),
      valid_entry (mkImage psegs p_init_pc p_phdrs) en inp ->
      valid_input_either inp ->
      impl psegs (at_node psegs) (progDsl zstepD zkill_def zkill_inf zser_def zser_inf psegs PREAD_STAGE inp en)
           (epost (fun (_ : unit) (_ : machine_state) => True))
           (ms0 psegs p_init_pc p_phdrs en inp).
  Proof.
    intros [sp0 brk mb draw] inp VE VI.
    rewrite (valid_entry_either _ _ _ _ _ _ _ _ VI) in VE.   (* spec             Sv48 window *)
    (* port727 (       , as row 14's Plain/PlainImpl port): the entry's launch conjunct LOK and the input's
       valid_launch (valid_input_either's 12th conjunct, Run.v) feed the start-up and the main statement's launch
       fact; the input stays whole. *)
    destruct VE as (VSP & _ & _ & VFIT & LOK).
    pose proof (valid_input_either_launch _ VI) as VLAUNCH.   (*         by name (TopLevel), not by position *)
    destruct VI as (VARGV & VENVP & _).
    unfold ms0. cbn [en_sp en_draw en_mmap_base en_brk].
    unfold progDsl, progD_itree.
    (* the run constants of THIS entry *)
    set (rc := run_consts_of (mkEntry sp0 brk mb draw) (pcanary draw) VSP).
    change (entry_atop (mkEntry sp0 brk mb draw)) with (@ATOP rc).
    set (s0 := PState.ps_init (Image.reservedZ psegs) (@ATOP rc)).
    eapply (impl_ebind _ _ _ _ _ (fun (_ : Empty_set * PState) (_ : machine_state) => True)).
    2:{ intros [v ?] ms' _. destruct v. }
    unfold prog_withD, Prog.startup.
    change (implM psegs
              (mbind (mbind (msys NSetTid dec_set_tid) (fun _ => mret tt))
                     (fun _ => mbind (main_modelD Prog.io raw_malloc raw_free PREAD_STAGE RUN (argv_Z (in_argv inp)))
                                     (fun code => exit_model Prog.io code)))
              s0 (fun _ _ _ => True) (init_ms psegs p_init_pc p_phdrs sp0 mb draw inp)).
    (* port727 (       ): the launch's constants (RunConst.run_launch_of) and the start-up over         's launch *)
    set (rl := run_launch_of inp sp0 mb draw).
    eapply (startup_implM_of psegs s0 _ _
              (@pat_main rl sp0 (in_argv inp) (in_envp inp) (in_uid inp) (in_hwcap inp) draw (pcanary draw))).
    - eapply pstartup_spec; eassumption.
    - intros ms' AM.
      assert (VD : @dvalid_sp rc rl sp0 (in_argv inp) (in_envp inp)).
      { split; [exact VSP|]. split; [reflexivity|]. split; [exact VFIT|].
        subst rl. eapply run_launch_ok; eassumption. }
      apply (pmain_exit_from_pat_main rc rl sp0 (in_argv inp) (in_envp inp) (in_uid inp) (in_hwcap inp) draw ms' _ VD VARGV VENVP eq_refl AM).
  Qed.
End Compose.
