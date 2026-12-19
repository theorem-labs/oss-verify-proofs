(** * MgH.ImplMg — minigzip_fuzzer's program on GSt refines the machine from its entry (       , 2026-11-03; TL 19:05Z
      item 1,         18:57Z item 1: the twin of GzD/ImplGz,               's, moved to minigzip's image)

    - [main_stmt_mm MM]: Driver_iface's rmain_stmt on GSt for ANY main model [MM] (GzD/DrvMainGz's and MgH/MgDrvMain's
      [rmain_gz_stmt] are it at their [main_model_g], with [RQEXIT_g] unfolded);
    - [exit_impl_gm]: DrvMainGz's [exit_impl_g] (P/Exit's [exit_from_at_exit] at GSt's stdout), copied;
    - [impl_from_main_mm]: ImplGz's [impl_gz_from_main] for the program [startup_g ;; MM argv ;; exit_model] at any
      [MM]: startup is submission 5's [startup_spec], main is the premise (at the entry's ceiling, every run draw),
      exit is [exit_impl_gm];
    - [impl_mg_from_main]: that at             's MgP/MgProg [prog_mg], whose main model is Spec/Driver's
      [main_model] over [run_mg].  When the sealed main model lands (TL 19:05Z item 2), only [MM] here moves.
    The proof is ImplGz's, word for word, with the program unfolded in the statement. NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Frame Tac ITree Nodes RegsEquiv Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Startup.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Exit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_stdio_exit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Driver_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU Require Import TopLevel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** GSt's stdout getter and setter (DrvMainGz's, copied). *)
Lemma gm_get_set : forall (g : GSt) so, ps_so (gs_p (set_p (set_so_ps so (gs_p g)) g)) = so.
Proof. intros [[? ? ? ?] ? ?] so; reflexivity. Qed.
Lemma gm_set_set : forall (g : GSt) so so',
  set_p (set_so_ps so' (gs_p (set_p (set_so_ps so (gs_p g)) g))) (set_p (set_so_ps so (gs_p g)) g)
  = set_p (set_so_ps so' (gs_p g)) g.
Proof. intros [[? ? ? ?] ? ?] so so'; reflexivity. Qed.
Lemma gm_set_get : forall (g : GSt), set_p (set_so_ps (ps_so (gs_p g)) (gs_p g)) g = g.
Proof. intros [[? ? ? ?] ? ?]; reflexivity. Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** Exit on GSt (DrvMainGz's [exit_impl_g], copied). *)
Lemma exit_impl_gm : forall (g : GSt) (Q : Empty_set -> GSt -> machine_state -> Prop) code ms,
  at_exit ps_so code (gs_p g) ms -> implM usegs (exit_model io_g code) g Q ms.
Proof.
  intros g Q code ms H.
  exact (exit_from_at_exit (fun g => ps_so (gs_p g)) (fun so g => set_p (set_so_ps so (gs_p g)) g)
           (MgU.P.F_stdio_exit.stdio_exit_proof (fun g => ps_so (gs_p g)) (fun so g => set_p (set_so_ps so (gs_p g)) g)
              gm_get_set gm_set_set gm_set_get) g Q code ms H).
Qed.

(** Driver_iface's rmain_stmt on GSt, for any main model, from any state over submission 5's initial PState. *)
Definition main_stmt_mm (MM : list (list Z) -> M GSt Z) : Prop :=
  forall (sp0 : word) (argv envp : list (list byte)) (uid : word) (ms : machine_state) (g0 : GSt),
    gs_p g0 = ps_init (reservedZ usegs) -> gfd_ok g0 ->
    valid_sp sp0 -> ceil_ok sp0 -> valid_argv argv -> valid_envp envp ->
    entry_stack_fits sp0 argv envp ->
    InitMem.launch_ok run_la sp0 (ed_top run_draw) argv envp run_execfn ->
    at_main sp0 argv envp uid ms ->
    implM usegs (MM (argv_Z argv)) g0 (fun code g ms' => at_exit ps_so code (gs_p g) ms') ms.

End WithCeiling0.

(** The program startup ;; main ;; exit refines the machine, for any main model that meets [main_stmt_mm] at the
    entry's ceiling (ImplGz's [impl_gz_from_main], word for word). *)
Theorem impl_from_main_mm : forall (en : ExecEntry) (inp : ProcInput) (mo : Model)
    (MM : list (list Z) -> M GSt Z),
    (forall RN__ : RunRnd, @main_stmt_mm (ceiling_of_sp (bv_unsigned (en_sp en))) RN__ MM) ->
    gfd_ok (gs_init usegs mo) ->
    valid_entry (mkImage usegs Tgt_minigzip_fuzzer_ubsan.M.init_pc Tgt_minigzip_fuzzer_ubsan.M.phdrs) en inp ->
    valid_input inp ->
    impl usegs (at_node usegs)
         (ebind (Monad.mbind startup_g (fun _ =>
                 Monad.mbind (MM (argv_Z (in_argv inp))) (fun code => exit_model io_g code)) (gs_init usegs mo))
                (fun p => match fst p : Empty_set with end))
         (epost (fun (_ : unit) (_ : machine_state) => True))
         (ms0 usegs Tgt_minigzip_fuzzer_ubsan.M.init_pc Tgt_minigzip_fuzzer_ubsan.M.phdrs en inp).
Proof.
  intros [sp0 brk mbase draw] inp mo MM MAIN GFD VE VI.
  (* c0dd863a / 727 (GzD/ImplGz's form, gz-pl p06): the entry's launch conjunct (LOK), the start-up's launch
     (VLAUNCH), and the launch's RunRnd *)
  pose proof (valid_input_launch inp VI) as VLAUNCH.
  rewrite (valid_entry_sv48 _ _ _ (valid_input_va_size _ VI)) in VE.
  destruct VE as (VSP & _ & _ & FITS & LOK). destruct VI as (VARGV & VENVP & _).
  cbn [en_sp en_brk en_draw en_mmap_base] in *.

  set (RN0 := run_rnd_of inp sp0 mbase draw).

  set (CE0 := ceiling_of_sp (bv_unsigned sp0)).
  assert (CEIL : @ceil_ok CE0 sp0).
  { unfold ceil_ok. subst CE0. destruct VSP as (SPL & SPH & SP16). unfold sp_window_lo, sp_window_hi in *.
    rewrite (ceiling_of_sp_eq (bv_unsigned sp0)) by lia. lia. }
  unfold ms0. cbn [en_sp en_draw en_mmap_base].
  set (s0 := gs_init usegs mo).
  eapply (impl_ebind _ _ _ _ _ (fun (_ : Empty_set * GSt) (_ : machine_state) => True)).
  2:{ intros [v ?] ms' _. destruct v. }
  unfold Monad.mbind at 1.
  eapply (impl_ebind _ _ _ _ _ (fun (p : unit * GSt) ms' => @at_main sp0 (in_argv inp) (in_envp inp) (in_uid inp) RN0 ms' /\ snd p = s0)).
  - unfold startup_g, Monad.mbind.
    eapply (impl_ebind _ _ _ _ _ (fun (p : Z * GSt) ms' => @at_main sp0 (in_argv inp) (in_envp inp) (in_uid inp) RN0 ms' /\ snd p = s0)).
    + exact (impl_msys_of_enode usegs _ _ _ _ _ (startup_spec sp0 brk mbase inp draw VSP VARGV VLAUNCH LOK)).
    + intros [a s] ms' [H Hs]. cbn in H, Hs. cbn [fst snd]. apply impl_ret_ok. apply evt_done. cbn. auto.
  - intros [u s] ms' [AM Hs]. cbn in Hs. subst s. cbn [fst snd].
    change (implM usegs
              (Monad.mbind (MM (argv_Z (in_argv inp))) (fun code => exit_model io_g code))
              s0 (fun _ _ _ => True) ms').
    eapply (implM_bind usegs).
    + exact (MAIN RN0 sp0 (in_argv inp) (in_envp inp) (in_uid inp) ms' s0 eq_refl GFD VSP CEIL VARGV VENVP FITS
                 ltac:(first [exact (run_launch_ok sp0 brk mbase inp draw LOK) | eapply run_launch_ok; eassumption]) AM).
    + intros code s' ms'' AE. apply exit_impl_gm. exact AE.
Qed.

(** At             's [prog_mg]: its main model is Spec/Driver's [main_model] over [run_mg]. *)
Theorem impl_mg_from_main : forall {DS IS : Type} (en : ExecEntry) (inp : ProcInput) (mo : Model)
    (gops : forall CE__ : Ceiling, gz_ops (M GSt) gptr DS IS) (gfuel : nat) (strerror : Z -> list Z)
    (out : list Z -> M GSt unit),
    (forall RN__ : RunRnd,
       @main_stmt_mm (ceiling_of_sp (bv_unsigned (en_sp en))) RN__
         (main_model io_g (@drv_malloc_g (ceiling_of_sp (bv_unsigned (en_sp en))))
            (@drv_free_g (ceiling_of_sp (bv_unsigned (en_sp en)))) ustage_mg
            (fun _ => mret tt)
            (@run_mg (ceiling_of_sp (bv_unsigned (en_sp en))) DS IS (gops (ceiling_of_sp (bv_unsigned (en_sp en))))
               gfuel strerror out)
            (mret 0))) ->
    gfd_ok (gs_init usegs mo) ->
    valid_entry (mkImage usegs Tgt_minigzip_fuzzer_ubsan.M.init_pc Tgt_minigzip_fuzzer_ubsan.M.phdrs) en inp ->
    valid_input inp ->
    impl usegs (at_node usegs)
         (@prog_mg (ceiling_of_sp (bv_unsigned (en_sp en))) DS IS (gops (ceiling_of_sp (bv_unsigned (en_sp en))))
            gfuel strerror out usegs ustage_mg mo (in_argv inp))
         (epost (fun (_ : unit) (_ : machine_state) => True))
         (ms0 usegs Tgt_minigzip_fuzzer_ubsan.M.init_pc Tgt_minigzip_fuzzer_ubsan.M.phdrs en inp).
Proof.
  intros DS IS en inp mo gops gfuel strerror out MAIN GFD VE VI.
  exact (impl_from_main_mm en inp mo _ MAIN GFD VE VI).
Qed.
