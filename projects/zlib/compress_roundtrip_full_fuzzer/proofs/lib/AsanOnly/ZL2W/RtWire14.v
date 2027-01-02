(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtWire14 (unit-d,           ;           s2 /          ). NEW.
    [14]                         (          s2: the in-place swap): the main's refinement is        's
    ZL2W/AsmTopRt14.zlib2_rt_top_14 (same statement) in place of AsmTopRt131.zlib2_rt_top_131, at l.31 and l.94; the
    two lines are unit-d's RtWire14          (        ). The same row for zlib 1.3.1 is one file with it now.
    The round trip's WIRING at 1.3.1, the machine half: the plain image halts at every valid entry and input whose
    whole model is forced-only. Together with the model half (ZL2W/RtWireModel: the model is forced-only at a
    per-input fuel, from pc-inflate's RT_MODEL) it proves H_MACH of pc-inflate's ZL2/Z2HaltsPlain, the one premise
    of the graded row zlib_compress_roundtrip_full_fuzzer_halts_plain (zlib-98kb).
    - [rt_whole]: the whole plain program as a model: the startup's set_tid, then Driver_rt.main_model at the
      Spec harness run [run_g (rt_prog_s cu_spec u2win_spec fuel)], then the exit.
    - [impl_rt_from_main]: the image refines [rt_whole] from its initial machine state (GzD/ImplGz's composition:
      W5P startup_spec, then zlib2_rt_top_131, then W5P Exit.exit_from_at_exit).
    [7706]          the proof lines are the plain tree's lps          port of this file, ZL2W/RtWire14 (same statements). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.RegsEquiv ubsan_halts.Lib.Image ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITreeFO
  Core.Lib.RegsEquivFO Core.Lib.MustExitTree Core.Lib.MustExitTreeFO Core.Lib.NodesRt.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.TopLevel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.Driver ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Startup.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.F_stdio_exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtCuSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.AsmTopRt14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.

Local Notation psegs := RtImage.rt_psegs.
Local Notation PC := Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc.
Local Notation PH := Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs.

Section Whole.
Context {CE__ : Ceiling}.

(** the Spec harness run at fuel [fuel] *)
Definition rt_run (fuel : nat) : Z -> list Z -> Monad.M PState Z :=
  run_g (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.rt_prog_s
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec fuel).

(** main, then the exit *)
Definition rt_main_exit (fuel : nat) (argv : list (list byte)) : Monad.M PState Empty_set :=
  Monad.mbind
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.main_model
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.io
       raw_malloc raw_free OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.pstage
         alloc_init (rt_run fuel) alloc_count
       (argv_Z argv))
    (fun code => Driver.exit_model (Driver.io_S ps_so set_so_ps) code).

(** the whole program: the startup's set_tid, then main and the exit *)
Definition rt_whole (fuel : nat) (argv : list (list byte)) : Monad.M PState Empty_set :=
  Monad.mbind (Monad.msys NSetTid dec_set_tid) (fun _ => rt_main_exit fuel argv).

End Whole.

Lemma ps_get_set : forall s so, ps_so (set_so_ps so s) = so. Proof. reflexivity. Qed.
Lemma ps_set_set : forall s so so', set_so_ps so' (set_so_ps so s) = set_so_ps so' s. Proof. reflexivity. Qed.
Lemma ps_set_get : forall s, set_so_ps (ps_so s) s = s. Proof. intros [m b fa so]. reflexivity. Qed.

(** the image refines the whole program from its initial machine state, at every valid entry and input and fuel *)
Theorem impl_rt_from_main : forall (fuel : nat) (en : ExecEntry) (inp : ProcInput),
  valid_entry (mkImage psegs PC PH) en inp -> valid_input inp ->
  impl psegs (at_node psegs)
    (@rt_whole (ceiling_of_sp (bv_unsigned (en_sp en))) fuel (in_argv inp) (ps_init (reservedZ psegs)))
    (epost (fun (_ : Empty_set * PState) (_ : machine_state) => True))
    (ms0 psegs PC PH en inp).
Proof.
  intros fuel [sp0 brk mbase draw] inp VE VI.
  pose proof (valid_input_launch _ VI) as VLAUNCH.
  rewrite (valid_entry_sv48 _ _ _ (valid_input_va_size _ VI)) in VE.
  destruct VE as (VSP & _ & _ & FITS & LOK). destruct VI as (VARGV & VENVP & _).
  cbn [en_sp en_brk en_draw en_mmap_base] in *.
  set (RN0 := run_rnd_of inp sp0 mbase draw).
  set (CE0 := ceiling_of_sp (bv_unsigned sp0)).
  assert (CEIL : @ceil_ok CE0 sp0).
  { unfold ceil_ok. subst CE0. destruct VSP as (SPL & SPH & SP16). unfold sp_window_lo, sp_window_hi in *.
    rewrite (ceiling_of_sp_eq (bv_unsigned sp0)) by lia. lia. }
  assert (LAOK : @ubsan_halts.P.InitMem.launch_ok (@run_la RN0) sp0 (ed_top (@run_draw RN0)) (in_argv inp) (in_envp inp)
                   (@run_execfn RN0))
    by (exact (run_launch_ok sp0 brk mbase inp draw LOK)).
  unfold ms0. cbn [en_sp en_draw en_mmap_base].
  unfold rt_whole, Monad.mbind at 1.
  set (s0 := ps_init (reservedZ psegs)).
  eapply (impl_ebind _ _ _ _ _
            (fun (p : Z * PState) ms' => @at_main sp0 (in_argv inp) (in_envp inp) (in_uid inp) RN0 ms' /\ snd p = s0)).
  - pose proof (startup_spec sp0 brk mbase inp draw) as SU.
    repeat match type of SU with ?A -> _ => specialize (SU ltac:(assumption)) end.
    exact (impl_msys_of_enode psegs _ _ _ _ _ SU).
  - intros [a s] ms' [AM Hs]. cbn [snd] in Hs. subst s. cbn [fst snd].
    change (implM psegs (@rt_main_exit CE0 fuel (in_argv inp)) s0 (fun _ _ _ => True) ms').
    unfold rt_main_exit. eapply (implM_bind psegs).
    + exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.AsmTopRt14.zlib2_rt_top_14 CE0 RN0
      fuel sp0 (in_argv inp)
               (in_envp inp) (in_uid inp) ms' VSP CEIL VARGV VENVP FITS LAOK AM).
    + intros code s' ms'' AE.
      exact (exit_from_at_exit ps_so set_so_ps (stdio_exit_proof ps_so set_so_ps ps_get_set ps_set_set ps_set_get)
               s' _ code ms'' AE).
Qed.

(** every exit node exits with an allowed status and is not killed (GzHalts.gz_nodes_exits_ok at nsafe_rt) *)
Lemma rt_nodes_exits_ok : forall segs, @exits_ok node (at_node segs) nexit minv nsafe_rt AnyExit.codes.
Proof.
  intros segs n ms mo code mo' _ Hh _ _ Hex.
  destruct n; cbn [nexit] in Hex; try contradiction.
  destruct Hex as [-> ->]. split; [apply any_exit_covers_masked_status| apply m_killed_with_halted].
Qed.

(** the tree's two model facts at the initial model give [must_exit_in_scfg] (GzHalts.must_exit_in_scfg_of_tree_fo at
    nstep_rt / nsafe_rt, alloc_forced_cfg) *)
Theorem must_exit_rt : forall (fuel : nat) (lim : Z) (en : ExecEntry) (inp : ProcInput),
  valid_entry (mkImage psegs PC PH) en inp -> valid_input inp ->
  leaves_unreachable_m nstep_rt
    (@rt_whole (ceiling_of_sp (bv_unsigned (en_sp en))) fuel (in_argv inp) (ps_init (reservedZ psegs)))
    (mo0 psegs lim en inp) ->
  tsafe nstep_rt nsafe_rt
    (@rt_whole (ceiling_of_sp (bv_unsigned (en_sp en))) fuel (in_argv inp) (ps_init (reservedZ psegs)))
    (mo0 psegs lim en inp) ->
  must_exit_in_scfg alloc_forced_cfg AnyExit.codes (mkImage psegs PC PH) lim en inp.
Proof.
  intros fuel lim en inp VE VI Hleaves Hsafe.
  pose proof (impl_rt_from_main fuel en inp VE VI) as Himpl.
  destruct VI as (_ & _ & VIMG & _ & _ & _ & _ & _ & _ & _ & _ & RDR & _).
  destruct en as [sp brk mb rnd].
  (* the run reads the image's list followed by the vDSO pair (TopLevel's transfer) *)
  set (V := vdso_segments (in_kernel inp) sp mb).
  pose proof (impl_lift psegs V _ _ (ms0 psegs PC PH (mkEntry sp brk mb rnd) inp) (vdso_nonexec _ _ _) Himpl)
    as Himpl'.
  rewrite set_rom_ms0 in Himpl'. cbn [en_sp en_brk en_mmap_base en_draw] in Himpl', Hleaves, Hsafe.
  cbn [must_exit_in_scfg]. cbv zeta.
  pose proof (init_config_run_eq psegs PC PH lim (mkEntry sp brk mb rnd) inp) as E.
  cbn [en_sp en_brk en_mmap_base en_draw] in E. rewrite E.
  apply must_exit_in_at_cfg_init_ms.
  change (run_segments psegs inp sp mb) with (psegs ++ V).
  exact (tree_at_must_exit_in_cfg alloc_forced_cfg node (psegs ++ V) (at_node (psegs ++ V)) nstep_rt nexit minv
           nsafe_rt (nodes_sound_fo_rt (psegs ++ V)) AnyExit.codes (rt_nodes_exits_ok (psegs ++ V)) _ _ _ _ _
           (conj Himpl' (conj Hleaves (conj (mo0_not_halted _ _ _ _) (conj (mo0_minv _ _ _ _ RDR VIMG) Hsafe))))).
Qed.

(** THE MACHINE HALF: if at every valid entry and input some fuel makes the whole model's tree forced-only (no
    unreachable leaf, every node safe) from the initial model, the plain image halts (the graded row's core) *)
Theorem rt_halts_core_of_model : forall lim : Z,
  (forall en inp, valid_entry (mkImage psegs PC PH) en inp -> valid_input inp ->
     exists fuel,
       leaves_unreachable_m nstep_rt
         (@rt_whole (ceiling_of_sp (bv_unsigned (en_sp en))) fuel (in_argv inp) (ps_init (reservedZ psegs)))
         (mo0 psegs lim en inp)
       /\ tsafe nstep_rt nsafe_rt
         (@rt_whole (ceiling_of_sp (bv_unsigned (en_sp en))) fuel (in_argv inp) (ps_init (reservedZ psegs)))
         (mo0 psegs lim en inp)) ->
  halts_core forced_only_cfg lim AnyExit.codes (mkImage psegs PC PH).
Proof.
  intros lim H. apply (halts_core_mono forced_only_cfg alloc_forced_cfg); [apply forced_only_cfg_least|].
  intros en inp Hve Hvi. destruct (H en inp Hve Hvi) as (fuel & HL & HS).
  exact (must_exit_rt fuel lim en inp Hve Hvi HL HS).
Qed.
