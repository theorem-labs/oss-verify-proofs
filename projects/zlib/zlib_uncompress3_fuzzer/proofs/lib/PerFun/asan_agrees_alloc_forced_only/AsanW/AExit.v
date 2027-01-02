(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 3 section lemmas;
   aexit_prefix_spec proved by one exact of the ASan top aexit_top of exit's walks (zshared/P5w.v) over this build's
   names; addresses that Symbols.v names written as those names; in aexit_spec, the range side goal of ret_pc_even, with
   no variable and no evar, closed by a boolean computation over its numerals, not by lia. *)
(* Modified by Theorem Labs, 2026-12: 16 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and LibA/StepF.v, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: a qualified name of a module of another merged file starts with that file's name;
   lines that got too long are broken; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AExit.v, SHA-256
   a37f7ec7dc11982ca9fd44030020a2e926dc3f7d16c3fb0e71d199d007d68f39; shadow ranges that the module destructor writes:
   another number of globals; addresses, sizes and names are this target's; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AExit.v, SHA-256
   cbd3edc5d39260328906ced6054537a6848a7cc63a88b402c712e5dd9512878e; with the module paths and addresses of this target.
   *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  Decode
  SysStepAndMonadX.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    SysStepAndMonadX.SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More.
Import Prelim StdioAnd5More.Monad StdioAnd5More.Stdio StdioAnd5More.Driver.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow
  ITreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg
  F_stdio_writeAnd3More Stdio_kitAndRtCells MonadFAndAProto.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  F_stdio_writeAnd3More.F_syscalls F_stdio_writeAnd3More.StdioFiles Stdio_kitAndRtCells.Stdio_kit
  MonadFAndAProto.MonadF.
Import F_stdio_writeAnd3More.AF_atexit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StrwF
  NodesAAndSysStepF.
Import StrwF NodesAAndSysStepF.SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More P5w.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C8_Iface_general2And3More
  SFModel_generalAndF_memset_general.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac zs_idioms ::= SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ITree.Exc.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation mem := (word -> option byte).

Section CANSEC1. Context {rc : runConstT}.
Definition RSTDIN : Z := Symbols.Asan.s___stdin_FILE.
Definition stdin_cells : list cell :=
  [C4 (Z_to_bv 64 9); C4 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 Symbols.Asan.s___stdio_close); C8 z64; C8 z64;
   C8 z64; C8 z64; C8 (Z_to_bv 64 Symbols.Asan.s___stdio_read); C8 z64;
   C8 (Z_to_bv 64 Symbols.Asan.s___stdio_seek); C8 (Z_to_bv 64 0x67c650); C8 (Z_to_bv 64 1024); C8 z64; C8 z64;
   C4 z64; C4 z64; C8 z64; C4 z64; C4 (Z_to_bv 64 0xffffffff)].

Section StdioExitStatement2.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Definition stdio_exit_spec_stmt2 : Prop :=
    forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (s : St) (guard : word)
           (cdt thr sec : byte) (tm1 : word),
      stk asegs m lo (bv_unsigned sp) ->
      rw_cells asegs m Symbols.Asan.s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
      rw_cells asegs m Symbols.Asan.s_ofl_head [C8 z64] ->
      rw_cells asegs m Symbols.Asan.s___stdin_used [C8 (Z_to_bv 64 RSTDIN)] ->
      rw_cells asegs m RSTDIN stdin_cells ->
      rw_cells asegs m Symbols.Asan.s___stdout_used [C8 (Z_to_bv 64 RSTDOUT)] ->
      rw_cells asegs m Symbols.Asan.s___stderr_used [C8 (Z_to_bv 64 RSTDERR)] ->
      stdout_file m (get_so s) -> stderr_file m ->
      rw_cells asegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] -> rw_cells asegs m ssp_guard [C8 guard] ->
      mem_inv asegs m ->
      tp = Z_to_bv 64 RTP ->
      (lo <= bv_unsigned sp - 160)%Z -> (GLOBALS_TOP <= lo)%Z ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng0 RNG ->
      (bv_unsigned sp < 2^47)%Z ->
      implAM RNG (stdout_exit_flush get_so set_so) s
            (stdio_exit_post set_so ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo guard m s)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 Symbols.Asan.s___stdio_exit) fc None m (seg_rom asegs)).
End StdioExitStatement2.

End CANSEC1.
Import C8_Iface_general2And3More.AExit_general.AExit.

Section CANSEC2. Context {rc : runConstT}.
Lemma a_Exit_specM : forall {St : Type} RNG (s : St) (code : Z) (Q : Empty_set -> St -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem),
  mem_inv asegs m ->
  a0 = Z_to_bv 64 code ->
  implAM RNG (msys (NExit code) dec_exit) s Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 Symbols.Asan.s__Exit) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros until m. intros MI ->.
  apply implAM_sys; [exact I|]. do 2 zstep. step_ecall.
  split; [ at_nodeA_solve | intros rsp a H; cbn in H; discriminate H ].
Qed.

Definition MDTOR_W : list (Z * Z) :=
  [(Symbols.Asan.s____asan_globals_registered, 0xd52c8); (Symbols.Asan.Sec.s_bss_pf70, 0xd6238);
   (0x7fffc4ec, 0x7fffca80); (0x80012956, 0x80012a56); (0x800b9600, 0x800c3600)]%Z.

Definition module_dtor_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 1024, bv_unsigned sp); (Symbols.Asan.s____asan_globals_registered, 0xd52c8);
              (Symbols.Asan.Sec.s_bss_pf70, 0xd6238); (0x7fffc4ec, 0x7fffca80); (0x80012956, 0x80012a56); (0x800b9600,
                0x800c3600)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Definition module_dtor_stmt (PRE : mem -> Prop) : Prop :=
  forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    PRE m ->
    stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - MDTOR_DEPTH) -> (KHIGH <= lo) ->
    mem_inv asegs m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> Forall (fun iv => rng RNG (fst iv) (snd iv - fst iv)) MDTOR_W ->
    evtF asegs RNG (module_dtor_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 Symbols.Asan.s_asan_module_dtor) fc None m (seg_rom asegs)).

Definition AEXIT_W1 (sp : Z) : list (Z * Z) :=
  [(sp - 48 - MDTOR_DEPTH, sp); (Symbols.Asan.s_exit_exit_lock, 0x67bdac); (Symbols.Asan.s_finished_atexit, 0x67bba0);
   (Symbols.Asan.s___do_fini___finalized, 0xd5311)]%Z.

Definition aexit_prefix_post (sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo code t : Z) (ra : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (Z_to_bv 64 0xbcafc) (Z_to_bv 64 (bv_unsigned sp + -16)) gp (Z_to_bv 64 RTP) t0 t1 t2 (Z_to_bv 64 code) s1
                 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 Symbols.Asan.s___stdio_exit) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 48 - 1024, bv_unsigned sp); (Symbols.Asan.s_exit_exit_lock, 0x67bdac);
              (Symbols.Asan.s_finished_atexit, 0x67bba0); (Symbols.Asan.s___do_fini___finalized, 0xd5311);
              (Symbols.Asan.s____asan_globals_registered, 0xd52c8); (Symbols.Asan.Sec.s_bss_pf70, 0xd6238);
              (0x7fffc4ec, 0x7fffca80); (0x80012956, 0x80012a56); (0x800b9600, 0x800c3600)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp + -16)
    /\ rw_cells asegs m' (bv_unsigned sp + -16) [C8 s0; C8 ra]
    /\ rw_cells asegs m' 0x65ba90 [C4 (Z_to_bv 64 t)]
    /\ rw_cells asegs m' Symbols.Asan.s_exit_exit_lock [C4 (Z_to_bv 64 t)]
    /\ rw_cells asegs m' Symbols.Asan.s___do_fini___finalized [C1 (Z_to_bv 8 1)].

Section Prefix.
  Variable PRE : mem -> Prop.
  Hypothesis MDTOR : module_dtor_stmt PRE.
  Hypothesis PRE_frame : forall sp m m', PRE m -> (KHIGH <= sp - 48 - MDTOR_DEPTH)%Z -> munch (AEXIT_W1 sp) m m' -> wmono asegs m m' -> PRE m'.
  Hypothesis FOE : funcs_on_exit_specA_stmt.

  Lemma aexit_prefix_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : mem) (lo : Z) (code t : Z) (cdt thr sec : byte) (tm1 dso : word),
    PRE m ->
    stk asegs m lo (bv_unsigned sp) ->
    rw_cells asegs m 0x65ba90 [C4 (Z_to_bv 64 t)] ->
    rw_cells asegs m Symbols.Asan.s_exit_exit_lock [C4 z64] ->
    rw_cells asegs m Symbols.Asan.s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    atx_exit m ->
    rw_cells asegs m Symbols.Asan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE [C1 (Z_to_bv 8 0)] ->
    rw_cells asegs m 0xd0e90 [C8 (Z_to_bv 64 0xccd60); C8 (Z_to_bv 64 Symbols.Asan.Sec.s_fini_array)] ->
    rw_cells asegs m Symbols.Asan.Sec.s_fini_array
      [C8 (Z_to_bv 64 Symbols.Asan.s_asan_module_dtor); C8 (Z_to_bv 64 Symbols.Asan.s___do_fini)] ->
    rw_cells asegs m Symbols.Asan.s___do_fini___finalized [C1 (Z_to_bv 8 0)] ->
    rw_cells asegs m 0xd0160 [C8 (Z_to_bv 64 Symbols.Asan.s___cxa_finalize); C8 z64] ->
    rw_cells asegs m Symbols.Asan.s___dso_handle [C8 dso] ->
    mem_inv asegs m ->
    tp = Z_to_bv 64 RTP -> a0 = Z_to_bv 64 code ->
    (0 < t < 4194304)%Z -> (lo <= bv_unsigned sp - 48 - MDTOR_DEPTH)%Z -> (KHIGH <= lo)%Z ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> Forall (fun iv => rng RNG (fst iv) (snd iv - fst iv)) MDTOR_W ->
    evtF asegs RNG (aexit_prefix_post sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo code t ra m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 Symbols.Asan.s_exit) fc None m (seg_rom asegs)).
  Proof using PRE MDTOR PRE_frame FOE.
    (* k1 to k6: the bounds of MDTOR_W's last three windows. *)
    exact (P5w.aexit_top asegs Symbols.Asan.s_exit Symbols.Asan.s____environ Symbols.Asan.s_exit_exit_lock
      Symbols.Asan.s___funcs_on_exit Symbols.Asan.s___libc_exit_fini Symbols.Asan.s___stdio_exit Symbols.Asan.s__Exit
      Symbols.Asan.s___libc Symbols.Asan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE
      Symbols.Asan.s_finished_atexit Symbols.Asan.s_oft_in_callback (Symbols.Asan.Sec.s_got + 0xd60)
      Symbols.Asan.s__ZL7preinit Symbols.Asan.Sec.s_fini_array Symbols.Asan.s_asan_module_dtor Symbols.Asan.s___do_fini
      Symbols.Asan.s___do_fini___finalized (Symbols.Asan.Sec.s_got + 0x30) Symbols.Asan.s___cxa_finalize
      Symbols.Asan.s___dso_handle Symbols.Asan.s____asan_globals_registered Symbols.Asan.s___do_init___initialized
      Symbols.Asan.s_allow_after_dynamic_init (fst (nth 2 MDTOR_W (0, 0))) (snd (nth 2 MDTOR_W (0, 0)))
      (fst (nth 3 MDTOR_W (0, 0))) (snd (nth 3 MDTOR_W (0, 0))) (fst (nth 4 MDTOR_W (0, 0)))
      (snd (nth 4 MDTOR_W (0, 0))) (Symbols.Asan.Sec.s_got + 0xd68) (Symbols.Asan.s_call + 4)
      (Symbols.Asan.Sec.s_got + 0x38) (Symbols.Asan.Sec.s_rodata + 0x1bca0) AATX_N atx_addr atx_exit funcs_on_exitA_post
      funcs_on_exit_specA_stmt eq_refl atx_exit_munch eq_refl eq_refl
      ltac:(apply OffsetPairAnd3More.CodeAt.code_okb_sound; vm_compute; reflexivity)
      ltac:(apply OffsetPairAnd3More.CodeAt.code_okb_sound; vm_compute; reflexivity)
      ltac:(apply OffsetPairAnd3More.CodeAt.code_okb_sound; vm_compute; reflexivity)
      ltac:(apply OffsetPairAnd3More.CodeAt.code_okb_sound; vm_compute; reflexivity)
      ltac:(apply OffsetPairAnd3More.CodeAt.code_okb_sound; vm_compute; reflexivity) ltac:(vm_compute; reflexivity) PRE
        MDTOR PRE_frame
      FOE).
  Qed.
End Prefix.

Section ExitProof.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Variable PRE : mem -> Prop.
  Hypothesis MDTOR : module_dtor_stmt PRE.
  Hypothesis PRE_frame : forall sp m m', PRE m -> (KHIGH <= sp - 48 - MDTOR_DEPTH)%Z -> munch (AEXIT_W1 sp) m m' -> wmono asegs m m' -> PRE m'.
  Hypothesis FOE : funcs_on_exit_specA_stmt.
  Hypothesis stdio_exit_spec : stdio_exit_spec_stmt2 get_so set_so.

  Lemma aexit_spec : forall RNG (s : St) (Q : Empty_set -> St -> machine_state -> Prop)
      ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : mem) (lo : Z) (code t : Z) (cdt thr sec : byte) (tm1 dso guard : word),
    PRE m ->
    stk asegs m lo (bv_unsigned sp) ->
    rw_cells asegs m 0x65ba90 [C4 (Z_to_bv 64 t)] ->
    rw_cells asegs m Symbols.Asan.s_exit_exit_lock [C4 z64] ->
    rw_cells asegs m Symbols.Asan.s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    atx_exit m ->
    rw_cells asegs m Symbols.Asan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE [C1 (Z_to_bv 8 0)] ->
    rw_cells asegs m 0xd0e90 [C8 (Z_to_bv 64 0xccd60); C8 (Z_to_bv 64 Symbols.Asan.Sec.s_fini_array)] ->
    rw_cells asegs m Symbols.Asan.Sec.s_fini_array
      [C8 (Z_to_bv 64 Symbols.Asan.s_asan_module_dtor); C8 (Z_to_bv 64 Symbols.Asan.s___do_fini)] ->
    rw_cells asegs m Symbols.Asan.s___do_fini___finalized [C1 (Z_to_bv 8 0)] ->
    rw_cells asegs m 0xd0160 [C8 (Z_to_bv 64 Symbols.Asan.s___cxa_finalize); C8 z64] ->
    rw_cells asegs m Symbols.Asan.s___dso_handle [C8 dso] ->
    rw_cells asegs m Symbols.Asan.s_ofl_head [C8 z64] ->
    rw_cells asegs m Symbols.Asan.s___stdin_used [C8 (Z_to_bv 64 RSTDIN)] ->
    rw_cells asegs m RSTDIN stdin_cells ->
    rw_cells asegs m Symbols.Asan.s___stdout_used [C8 (Z_to_bv 64 RSTDOUT)] ->
    rw_cells asegs m Symbols.Asan.s___stderr_used [C8 (Z_to_bv 64 RSTDERR)] ->
    stdout_file m (get_so s) -> stderr_file m ->
    rw_cells asegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] -> rw_cells asegs m ssp_guard [C8 guard] ->
    mem_inv asegs m ->
    tp = Z_to_bv 64 RTP -> a0 = Z_to_bv 64 code ->
    (0 < t < 4194304)%Z -> (lo <= bv_unsigned sp - 48 - MDTOR_DEPTH)%Z -> (KHIGH <= lo)%Z ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> Forall (fun iv => rng RNG (fst iv) (snd iv - fst iv)) MDTOR_W -> rng0 RNG ->
    (bv_unsigned sp < 2^47)%Z ->
    implAM RNG (StdioAnd5More.Driver.exit_model (io_S get_so set_so) code) s Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 Symbols.Asan.s_exit) fc None m (seg_rom asegs)).
  Proof using St get_so set_so PRE MDTOR PRE_frame FOE stdio_exit_spec. ltac2:(PinC.pin_clear [@St; @get_so; @set_so;
    @PRE; @MDTOR; @PRE_frame; @FOE; @stdio_exit_spec]).
    intros until guard. intros HPRE ST TID EXL LIBC ATX COV GF FA FINZ GCX DSO OFL SIN SINF SOU SEU SOF SEF GG GU MI -> -> Ht LO KH RSTK RIMG RW RG0 SP47.
    pose proof KH as KH'. unfold KHIGH in KH'. unfold MDTOR_DEPTH in LO.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    destruct SOF as (flg & mode & tail & bufb & SOF1 & SOF2 & SOF3 & SOF4 & SOF5 & SOF6).
    destruct SEF as (flg' & mode' & ee & wend' & tail' & SEF1).
    unfold file_cells in SOF1, SEF1. unfold got_ssp, ssp_guard in GG, GU. unfold RSTDIN, stdin_cells in SIN, SINF.
    unfold StdioAnd5More.Driver.exit_model.
    eapply (implAM_bind RNG _ _ s
              (fun _ _ ms' => exists sp' gp' tp' x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m',
                 ms' = MS (mkR (Z_to_bv 64 0xbcafc) sp' gp' tp' x5 x6 x7 (Z_to_bv 64 code) x9 x10 x11 x12 x13 x14 x15 x16 x17
                               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                          F (Z_to_bv 64 0xbcafc) fc None m' (seg_rom asegs) /\ mem_inv asegs m')).
    -
      change (io_exit (io_S get_so set_so)) with (stdout_exit_flush get_so set_so).
      apply implAM_from_evt.
      call (aexit_prefix_spec PRE MDTOR PRE_frame FOE RNG);
        try first [ exact HPRE | eassumption | reflexivity | unfold MDTOR_DEPTH; lia | exact KH | exact RW ].
      all: try (lazymatch goal with |- rng _ _ _ => first [exact RSTK | exact RIMG] end).
      name_sp sp (-16)%Z.
      pose proof stdio_exit_spec as SE. unfold stdio_exit_spec_stmt2, got_ssp, ssp_guard, GLOBALS_TOP, RSTDIN, stdin_cells in SE.
      apply evtF_done. eapply implAM_mono; [eapply (SE RNG)|].
      all: lazymatch goal with
           | |- forall _, _ =>
               intros [] s' ms' PO; cbn [fst snd] in PO; unfold stdio_exit_post in PO;
               destruct_exs PO; destruct PO as (E & PO); subst ms'; cbn [fst snd];
               replace (ret_pc (Z_to_bv 64 0xbcafc)) with (Z_to_bv 64 0xbcafc) by (symmetry; apply ret_pc_even;
                 [split; [apply (proj1 (Z.leb_le _ _)) | apply (proj1 (Z.ltb_lt _ _))]; reflexivity | reflexivity]);
               do 30 eexists; split; [cbv delta [mkR]; reflexivity | destruct PO as (_ & _ & MIq & _); exact MIq]
           | |- stdout_file _ _ => exists flg, mode, tail, bufb; exact (conj SOF1 (conj SOF2 (conj SOF3 (conj SOF4 (conj SOF5 SOF6)))))
           | |- stderr_file _ => exists flg', mode', ee, wend', tail'; exact SEF1
           | |- rng _ _ _ => unname_sp; first [ eapply rng_sub'; [exact RSTK | lia] | exact RIMG ]
           | |- rng0 _ => exact RG0
           | |- _ => unname_sp; first [ hyp_by_addr | reflexivity | lia | assumption ]
           end.
    -
      clear SOF1 SOF2 SOF3 SOF4 SOF5 SOF6 SEF1.
      intros [] s' ms' PO. destruct_exs PO. destruct PO as [-> MI']. 
      apply implAM_from_evt. zstep. zstep. apply evtF_done.
      apply a_Exit_specM; [exact MI' | reflexivity].
  Qed.
End ExitProof.
End CANSEC2.
