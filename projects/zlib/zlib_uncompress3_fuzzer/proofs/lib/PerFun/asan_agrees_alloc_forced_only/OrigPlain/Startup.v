(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 1 section lemma;
   pexit_prefix_spec proved by zshared/P5w.v's pexit_top (exit's code read by code_okb checks) in place of its own walk;
   address numerals written as their Symbols.v names (parse-only abbreviations, so each term is today's).
   *)
(* Modified by Theorem Labs, 2026-12: 16 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 6 section lemmas;
   pimg_chunk and pimg_chunk' compute the chunk's length once (eval vm_compute, then change) in place of cbn [length],
   and close one goal of rw_cells_recast by reflexivity in place of vm_compute; reflexivity; address numerals written as
   their Symbols.v names (parse-only abbreviations, so each term is today's). *)
(* Modified by Theorem Labs, 2026-12: 12 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); its Require lines now load Link/W_Plain_P11b.v (module W_Plain_P11b.F_memchr) in the place of
   the file that held that text before; addresses written as names of Symbols.Plain. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: a qualified name of a module of another merged file starts with that file's name;
   lines that got too long are broken; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Exit.v, SHA-256
   a855c4b7d1d9efc23e6634a8b09c9382e954cd0d58f45ba28db64475af9b2297 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Startup.v, SHA-256
   02752392c45ee2cd6e482f50be2785caa83da60f904a9c8e3dc756a91150fdca and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_strnlen.v, SHA-256
   1740997406ea94fc463a3bfc9f7aa31c40f8787465bf64333189afe867c695db; 3 files joined in one, each a module with its old
   name; asan_agrees_alloc_forced_only/Plain/Exit.v for the plain program without the zlib patch: its image, the names
   and addresses of its functions and data; asan_agrees_alloc_forced_only/Plain/Startup.v for the plain program without
   the zlib patch: its image, the names and addresses of its functions and data;
   asan_agrees_alloc_forced_only/Plain/F_strnlen.v for the plain program without the zlib patch: its image, the names
   and addresses of its functions and data; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/OrigPlain/StartupAnd2More.v, SHA-256
   f2af8e2607ed2bc0b76b3be9d9cf0523808d7c58805d1113334db05b52898e9b; one module of it, as a file of its own; one lemma
   that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/OrigPlain/Startup.v, SHA-256
   1a8753fb1163ef2cff1a5be2a1897cbd53aaa085354572f8b7afccceecab8782; with the module paths and addresses of this target.
   *)
(* The text of asan_agrees_alloc_forced_only/Plain/Startup.v
   for the plain program without the zlib patch: that program's image, names and addresses. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs
  Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac Arr
  MemAnd3More
  ITree Nodes Decode SysStepAndMonadX RegsEquivAnd2More InitMem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac Arr
  MemAnd3More.Bytes
  ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    SysStepAndMonadX.SysStep
  RegsEquivAnd2More.RegsEquiv InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import StoreFast
  RunConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun
  SharedWalkLemmas Startup_kit.
Import StrFun SharedWalkLemmas.STRW_tac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.Startup_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More.
Import Prelim StdioAnd5More.Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require Startup_B_general.
Import Startup_B_general.Startup_B_2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigPlain Require PImg
  F_memset
  F_memcpy ExitAnd2More Startup_B F_syscallsAndStdioFiles.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigPlain.PImg
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigPlain.F_memset
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigPlain.F_memcpy
  ExitAnd2More.Startup_A
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigPlain.Startup_B
  F_syscallsAndStdioFiles.StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Import ITree.Exc.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation rsegs := PImg.psegs.


Notation pentry := (Z_to_bv 64 (Z.of_N p_init_pc)).

Section AtMain.
  Context {rl : runLaunchT}.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (c : word).
  Notation usp0 := (bv_unsigned sp0).

  Definition pcrt_written : list (Z * Z) :=
    [(Symbols.OrigPlain.s___do_init___initialized, 0x22ee1); (Symbols.OrigPlain.s____environ, 0x72f68);
      (Symbols.OrigPlain.s_builtin_tls, Symbols.OrigPlain.s___thread_list_lock); (Symbols.OrigPlain.s_main_tls,
        0x93070);
      (Symbols.OrigPlain.s___stack_chk_guard, 0x932a0); (Symbols.OrigPlain.s___progname,
        Symbols.OrigPlain.s___malloc_lock)]%Z.

  (* The entry block the launch laid at [sp0]: [Run.entry_stack_image] of the
     run ([rl] is [run_launch_of inp mbase draw], the rest the input's). *)
  Definition pimg : list byte :=
    build_stack_bytes RL_la p_phdrs pentry sp0 RL_top argv envp RL_execfn uid RL_gid hw draw.

  Definition pat_main : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
                      (t P0 : Z) (pg : word) (m' : word -> option byte),
    ms' = MS
      (mkR (Z_to_bv 64 Symbols.OrigPlain.s_libc_start_main_stage2_p44) (Z_to_bv 64 (usp0 + -48))
      (Z_to_bv 64 Symbols.OrigPlain.s_gp) (Z_to_bv 64 Symbols.OrigPlain.s_builtin_tls_pc8)
                 t0 t1 t2 (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (argc argv))
                 (Z_to_bv 64 (argc argv)) (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (envp_addr sp0 argv)) a3 a4 a5 a6 a7
                 (Z_to_bv 64 Symbols.OrigPlain.s_main) (Z_to_bv 64 (envp_addr sp0 argv)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                   t5
                   t6)
             bvmap_empty (Z_to_bv 64 Symbols.OrigPlain.s_main) (Z_to_bv 32 0) None m' (seg_rom rsegs)
    /\ mem_inv rsegs m'
    /\ stk rsegs m' (usp0 - 6144513) (usp0 + -48)
    /\ rw_cells rsegs m' Symbols.OrigPlain.s_builtin_tls
      [C8 (Z_to_bv 64 Symbols.OrigPlain.s_builtin_tls); C8 (Z_to_bv 64 Symbols.OrigPlain.s_builtin_tls);
      C8 (Z_to_bv 64 Symbols.OrigPlain.s_builtin_tls); C8 z64; C4 (Z_to_bv 64 t)]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s_builtin_tls_p24 [C4 z64]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s_builtin_tls_p28
      [C4 (Z_to_bv 64 2); CB 76 (repeat (Z_to_bv 8 0) 76); C8 (Z_to_bv 64 Symbols.OrigPlain.s_builtin_tls_p78);
                                 CB 24 (repeat (Z_to_bv 8 0) 24); C8 (Z_to_bv 64 0x932f0); CB 24 (repeat (Z_to_bv 8 0)
                                   24); C8 c;
                                 C8 (Z_to_bv 64 Symbols.OrigPlain.s_builtin_tls_pd8); CB 16 (repeat (Z_to_bv 8 0) 16);
                                   C8 z64; CB 112 (repeat (Z_to_bv 8 0) 112)]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s___libc
      [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 z64]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s___libc_p8
      [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp)); C8 z64; C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 z64;
                                 C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s___thread_list_lock
      [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 8); C8 z64]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s___sysinfo [C8 z64]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s___progname [C8 pg; C8 (Z_to_bv 64 P0)]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s___hwcap [C8 hw]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s____environ [C8 (Z_to_bv 64 (envp_addr sp0 argv))]
    /\ rw_cells rsegs m' 0x22ed0 [C4 (Z_to_bv 64 0x20000)]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s___stack_chk_guard [C8 c]
    /\ rw_cells rsegs m' 0x21c38 [C8 z64]
    /\ rw_cells rsegs m' 0x21c40
      [C8 (Z_to_bv 64 Symbols.OrigPlain.s_main); C8 (Z_to_bv 64 Symbols.OrigPlain.s__init);
      C8 (Z_to_bv 64 Symbols.OrigPlain.s__fini); C8 z64]
    /\ rw_cells rsegs m' 0x21c60 [C8 (Z_to_bv 64 Symbols.OrigPlain.s___cxa_finalize); C8 z64]
    /\ rw_cells rsegs m' 0x21c70 [C8 (Z_to_bv 64 Symbols.OrigPlain.s_stderr)]
    /\ rw_cells rsegs m' 0x21c88
      [C8 (Z_to_bv 64 Symbols.OrigPlain.s____environ); C8 (Z_to_bv 64 Symbols.OrigPlain.s___progname_full);
      C8 (Z_to_bv 64 Symbols.OrigPlain.s___progname)]
    /\ rw_cells rsegs m' 0x21ca0 [C8 (Z_to_bv 64 Symbols.OrigPlain.s___fini); C8 (Z_to_bv 64
      Symbols.OrigPlain.s___init)]
    /\ rw_cells rsegs m' 0x21cb0 [C8 (Z_to_bv 64 Symbols.OrigPlain.s___stack_chk_guard)]
    /\ rw_cells rsegs m' 0x21cb8 [C8 (Z_to_bv 64 Symbols.OrigPlain.s_stderr); C8 (Z_to_bv 64
      Symbols.OrigPlain.s___fini)]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s___init [C8 (Z_to_bv 64 Symbols.OrigPlain.s___do_init)]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s___fini [C8 (Z_to_bv 64 Symbols.OrigPlain.s___do_fini)]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s_stderr [C8 (Z_to_bv 64 0x22cf0)]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s___do_init___initialized [C1 (Z_to_bv 8 1)]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s___do_fini___finalized [C1 (Z_to_bv 8 0)]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s_exit_exit_lock [C4 z64]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s___stdout_used [C8 (Z_to_bv 64 Symbols.OrigPlain.s___stdout_FILE)]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s___stderr_used [C8 (Z_to_bv 64 0x22cf0)]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s___stdin_used [C8 z64]
    /\ rw_cells rsegs m' Symbols.OrigPlain.s_ofl_head [C8 z64]
    /\ stdout_file m' stdout_init
    /\ stderr_file m'
    /\ bytes_at rsegs m' usp0 pimg
    /\ wr_at rsegs m' usp0 (Z.of_nat (length pimg))
    /\ nth_error (argv_ptrs RL_top argv envp RL_execfn) 0 = Some (Z_to_bv 64 P0)
    /\
      (forall a : word, (0x21000 <= bv_unsigned a < 0x94000)%Z -> outside pcrt_written (bv_unsigned a)
      -> m' a = None)
    /\ (0 < t < 4194304)%Z.
End AtMain.


Ltac pimg_chunk NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  let n := eval vm_compute in (Z.of_nat (length bs)) in
  assert (H : rw_cells rsegs m A cs);
  [ apply (rw_cells_recast rsegs m A [CB (length bs) bs] cs);
    [ apply (rw_cells_image0 rsegs m A bs);
      [ intros a Ha; change (Z.of_nat (length bs)) with n in Ha; apply NONE; lia | vm_compute; reflexivity | lia
      | change (Z.of_nat (length bs)) with n; lia ]
    | cbn; repeat split; exact I | reflexivity | reflexivity ]
  | ].

Ltac pimg_chunk' NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  let n := eval vm_compute in (Z.of_nat (length bs)) in
  assert (H : rw_cells rsegs m A cs);
  [ apply (rw_cells_recast rsegs m A [CB (length bs) bs] cs);
    [ apply (rw_cells_image0 rsegs m A bs);
      [ intros a Ha; change (Z.of_nat (length bs)) with n in Ha; apply NONE; cbn [outside] in Ha |- *; lia
      | vm_compute; reflexivity | lia | change (Z.of_nat (length bs)) with n; lia ]
    | cbn; repeat split; exact I | reflexivity | reflexivity ]
  | ].

Section Proof.
  Variables (sp0 brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Notation argv := (in_argv inp).
  Notation envp := (in_envp inp).
  Notation execfn := (in_execfn inp).
  Notation uid := (in_uid inp).
  Notation gid := (in_gid inp).
  Notation hw := (in_hwcap inp).
  Notation la := (launch_auxv inp sp0 mbase).
  Hypothesis VSP : valid_sp sp0.
  Hypothesis VARGV : valid_argv argv.
  Hypothesis VENVP : valid_envp envp.
  Hypothesis VLAUNCH : valid_launch inp.
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp0 brk0 mbase draw) inp.
  Notation ph := p_phdrs.
  Notation usp0 := (bv_unsigned sp0).
  Notation rlr := (run_launch_of inp sp0 mbase draw).
  Notation img := (@pimg rlr sp0 argv envp uid hw draw).

  Lemma run_geom : geom_ok (la_rseq la) sp0 (ed_top draw) argv envp execfn.
  Proof using sp0 brk0 mbase inp draw LOK. ltac2:(PinC.pin_clear [@sp0; @brk0; @mbase; @inp; @draw; @LOK]). exact
    (geom_of_launch Sv48 inp sp0 brk0 mbase draw LOK). Qed.

  Lemma img_len : Z.of_nat (length img) = (bv_unsigned (ed_top draw) - usp0)%Z.
  Proof using sp0 brk0 mbase inp draw LOK. ltac2:(PinC.pin_clear [@sp0; @brk0; @mbase; @inp; @draw; @LOK; @argv; @envp;
    @uid; @hw]). exact (img_length la ph pentry sp0 (ed_top draw) argv envp execfn uid gid hw draw run_geom). Qed.

  Lemma psp_facts : (stack_max_size <= usp0)%Z /\ (usp0 + Z.of_nat (length img) <= 2^64)%Z /\
                    (usp0 mod 16 = 0)%Z /\ (0x7fff80000000 <= usp0 <= 0x800000000000)%Z.
  Proof using sp0 brk0 mbase inp draw VSP LOK. ltac2:(PinC.pin_clear [@sp0; @brk0; @mbase; @inp; @draw; @VSP; @LOK]).
    pose proof img_len as IL. pose proof (top_of_launch inp sp0 brk0 mbase draw LOK) as TW.
    destruct VSP as (L & H & M). unfold sp_window_lo, sp_window_hi, stack_max_size in *. lia.
  Qed.

  Lemma wlo_facts : (usp0 - stack_max_size <= stack_window_lo (in_kernel inp) mbase draw
                     <= usp0 + 2244095 - stack_max_size)%Z.
  Proof using sp0 brk0 mbase inp draw VLAUNCH LOK. ltac2:(PinC.pin_clear [@sp0; @brk0; @mbase; @inp; @draw; @VLAUNCH;
    @LOK]).
    split; [exact (stack_window_lo_ge_sp inp sp0 brk0 mbase draw LOK)|].
    exact (stack_window_lo_valid inp sp0 brk0 mbase draw VLAUNCH LOK).
  Qed.

  Definition pcanary : word := canary_of (Z_to_bv 64 (draw_canary draw)).

  Theorem pstartup_spec :
    impl rsegs (at_node rsegs) (enode NSetTid dec_set_tid)
         (epost (fun _ => @pat_main rlr sp0 argv envp uid hw draw pcanary))
         (init_ms rsegs p_init_pc p_phdrs sp0 mbase draw inp).
  Proof using sp0 brk0 mbase inp draw VSP VARGV VLAUNCH LOK. ltac2:(PinC.pin_clear [@sp0; @brk0; @mbase; @inp; @draw;
    @VSP; @VARGV; @VLAUNCH; @LOK; @argv; @envp; @uid; @hw]).
    destruct psp_facts as (SPLO & IMGHI & SP16 & SPW). destruct wlo_facts as (WLO1 & WLO2).
    pose proof img_len as IL. pose proof (top_of_launch inp sp0 brk0 mbase draw LOK) as TW.
    pose proof run_geom as GEO.
    unfold init_ms, mkR_init.
    set (m := wrap_mem inp mbase ph pentry sp0 draw).
    change (Z.of_N p_init_pc) with Symbols.OrigPlain.Sec.s_text%Z.
    unfold stack_max_size in *.
    assert (NONE : forall a : word, (bv_unsigned a < 0x94000)%Z -> m a = None).
    { intros a Ha. apply init_none; lia. }
    pose proof (init_stk rsegs inp mbase ph pentry sp0 draw (usp0 - 6144513) ltac:(lia) ltac:(lia)) as ST. fold m in ST.
    pose proof (init_mem_inv' rsegs inp mbase ph pentry sp0 draw Symbols.OrigPlain.Seg.top ltac:(lia) ltac:(lia)
                  ltac:(change (segs_top rsegs) with Symbols.OrigPlain.Seg.top%Z; lia)) as MI.
    fold m in MI.
    pose proof (init_stack_bytes rsegs inp mbase ph pentry sp0 draw
                  ltac:(change (length (entry_stack_image inp mbase ph pentry sp0 draw)) with (length img); lia)) as
                    IMG.
    fold m in IMG. change (entry_stack_image inp mbase ph pentry sp0 draw) with img in IMG.
    pose proof (init_stack_wr rsegs inp mbase ph pentry sp0 draw
                  ltac:(change (length (entry_stack_image inp mbase ph pentry sp0 draw)) with (length img); lia)) as WR.
    fold m in WR. change (entry_stack_image inp mbase ph pentry sp0 draw) with img in WR.
    destruct (img_pieces rsegs la ph pentry sp0 (ed_top draw) argv envp execfn uid gid hw draw m IMG GEO)
      as (ARGC & ARGV & ENV & AUXW & RNDB & _ & _ & _).
    rewrite (pauxv_auxv_words la pentry sp0 (ed_top draw) argv envp execfn uid gid hw) in ENV. clear AUXW.
    (* the store transport proves ENV disjoint from the start-up's stores only
       on the unfolded address *)
    unfold envp_addr in ENV.
    destruct VARGV as (VA1 & VA2 & VA3 & VA4 & VA5).
    assert (Harg0 : exists arg0, nth_error argv 0 = Some arg0).
    { destruct (in_argv inp) as [|a ?] eqn:EA0; [try rewrite EA0 in VA1; cbn in VA1; lia | exists a; reflexivity]. }
    destruct Harg0 as [arg0 Harg0].
    destruct (img_argv_string rsegs la ph pentry sp0 (ed_top draw) argv envp execfn uid gid hw draw m IMG GEO 0 arg0
      Harg0)
      as (P0 & HP0 & P0LO & P0HI & STR).
    pose proof (proj1 (Forall_forall _ _) VA4 arg0 (nth_error_In _ _ Harg0)) as NONUL0. cbn beta in NONUL0.
    assert (NONUL : Forall (fun b : byte => bv_unsigned b <> 0%Z) arg0).
    { apply Forall_forall. intros b Hb E0. apply NONUL0. replace (Z_to_bv 8 0) with b; [exact Hb|]. apply bv_eq. rewrite
      E0. reflexivity. }
    pose proof (envp_ptrs_nz (la_rseq la) sp0 (ed_top draw) argv envp execfn GEO) as EPS.
    assert (RND : bytes_at rsegs m (rnd_addr (la_rseq la) sp0 argv envp) (le8 (Z_to_bv 64 (draw_canary draw)))).
    { change (at_random_bytes (ed_random draw)) with (rnd_bytes draw) in RNDB.
      rewrite rnd_bytes_split in RNDB. apply bytes_at_app in RNDB. exact (proj1 RNDB). }
    pose proof (head_len_ge (la_rseq la) argv envp) as HLG.
    pose proof (str_base_ge _ _ _ _ _ _ GEO) as SBG.
    assert (ASZ : (160 <= auxv_size (la_rseq la))%nat) by (unfold auxv_size, auxv_count; destruct (la_rseq la); lia).
    assert (RLO : (usp0 <= rnd_addr (la_rseq la) sp0 argv envp)%Z).
    { unfold rnd_addr, argc, envc in *. lia. }
    pimg_chunk NONE m Symbols.OrigPlain.s___progname%Z [C8 z64; C8 z64] G2.
    pimg_chunk NONE m Symbols.OrigPlain.s___hwcap%Z [C8 z64] HW.
    pimg_chunk NONE m Symbols.OrigPlain.s____environ%Z [C8 z64] ENVC.
    pimg_chunk NONE m Symbols.OrigPlain.s___sysinfo%Z [C8 z64] SI.
    pimg_chunk NONE m Symbols.OrigPlain.s___libc%Z (libc_cells (Z_to_bv 8 0) z64 z64 z64 z64) LC.
    pimg_chunk NONE m Symbols.OrigPlain.s_builtin_tls%Z (td_cells z64 z64 z64 z64 z64 z64 z64 z64 z64 z64 z64) TDC.
    pimg_chunk NONE m Symbols.OrigPlain.s___thread_list_lock%Z [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64]
      MT.
    pimg_chunk NONE m 0x22ed0%Z [C4 (Z_to_bv 64 0x20000)] DS.
    pimg_chunk NONE m Symbols.OrigPlain.s___stack_chk_guard%Z [CB 8 (repeat (Z_to_bv 8 0) 8)] GU.
    pimg_chunk NONE m 0x21c88%Z
      [C8 (Z_to_bv 64 Symbols.OrigPlain.s____environ); C8 (Z_to_bv 64 Symbols.OrigPlain.s___progname_full);
      C8 (Z_to_bv 64 Symbols.OrigPlain.s___progname)] GOT3.
    pimg_chunk NONE m 0x21cb0%Z [C8 (Z_to_bv 64 Symbols.OrigPlain.s___stack_chk_guard)] GG.
    pimg_chunk NONE m 0x21c38%Z [C8 z64] GD.
    pimg_chunk NONE m 0x21c40%Z
      [C8 (Z_to_bv 64 Symbols.OrigPlain.s_main); C8 (Z_to_bv 64 Symbols.OrigPlain.s__init);
      C8 (Z_to_bv 64 Symbols.OrigPlain.s__fini); C8 z64] GOT0.
    pimg_chunk NONE m 0x21ca0%Z [C8 (Z_to_bv 64 Symbols.OrigPlain.s___fini); C8 (Z_to_bv 64 Symbols.OrigPlain.s___init)]
      GIN.
    pimg_chunk NONE m Symbols.OrigPlain.s___init%Z [C8 (Z_to_bv 64 Symbols.OrigPlain.s___do_init)] INA.
    pimg_chunk NONE m Symbols.OrigPlain.s___do_init___initialized%Z [C1 (Z_to_bv 8 0)] INI.
    unfold libc_cells in LC. unfold td_cells in TDC.
    assert (HC : argc argv = Z.of_nat (length argv)) by reflexivity.
    assert (HE : envc envp = Z.of_nat (length envp)) by reflexivity.
    assert (P0GE : (usp0 + 184 <= P0)%Z).
    { unfold argc, envc in *. lia. }
    pose proof
      (munch_refl
      [(usp0 - 6144513, usp0); (Symbols.OrigPlain.s___do_init___initialized, 0x22ee1);
      (Symbols.OrigPlain.s____environ, 0x72f68);
      (Symbols.OrigPlain.s_builtin_tls, Symbols.OrigPlain.s___thread_list_lock); (Symbols.OrigPlain.s_main_tls,
        0x93070);
                            (Symbols.OrigPlain.s___stack_chk_guard, 0x932a0);
                            (Symbols.OrigPlain.s___progname, Symbols.OrigPlain.s___malloc_lock)]%Z m) as MU.
    pose proof (wmono_refl rsegs m) as WM.
    clearbody m.
    change (id (bytes_at rsegs m usp0 img)) in IMG. change (id (wr_at rsegs m usp0 (Z.of_nat (length img)))) in WR.
    iprefix.
    do 7 lstep.
    pose proof (bytes_at_read rsegs m usp0 _ 0 4 ARGC ltac:(lia) ltac:(rewrite length_le8; lia)) as RD.
    change (firstn 4 (skipn (Z.to_nat 0) (le8 (Z_to_bv 64 (argc argv))))) with (le4 (Z_to_bv 64 (argc argv))) in RD.
    let a := cur_mem_addr in replace (wa (usp0 + 0)) with a in RD by (unfold wa; rewrite Z.add_0_r; try reflexivity;
      symmetry; apply Z_to_bv_bv_unsigned).
    lstep. clear RD.
    replace (Z_to_bv 64 (Z.land usp0 18446744073709551600)) with sp0.
    2:{ change 18446744073709551600%Z with (2^64 - 2^4)%Z. rewrite land_align_down by lia.
        change (2^4)%Z with 16%Z. rewrite SP16, Z.sub_0_r. symmetry. apply Z_to_bv_bv_unsigned. }
    replace (sx32 (Z_to_bv 64 (argc argv))) with (Z_to_bv 64 (argc argv)).
    2:{ unfold sx32. f_equal. unfold argc. rewrite unsigned_lit by lia. symmetry. apply swrap32_small. lia. }
    steps_to Symbols.OrigPlain.s___libc_start_main%Z.
    carve_frame 32%nat ST.
    do 8 lstep.
    pose proof (rd_u64s_g rsegs _ (usp0 + 8) _ 0 _ (Z_to_bv 64 (usp0 + 8)) ARGV ltac:(rewrite nth_error_app1 by (rewrite
      argv_ptrs_length; unfold argc in *; lia); exact HP0) ltac:(unfold wa; f_equal; lia)) as RD.
    lstep. clear RD ARGV.
    do 3 lstep.
    replace (Z_to_bv 64 (usp0 + 8 + Z.shiftl (argc argv) 3 + 8)) with (Z_to_bv 64 (envp_addr sp0 argv))
      by (unfold envp_addr; f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
    clear ARGC RNDB.
    lstep. name_sp sp0 (-32)%Z.
    icallk (rinit_libc_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (usp0 - 6144513)%Z
              (envp_addr sp0 argv) (envp_ptrs (ed_top draw) argv envp execfn) (rnd_addr (la_rseq la) sp0 argv envp) P0
                arg0 _ _ _ _ uid hw (Z_to_bv 64 (draw_canary draw))
              _ la pentry gid (Z_to_bv 64 (xfn_base (ed_top draw) argv envp execfn))).
    all: lazymatch goal with
         | |- forall _, _ => ipost rsegs; unname_sp
         | |- Forall _ _ => first [exact EPS | exact NONUL]
         | |- _ => unname_sp; first [ hyp_by_addr | exact ENV | reflexivity | unfold envp_addr; lia ]
         end.
    rename PC into ST.
    unfold td_cells, rtd_cells, libc_cells, envp_addr in *.
    repeat match goal with
           | H : bytes_at _ _ _ (u64s _ ++ _) |- _ => clear H
           | H : bytes_at _ _ P0 _ |- _ => clear H
           | H : bytes_at _ _ (rnd_addr _ _ _ _) _ |- _ => clear H
           end.
    clear EPS NONUL NONUL0 VA2 VA3 VA4 P0HI RLO HLG SBG ASZ.
    steps_to 0x18c8c%Z. release_frame FR ST (bv_unsigned sp0). astep.
    carve_frame 48%nat ST. steps_to Symbols.OrigPlain.s___libc_start_init%Z.
    carve_frame 32%nat ST. steps_to Symbols.OrigPlain.s___do_init%Z.
    carve_frame 16%nat ST. steps_to 0x14840%Z. release_frame FR1 ST (usp0 + -80)%Z. astep.
    steps_to 0x18c2c%Z. release_frame FR0 ST (usp0 + -48)%Z. astep.
    steps_to Symbols.OrigPlain.s_main%Z.
    replace (Z_to_bv 64 (usp0 + 8 + Z.shiftl (argc argv) 3 + 8)) with (Z_to_bv 64 (usp0 + 8 * (argc argv + 2)))
      by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
    unfold id in IMG, WR.
    lazymatch type of MU with munch ?W m ?mf =>
      apply (bytes_at_transport rsegs W m mf usp0 img) in IMG; [| exact MU | cbn [disjoint_from]; lia];
      apply (wr_at_transport rsegs m mf) in WR; [| exact WM] end.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mf _) =>
      assert (NONE' : forall a : word, (bv_unsigned a < 0x94000)%Z ->
                outside
                  [(usp0 - 6144513, usp0); (Symbols.OrigPlain.s___do_init___initialized, 0x22ee1);
                  (Symbols.OrigPlain.s____environ, 0x72f68);
                  (Symbols.OrigPlain.s_builtin_tls, Symbols.OrigPlain.s___thread_list_lock);
                  (Symbols.OrigPlain.s_main_tls, 0x93070);
                         (Symbols.OrigPlain.s___stack_chk_guard, 0x932a0);
                         (Symbols.OrigPlain.s___progname, Symbols.OrigPlain.s___malloc_lock)]%Z (bv_unsigned a) -> mf a
                           = None)
        by (intros a Ha Ho; rewrite (MU a Ho); apply NONE; exact Ha);
      pimg_chunk' NONE' mf 0x21c60%Z [C8 (Z_to_bv 64 Symbols.OrigPlain.s___cxa_finalize); C8 z64] GCX;
      pimg_chunk' NONE' mf 0x21c70%Z [C8 (Z_to_bv 64 Symbols.OrigPlain.s_stderr)] GSE;
      pimg_chunk' NONE' mf 0x21cb8%Z [C8 (Z_to_bv 64 Symbols.OrigPlain.s_stderr); C8 (Z_to_bv 64
        Symbols.OrigPlain.s___fini)]
        GFI;
      pimg_chunk' NONE' mf Symbols.OrigPlain.s___fini%Z [C8 (Z_to_bv 64 Symbols.OrigPlain.s___do_fini)] FIA;
      pimg_chunk' NONE' mf Symbols.OrigPlain.s_stderr%Z [C8 (Z_to_bv 64 0x22cf0)] SEP;
      pimg_chunk' NONE' mf Symbols.OrigPlain.s___do_fini___finalized%Z [C1 (Z_to_bv 8 0)] FIN;
      pimg_chunk' NONE' mf Symbols.OrigPlain.s_exit_exit_lock%Z [C4 z64] EXL;
      pimg_chunk' NONE' mf Symbols.OrigPlain.s___stdout_used%Z [C8 (Z_to_bv 64 Symbols.OrigPlain.s___stdout_FILE)] SOU;
      pimg_chunk' NONE' mf Symbols.OrigPlain.s___stderr_used%Z [C8 (Z_to_bv 64 0x22cf0)] SEU;
      pimg_chunk' NONE' mf Symbols.OrigPlain.s___stdin_used%Z [C8 z64] SIN;
      pimg_chunk' NONE' mf Symbols.OrigPlain.s_ofl_head%Z [C8 z64] OFL;
      pimg_chunk' NONE' mf Symbols.OrigPlain.s___stdout_FILE%Z
        (file_cells (Z_to_bv 64 5) 0 0 0 Symbols.OrigPlain.s___stdout_write Symbols.OrigPlain.Sec.s_bss_p70820 1024 1
          z64 10
        (repeat (Z_to_bv 8 0) 80)) SOF;
      pimg_chunk' NONE' mf Symbols.OrigPlain.Sec.s_bss_p70820%Z [CB 1024 (repeat (Z_to_bv 8 0) 1024)] SBUF;
      pimg_chunk' NONE' mf 0x22cf0%Z
        (file_cells (Z_to_bv 64 5) 0 0 0 Symbols.OrigPlain.s___stdio_write Symbols.OrigPlain.Sec.s_bss_p70818 0 2 z64
          0xffffffff
        (repeat (Z_to_bv 8 0) 80)) SEF
    end.
    lazymatch goal with TD : rw_cells _ _ Symbols.OrigPlain.s_builtin_tls _ |- _ =>
      apply (proj1 (rw_cells_app _ _ _ [_;_;_;_;_] _)) in TD; destruct TD as [TDa TD];
      apply (proj1 (rw_cells_app _ _ _ [_] _)) in TD; destruct TD as [ERR TDb] end.
    match type of ERR with rw_cells _ _ ?A _ => replace A with Symbols.OrigPlain.s_builtin_tls_p24%Z in ERR by
      reflexivity
      end.
    match type of TDb with rw_cells _ _ ?A _ => replace A with Symbols.OrigPlain.s_builtin_tls_p28%Z in TDb by
      reflexivity
      end.
    lazymatch goal with L : rw_cells _ _ Symbols.OrigPlain.s___libc _ |- _ =>
      rewrite envp_ptrs_length in L;
      replace (usp0 + 8 * (argc argv + 2) + 8 * (Z.of_nat (length envp) + 1))%Z with (auxv_addr sp0 argv envp) in L
        by (unfold auxv_addr; lia);
      apply (proj1 (rw_cells_app _ _ _ [_;_;_;_;_] _)) in L; destruct L as [LCa LCb] end.
    match type of LCb with rw_cells _ _ ?A _ => replace A with Symbols.OrigPlain.s___libc_p8%Z in LCb by reflexivity
      end.
    apply evt_done. unfold pat_main, envp_addr. cbn [RL_la RL_top RL_execfn RL_gid run_launch_of].
    repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    repeat match goal with |- _ /\ _ => split end.
    all: lazymatch goal with
         | |- stdout_file _ _ =>
             exists (Z_to_bv 64 5), z64, (repeat (Z_to_bv 8 0) 80), (repeat (Z_to_bv 8 0) 1024);
             cbn [so_active so_first so_lbf_nl so_buf stdout_init zlength length to_bytes map firstn];
             split; [exact SOF|]; split; [reflexivity|]; split; [exact SBUF|]; split; [reflexivity|];
             split; [apply (proj1 (Z.leb_le _ _)); vm_compute; reflexivity|]; intros _; reflexivity
         | |- stderr_file _ => exists (Z_to_bv 64 5), z64, 0%Z, 0%Z, (repeat (Z_to_bv 8 0) 80); exact SEF
         | |- nth_error _ _ = _ => exact HP0
         | |- wr_at _ _ _ _ => exact WR
         | |- forall _, _ => intros a Ha Hout; rewrite (MU a); [apply NONE; lia|];
                              unfold pcrt_written in Hout; cbn [outside] in Hout |- *; lia
         | |- _ => first [hyp_by_addr | lia]
         end.
  Qed.
End Proof.
