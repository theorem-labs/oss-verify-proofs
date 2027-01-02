(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the closing parts over HeapS.t (the plain and UBSan builds) of ptarget_run_proof
   (Plain/RF_target_run.v) and main (Plain/RF_main*.v), proved by the walks of P12w.v, one Section per function; from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_target_run.v (lines 29-33, 59-63,
   94-98, 100-104, 106-107, 109-110, 113-118, 127-130, 134-143, 187-198, 205-222, 224-229, 239-244, 246-264, 266-296,
   298-301, 303-455, 457-471, 473, 475-540, 542-546, 554-576, 578-593, 595-693, 695-768: land3_range; Forall_skipn',
   renamed tg_skipn; plen, PAY, payload, cfg, calls, LBT, dptr, oreg, omodel, FRAME, PIN, INV0c, RUNST0, facts,
   block_facts, pdrv_pres_of_munch, LB_below, INV0_after_heap, INV_after_incb, unsigned_wz_mod32, call_body, calls_loop,
   retv, run_tail, PRE1, trun_empty, pdrv_pres_of_newblock, trun_copy and trun_main with the section's context, renamed
   with tg_ (pdrv_pres_of_munch as tg_pdrv_of_munch, unsigned_wz_mod32 as tg_wz_mod32, trun_empty as tg_empty,
   pdrv_pres_of_newblock as tg_pdrv_of_newblock, trun_copy as tg_copy, trun_main as tg_main) and adapted to field
   addresses and the walk's code hypotheses; the statement of atx_cellsA_heap_pres, as tg_atxA_pres);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_main_B1.v (lines 35-37, 48-52, 61-65,
   69-73, 111-114, 121-128, 130-136, 138-143, 146-156, 183-222, 224-268: s_oom, s_short and s_over; str_range,
   stderr_file0_wfile0, BUF, RDINV, RDBRK, POSTBODY, rd_read_part, fprintf_exit and fwrite_exit, renamed with mp_ and
   adapted; the statement of stderr_wfile0_heap_pres, as mp_wfile0_heap_pres);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_main_C.v (lines 40-48, 64-65, 69-78,
   156-162, 164-175, 177-180, 182-186, 188-196, 198-361: list6, skipn4, le16_cons, znth2_cons and testbit15, outside
   their section, with their Proof using lines and pin_clear steps dropped; main_tail, main_rest, main_model_eq, HDR,
   RUN0, diagC_exit and phaseC, renamed with mp_ and adapted);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_main_B2.v (lines 27-33, 35-47,
   226-251: rw_cells_CB0, rw_cells_CB_join and rd_read, renamed mp_cb0, mp_cb_join and mp_rd_read and adapted);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_main_A.v (lines 27-30, 44-46, 54-57,
   59-67, 69-72, 74-81, 83-100, 102-112, 134-141, 159-204, 206-219, 221-284: stderr_file0_wfile, BASE, IMGB_top,
   BASE_heap_pres, WOK, WOK_outside, BASE_munch, RHEAP_munchW, P1, main_to_test, main_to_P1 and main_usage, renamed with
   mp_ (main_to_test as mp_to_test, main_to_P1 as mp_to_P1, main_usage as mp_usage) and adapted);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_main_B3.v (lines 67-83, 85-100,
   102-230, 232-268, 270-274, 276-288: after_test, rd_nogrow, rd_grow, rd_body, POSTLOOP and rd_loop, renamed with mp_
   and adapted); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_main_B4.v (lines 62-68,
   70-74, 80-225: RDONE, POSTB and main_read_all, renamed with mp_ (main_read_all as mp_read_all) and adapted);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_main_D.v (lines 57-59, 61-93, 95-176:
   BASE2, free_return and phaseDE, renamed with mp_ (phaseDE as mp_phaseD) and adapted);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_main.v (lines 32-50: main_from_P1,
   adapted as mp_from_P1), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: 17 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the proofs of tg_facts and tg_block_facts have a Proof using line, so that their
   closed statements stay as they were; a comment is added. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; comments that gave a merged file's
   path give its new place; lines that got too long are broken; 36 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/P12tM.v, SHA-256
   2da8465a5c91e667a4237adec9e4987c30bc1ef12aceaa83ababed2e099cc13b and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/CMonadX.v, SHA-256
   7dee7b21a2954089d8cd8a83d1f88093e217db9e2b49f1248dba54eefc4ce96f and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Harness_iface.v, SHA-256
   f422ea3f6e1cc99b5c3dfdb0becc9c3e0f5bf2e55ad1d77282c9d566618dd6f7 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_target_run.v, SHA-256
   817f7272aa4abf75535f79ff0cbde23fe2b0ee7f5d332e4c20760ba5191586c2 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_main_C.v, SHA-256
   2b59841e8e9551fb9825ea014e1136dbe5bc4054902a5a5ced7e2f72cf17384b; the end of the image is a variable or a field, not
   a number; offsets and lengths of one binary became fields of the record, or went to the build's own file; the
   harness's contract: a model with choices, a static buffer that a call may change; lemmas name the section variables
   that they use; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: repeated notations left out; loads and names of other files brought up to date;
   comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P12tM.v,
   SHA-256 d97eef99305860735c7e109f8c3cbb71d31d99fc88f88b48f6cb0faf10c106ea; with the module paths of this target. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs
  Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.ExecF StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  ProgramModel Prog KStepAnd2More.
Import Prelim StdioAnd5More.Monad StdioAnd5More.Stdio StdioAnd5More.Driver
  ProgramModel.Adapter Prog KStepAnd2More.PState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require
  Malloc_ifaceAnd2More MallocRep.
Import Malloc_ifaceAnd2More.MallocBlocks Malloc_ifaceAnd2More.Malloc_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc.MallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymPlainAnd3More.
Import OffsetPairAnd3More.CodeAt OffsetPairAnd3More.SymZb SymPlainAnd3More.SymPlain.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import HeapS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AD_main_C_generalAnd6More
  P12tM_generalAnd8More
  P12w_general SFModel_generalAndF_memset_general driver_c_generalAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require malloc_c_data.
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
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.

From Stdlib Require ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac ITree Nodes
  Arr
  MemAnd3More SysStepAndMonadX MachineSteps_MStateAndPropExec InitMem RegsEquivAnd2More RunConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More Printf_piecesAnd4More Startup_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require driver_c malloc_c free_c emit_printf_c
  memcpy_c
  atexit_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require RSimAnd8More
  CRSimAnd7More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P12w.
Local Ltac zs_idioms ::= SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Import P12tM_generalAnd8More.P12tM_general.P12tM.
(** target_run's closing part over HeapS.t: ptarget_run_proof (module RF_target_run of Plain/PlainDriver.v) over the
    driver contract, its step parts replaced by the segments of target_run's walk at the footprint allF. *)
Section TargetRunT.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.StackLayout
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run.
Import Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
Import Lib.Tac Lib.ITree Lib.Nodes Lib.Arr MemAnd3More.FP SysStepAndMonadX.MonadX MachineSteps_MStateAndPropExec.MState
  MemAnd3More.Mem SysStepAndMonadX.SysStep
  Lib.InitMem RegsEquivAnd2More.Frame
  Lib.RunConst.
Import SFW1_lemmasAnd2More.DrvAgree Printf_piecesAnd4More.Keeps.
Import StepFAndExecF.ExecF StepFAndExecF.StepF.
Import Spec.Prelim StdioAnd5More.Monad StdioAnd5More.Stdio StdioAnd5More.Driver ProgramModel.Adapter Spec.Prog
  KStepAnd2More.PState.
Import Malloc_ifaceAnd2More.MallocBlocks Malloc_ifaceAnd2More.Malloc_iface Malloc.MallocRep.
Import OffsetPairAnd3More.CodeAt OffsetPairAnd3More.SymZb SymPlainAnd3More.SymPlain.
Import Prog.HeapS.
Import P12w.
Import ListNotations.
Import ITree.Exc.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Open Scope mspec_scope.
Import PerFun.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).

Lemma tg_skipn : forall {A} (P : A -> Prop) n (l : list A), Forall P l -> Forall P (skipn n l).
Proof.
  intros A P n. induction n as [|n IH]; intros l H; [exact H|]. destruct l as [|x l]; cbn; [constructor|].
  inversion H; subst. apply IH. assumption.
Qed.

Lemma tg_wz_mod32 : forall r, bv_unsigned (Z_to_bv 64 r) mod 2^32 = r mod 2^32.
Proof. intros r. rewrite unsigned_lit_wrap. apply Z.mod_mod_divide. exists (2^32). reflexivity. Qed.

Lemma tg_implM_evtF : forall segs {A} (c : @M PState A) s Q ms,
  evtF segs allF (fun ms' => implM segs c s Q ms') ms -> implM segs c s Q ms.
Proof.
  intros segs A c s Q ms H. eapply implM_evt; [apply (evtF_evt segs allF); exact H | intros ms' H'; exact H'].
Qed.

Lemma tg_implMC_evtF : forall segs {A} (c : RSimAnd8More.CMonad.MC PState A) s Q ms,
  evtF segs allF (fun ms' => RSimAnd8More.CMonad.implMC segs c s Q ms') ms -> RSimAnd8More.CMonad.implMC segs c s Q ms.
Proof using . ltac2:(PinC.pin_clear []).
  intros segs A c s Q ms H. eapply RSimAnd8More.CMonad.implMC_evt; [apply (evtF_evt segs allF); exact H | intros ms' H';
    exact H'].
Qed.
(** A bind of a lifted return, and of a lifted step followed by a return. *)
Lemma tg_liftret : forall segs {A B} (a : A) (f : A -> RSimAnd8More.CMonad.MC PState B) s Q ms,
  RSimAnd8More.CMonad.implMC segs (f a) s Q ms -> RSimAnd8More.CMonad.implMC segs (RSimAnd8More.CMonad.cmbind
    (RSimAnd8More.CMonad.clift (mret a)) f) s Q ms.
Proof using . ltac2:(PinC.pin_clear []). intros segs A B a f s Q ms H. exact H. Qed.
Lemma tg_liftbindret : forall segs {A B C} (a : @M PState A) (g : A -> B) (f : B -> RSimAnd8More.CMonad.MC PState C) s
  Q1 Q ms,
  implM segs a s Q1 ms -> (forall x s' ms', Q1 x s' ms' -> RSimAnd8More.CMonad.implMC segs (f (g x)) s' Q ms') ->
  RSimAnd8More.CMonad.implMC segs (RSimAnd8More.CMonad.cmbind (RSimAnd8More.CMonad.clift (x <- a ;; mret (g x))) f) s Q
    ms.
Proof using . ltac2:(PinC.pin_clear []).
  intros segs A B C a g f s Q1 Q ms H K.
  apply RSimAnd8More.CMonad.implMC_bind with (Q1 := fun y s' ms' => RSimAnd8More.CMonad.implMC segs (f y) s' Q ms'); [|
    intros y s' ms' H'; exact
    H'].
  apply RSimAnd8More.CMonad.implMC_lift. eapply implM_bind; [exact H|]. intros x s' ms' H'. apply implM_ret. apply
    evt_done.
  exact (K x s' ms' H').
Qed.

Section TRP.
Context {rcT : runConstT}.
Variable segs : list Segment.
Variable SY : HeapS.t.
Variables k1 k2 k3 k4 k5 : Z.
Local Notation RHEAP := (malloc_c.rmalloc.RHEAP segs SY k1 k2 k3 k4).
Local Notation rheap_pres := (malloc_c.rmalloc.rheap_pres segs SY k2 k5).
Local Notation rauxv_ok := (malloc_c.rmalloc.rauxv_ok segs SY).
Local Notation rclient_range := (driver_c.driver.rclient_range SY k2 k5).
Local Notation pdrv_pres := (driver_c.driver.pdrv_pres segs SY k2 k5).
Local Notation stdout_file := (driver_c.driver.stdout_file segs SY).
Local Notation stderr_file0 := (driver_c.driver.stderr_file0 segs SY).
Local Notation atx_cellsA := (driver_c.driver.atx_cellsA segs SY).
Local Notation RERRNO := (HeapS.s____environ SY + 44).
Local Notation PIF := (HeapS.s_target_run_initialized SY).
Local Notation PATX := (HeapS.s_finished_atexit SY).
Local Notation ZA := (HeapS.s_target_run SY).

(** The callees, at their contracts (free's statement is [rfree_stmt] of module RMalloc_iface of
    Plain/RF_ntf_EAnd4More.v over the contract's names). *)
Hypothesis MALLOC : malloc_c.rmalloc.rmalloc_c segs SY k1 k2 k3 k4 k5.
Hypothesis FREE : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    : word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : PState) (LB : list block) (p : bptr)
    (A n lo B : Z) (errv : word),
  RHEAP s LB m -> In (p, A, n) LB -> rauxv_ok m B -> bv_unsigned sp <= B ->
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 8192 ->
  rw_cells segs m (errno_addr tp) [C4 errv] -> mem_inv segs m -> tp = Z_to_bv 64 (HeapS.s____environ SY + 208) ->
  a0 = Z_to_bv 64 A ->
  implM segs (raw_free p) s
    (fun (_ : unit) s' ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
       ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (ret_pc ra) fc None m' (seg_rom segs)
       /\ mem_inv segs m' /\ stk segs m' lo (bv_unsigned sp) /\ rw_cells segs m' (errno_addr tp) [C4 errv]
       /\ rauxv_ok m' B /\ rheap_pres (lb_remove p LB) (bv_unsigned sp) m m' /\ ps_fa s' = ps_fa s
       /\ ps_so s' = ps_so s /\ RHEAP s' (lb_remove p LB) m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (HeapS.s_free SY)) fc None m (seg_rom segs)).
Hypothesis FNULL : free_c.rfree_null.rfree_null_c segs SY.
Hypothesis FUZZ : driver_c.driver.fuzz_one_stmt segs SY k1 k2 k3 k4 k5.
Hypothesis EMIT : emit_printf_c.emit_printf.emit_printf_c segs SY k5 ps_so set_so_ps.
Hypothesis FWXO : emit_printf_c.emit_printf.fwritex_stdout_stmt segs SY k5.
Hypothesis ATX : atexit_c.atexit_guard_spec_F_atexit.atexit_guard_spec_F_atexit_c segs SY k5.
Hypothesis MCPY : memcpy_c.rmemcpy.rmemcpy_c segs SY.
Hypothesis CODE : code_ok segs ZA (target_run_items PIF (HeapS.s_malloc SY) (HeapS.s_memcpy SY)
  (HeapS.s_oft_exit_guard SY) (HeapS.s_atexit SY) (HeapS.s_LLVMFuzzerTestOneInput SY) (HeapS.s_emit_printf SY)
  (HeapS.s_free SY) (HeapS.x_got SY + 72) (HeapS.s_oft_argc SY)).
(* ORD: the fuzz-init GOT slot above k2 and below the stack guard's GOT slot; stderr (oft_argc + 24, 232 bytes),
   stdout's FILE (232 bytes), the init flag's 16 bytes (in_callback at its + 4), errno, the atexit block (544
   bytes), the stack guard, __libc (16 bytes), the malloc context (928 bytes) and stdout's buffer (ofl_lock + 32,
   1024 bytes) in this order, below k5, k5 below the least ATOP, and k2 above 0x10000 (the low bound of
   [rblock_range]). Each link proves it by computation. *)
Hypothesis ORD : ((k2 <=? HeapS.x_got SY + 72) &&
  ((HeapS.x_got SY + 80 <=? HeapS.g___stack_chk_guard SY) &&
  ((HeapS.g___stack_chk_guard SY + 8 <=? HeapS.s_oft_argc SY + 24) &&
  ((HeapS.s_oft_argc SY + 256 <=? HeapS.s___stdout_FILE SY) &&
  ((HeapS.s___stdout_FILE SY + 232 <=? PIF) &&
  ((PIF + 4 =? HeapS.s_oft_in_callback SY) &&
  ((PIF + 16 <=? HeapS.s____environ SY + 44) &&
  ((HeapS.s____environ SY + 48 <=? PATX) &&
  ((PATX + 544 <=? HeapS.s___stack_chk_guard SY) &&
  ((HeapS.s___stack_chk_guard SY + 8 <=? HeapS.s___libc SY) &&
  ((HeapS.s___libc SY + 16 <=? HeapS.s___malloc_context SY) &&
  ((HeapS.s___malloc_context SY + 928 <=? HeapS.s_ofl_lock SY + 32) &&
  ((HeapS.s_ofl_lock SY + 1056 <=? k5) &&
  ((k5 <=? 0x7fff7f800000) && (0x10000 <=? k2)))))))))))))))%Z = true.
Hypothesis ALN : Z.eqb (PIF mod 16) 0 = true.
(** Kit facts, over the contract's names; [rclient_write_ok] is the build's kit definition. *)
Variable rclient_write_ok : list block -> Z * Z -> Prop.
Hypothesis KWA : forall LB iv, ATOP <= fst iv -> rclient_write_ok LB iv.
Hypothesis KWS : forall LB iv, k2 <= fst iv /\ snd iv <= k5
  /\ (snd iv <= HeapS.s___libc SY \/ HeapS.s___malloc_context SY + 928 <= fst iv)
  /\ (snd iv <= HeapS.s___stack_chk_guard SY \/ HeapS.s___stack_chk_guard SY + 8 <= fst iv)
  /\ (snd iv <= HeapS.g___stack_chk_guard SY \/ HeapS.g___stack_chk_guard SY + 8 <= fst iv) -> rclient_write_ok LB iv.
Hypothesis KWB : forall LB iv, (exists b, In b LB /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) ->
  rclient_write_ok LB iv.
Hypothesis KFR : forall s LB m m' W,
  RHEAP s LB m -> munch W m m' -> wmono segs m m' -> Forall (rclient_write_ok LB) W -> RHEAP s LB m'.
Hypothesis KBR : forall s LB m b, RHEAP s LB m -> In b LB ->
  malloc_c_data.rmalloc_2.rblock_range k5 (blk_addr b) (blk_size b).
Hypothesis KND : forall s LB m, RHEAP s LB m -> List.NoDup (map blk_id LB).
Hypothesis KDJ : forall s LB m b1 b2,
  RHEAP s LB m -> In b1 LB -> In b2 LB -> blk_id b1 <> blk_id b2 ->
  blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.
Hypothesis KSSP : forall s LB m, RHEAP s LB m -> emit_printf_c.emit_printf.ssp_cells segs SY m CAN.
Hypothesis KLH : forall s LB m, RHEAP s LB m ->
  exists (cdt thr sec : byte) (tm1 : word),
    rw_cells segs m (HeapS.s___libc SY) [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1].
Hypothesis KAUX : forall m m' B W,
  rauxv_ok m B -> munch W m m' -> wmono segs m m' ->
  Forall (fun iv : Z * Z => snd iv <= B /\ (snd iv <= HeapS.s___libc SY + 8 \/ HeapS.s___libc SY + 8 + 8 <= fst iv)) W
    ->
  rauxv_ok m' B.
Hypothesis KLR : forall b LB, List.NoDup (map blk_id (b :: LB)) -> lb_remove (blk_id b) (b :: LB) = LB.

Lemma tg_ord : k2 <= HeapS.x_got SY + 72 /\ HeapS.x_got SY + 80 <= HeapS.g___stack_chk_guard SY
  /\ HeapS.g___stack_chk_guard SY + 8 <= HeapS.s_oft_argc SY + 24
  /\ HeapS.s_oft_argc SY + 256 <= HeapS.s___stdout_FILE SY /\ HeapS.s___stdout_FILE SY + 232 <= PIF
  /\ PIF + 4 = HeapS.s_oft_in_callback SY /\ PIF + 16 <= HeapS.s____environ SY + 44
  /\ HeapS.s____environ SY + 48 <= PATX /\ PATX + 544 <= HeapS.s___stack_chk_guard SY
  /\ HeapS.s___stack_chk_guard SY + 8 <= HeapS.s___libc SY /\ HeapS.s___libc SY + 16 <= HeapS.s___malloc_context SY
  /\ HeapS.s___malloc_context SY + 928 <= HeapS.s_ofl_lock SY + 32 /\ HeapS.s_ofl_lock SY + 1056 <= k5
  /\ k5 <= 0x7fff7f800000 /\ 0x10000 <= k2.
Proof.
  pose proof ORD as H.
  repeat lazymatch type of H with (_ && _) = true => apply andb_prop in H; destruct H as [?H H] end.
  repeat match goal with
         | X : (_ <=? _) = true |- _ => apply Z.leb_le in X
         | X : (_ =? _) = true |- _ => apply Z.eqb_eq in X
         end.
  repeat split; assumption.
Qed.

Local Ltac ordf := pose proof tg_ord as (O0 & O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14);
  pose proof (HeapS.x_got_rng SY) as R0; pose proof (HeapS.g___stack_chk_guard_rng SY) as R1;
  pose proof (HeapS.s_target_run_rng SY) as R2; pose proof ATOP_lo as ATOPR.

Lemma tg_zir : rng allF 0x10000 ((@img_top (HeapS.top SY)) - 0x10000).
Proof. apply rng_allF; apply img_top_64. Qed.

Lemma tg_errno : errno_addr (Z_to_bv 64 (HeapS.s____environ SY + 208)) = RERRNO.
Proof.
  pose proof (HeapS.s____environ_rng SY). rewrite unsigned_lit by lia. lia.
Qed.

Lemma tg_range_addr : forall LB SP A n a,
  rclient_range LB SP A n -> A <= a < A + n -> malloc_c.rmalloc.rclient_addr SY k2 k5 LB SP a.
Proof.
  intros LB SP A n a HR Ha.
  unfold driver_c.driver.rclient_range, malloc_c.rmalloc.rclient_addr, malloc_c.rmalloc.ralloc_static,
    malloc_c.rmalloc.RLIBC, malloc_c.rmalloc.RCTX, malloc_c_data.rmalloc.RERRNO, malloc_c.rmalloc.RSSP_GUARD,
    malloc_c.rmalloc.RGOT_SSP in *.
  destruct HR as [H|[H|(b & Hb & H1 & H2)]]; [left; lia| right; left; lia|].
  right; right. exists b. split; [exact Hb| lia].
Qed.

Lemma tg_pres_rw : forall LB SP m m' A cs,
  rheap_pres LB SP m m' -> rw_cells segs m A cs -> rclient_range LB SP A (Z.of_nat (cells_size cs)) ->
  rw_cells segs m' A cs.
Proof.
  intros LB SP m m' A cs HP H HR. eapply rw_cells_magree; [exact HP| exact H|].
  intros a Ha. eapply tg_range_addr; [exact HR| exact Ha].
Qed.

Lemma tg_pres_bytes : forall LB SP m m' A bs,
  rheap_pres LB SP m m' -> bytes_at segs m A bs -> rclient_range LB SP A (Z.of_nat (length bs)) ->
  bytes_at segs m' A bs.
Proof.
  intros LB SP m m' A bs HP H HR. eapply bytes_at_magree; [exact HP| exact H|].
  intros a Ha. eapply tg_range_addr; [exact HR| exact Ha].
Qed.

Lemma tg_pres_weaken : forall LB LB' SP SP' m m',
  rheap_pres LB SP m m' -> SP <= SP' -> (forall b, In b LB' -> In b LB) -> rheap_pres LB' SP' m m'.
Proof.
  intros LB LB' SP SP' m m' H HS HL a Ha Hc. apply H; [exact Ha|].
  destruct Hc as [Hc|[Hc|(b & Hb & Hr)]]; [left; lia| right; left; exact Hc| right; right].
  exists b. split; [apply HL; exact Hb| exact Hr].
Qed.

Lemma tg_heap_ext : forall s s' LB m, RHEAP s LB m -> ps_m s' = ps_m s -> ps_brk s' = ps_brk s -> RHEAP s' LB m.
Proof.
  intros s s' LB m (st & LB0 & HP & H1 & H2 & H3) E1 E2. exists st, LB0. rewrite E1, E2. auto 6.
Qed.

Lemma tg_pdrv_trans : forall LB SP m1 m2 m3, pdrv_pres LB SP m1 m2 -> pdrv_pres LB SP m2 m3 -> pdrv_pres LB SP m1 m3.
Proof.
  intros LB SP m1 m2 m3 H1 H2 a Ha Hc Hx. destruct (H1 a Ha Hc Hx) as [E1 W1]. destruct (H2 a Ha Hc Hx) as [E2 W2].
  split; [congruence| auto].
Qed.

Lemma tg_pdrv_of_heap : forall LB SP m m', rheap_pres LB SP m m' -> pdrv_pres LB SP m m'.
Proof. intros LB SP m m' H a Ha Hc _. apply H; [exact Ha| exact Hc]. Qed.

Lemma tg_fc_size : forall flags wend wpos wbase writefn buf bufsize fd mode lbf tail,
  Z.of_nat (cells_size (driver_c.driver.file_cells SY flags wend wpos wbase writefn buf bufsize fd mode lbf tail)) =
    232.
Proof. reflexivity. Qed.

Lemma tg_stdout_agree : forall (P : Z -> Prop) m m' so, magree segs P m m' ->
  (forall a, (HeapS.s___stdout_FILE SY <= a < HeapS.s___stdout_FILE SY + 232)
             \/ (HeapS.s_ofl_lock SY + 32 <= a < HeapS.s_ofl_lock SY + 32 + 1024) -> P a) ->
  stdout_file m so -> stdout_file m' so.
Proof.
  intros P m m' so AG HP (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
  exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| split; [exact F4| split;
    [exact F5| exact F6]]]]].
  - eapply rw_cells_magree; [exact AG| exact F1|]. intros a Ha. apply HP. left. rewrite tg_fc_size in Ha. lia.
  - eapply rw_cells_magree; [exact AG| exact F3|]. intros a Ha. apply HP. right.
    change (Z.of_nat (cells_size [CB 1024 bufbytes])) with 1024 in Ha. lia.
Qed.

Lemma tg_stderr_agree : forall (P : Z -> Prop) m m', magree segs P m m' ->
  (forall a, HeapS.s_oft_argc SY + 24 <= a < HeapS.s_oft_argc SY + 24 + 232 -> P a) ->
  stderr_file0 m -> stderr_file0 m'.
Proof.
  intros P m m' AG HP H. unfold driver_c.driver.stderr_file0 in *.
  eapply rw_cells_magree; [exact AG| exact H|]. intros a Ha. apply HP. cbn in Ha. lia.
Qed.

Lemma tg_atxA_agree : forall (P : Z -> Prop) m m', magree segs P m m' ->
  (forall a, (PATX <= a < PATX + 40) \/ (PATX + 288 <= a < PATX + 296) -> P a) ->
  atx_cellsA m -> atx_cellsA m'.
Proof.
  intros P m m' AG HP [H1 H2]. split.
  - eapply rw_cells_magree; [exact AG| exact H1|]. intros a Ha. apply HP. left. cbn in Ha.
    unfold driver_c.driver.PATX in Ha. lia.
  - eapply rw_cells_magree; [exact AG| exact H2|]. intros a Ha. apply HP. right. cbn in Ha.
    unfold driver_c.driver.PATX in Ha. lia.
Qed.

(** The static cells that the driver keeps lie in [0x10000, k5). *)
Lemma tg_stdout_box : forall a, (HeapS.s___stdout_FILE SY <= a < HeapS.s___stdout_FILE SY + 232)
  \/ (HeapS.s_ofl_lock SY + 32 <= a < HeapS.s_ofl_lock SY + 32 + 1024) -> 0x10000 <= a < k5.
Proof. intros a Ha. ordf. lia. Qed.
Lemma tg_stderr_box : forall a, HeapS.s_oft_argc SY + 24 <= a < HeapS.s_oft_argc SY + 24 + 232 -> 0x10000 <= a < k5.
Proof. intros a Ha. ordf. lia. Qed.
Lemma tg_atx_box : forall a, (PATX <= a < PATX + 40) \/ (PATX + 288 <= a < PATX + 296) -> 0x10000 <= a < k5.
Proof. intros a Ha. ordf. lia. Qed.
Lemma tg_errno_box : forall a, RERRNO <= a < RERRNO + 4 -> 0x10000 <= a < k5.
Proof. intros a Ha. ordf. lia. Qed.
Lemma tg_pin_box : forall a, PIF + 4 <= a < PIF + 4 + 1 -> 0x10000 <= a < k5.
Proof. intros a Ha. ordf. lia. Qed.

Lemma tg_stdout_pres : forall LB SP m m' so, rheap_pres LB SP m m' -> stdout_file m so -> stdout_file m' so.
Proof.
  intros LB SP m m' so HP. apply (tg_stdout_agree _ _ _ _ HP). intros a Ha. ordf. right; left.
  unfold malloc_c.rmalloc.ralloc_static, malloc_c.rmalloc.RLIBC, malloc_c.rmalloc.RCTX, malloc_c_data.rmalloc.RERRNO,
    malloc_c.rmalloc.RSSP_GUARD, malloc_c.rmalloc.RGOT_SSP. lia.
Qed.

Lemma tg_stderr_pres : forall LB SP m m', rheap_pres LB SP m m' -> stderr_file0 m -> stderr_file0 m'.
Proof.
  intros LB SP m m' HP. apply (tg_stderr_agree _ _ _ HP). intros a Ha. ordf. right; left.
  unfold malloc_c.rmalloc.ralloc_static, malloc_c.rmalloc.RLIBC, malloc_c.rmalloc.RCTX, malloc_c_data.rmalloc.RERRNO,
    malloc_c.rmalloc.RSSP_GUARD, malloc_c.rmalloc.RGOT_SSP. lia.
Qed.

Lemma tg_client : forall LX SP' A n, k2 <= A -> A + n <= k5 ->
  (A + n <= HeapS.s___libc SY \/ HeapS.s___malloc_context SY + 928 <= A) ->
  (A + n <= RERRNO \/ RERRNO + 4 <= A) ->
  (A + n <= HeapS.s___stack_chk_guard SY \/ HeapS.s___stack_chk_guard SY + 8 <= A) ->
  (A + n <= HeapS.g___stack_chk_guard SY \/ HeapS.g___stack_chk_guard SY + 8 <= A) ->
  rclient_range LX SP' A n.
Proof. intros. right; left. unfold malloc_c.rmalloc.RLIBC, malloc_c.rmalloc.RCTX, malloc_c_data.rmalloc.RERRNO,
  malloc_c.rmalloc.RSSP_GUARD, malloc_c.rmalloc.RGOT_SSP. repeat split; assumption. Qed.

Lemma tg_client_pif : forall LX SP', rclient_range LX SP' (PIF + 16) 0.
Proof. intros. ordf. apply tg_client; lia. Qed.

Lemma tg_atxA_pres : forall LX SP' m m', rheap_pres LX SP' m m' -> atx_cellsA m -> atx_cellsA m'.
Proof.
  intros LX SP' m m' HP H. apply (tg_atxA_agree _ _ _ HP); [| exact H]. intros a Ha. ordf.
  eapply (tg_range_addr LX SP' PATX 296); [apply tg_client; lia| lia].
Qed.

Lemma tg_pin_pres : forall LX SP' c m m', rheap_pres LX SP' m m' ->
  rw_cells segs m (PIF + 4) [C1 c] -> rw_cells segs m' (PIF + 4) [C1 c].
Proof.
  intros LX SP' c m m' HP H. eapply tg_pres_rw; [exact HP| exact H|]. ordf. cbn. apply tg_client; lia.
Qed.

Local Notation trA f := (f segs ZA PIF (HeapS.s_malloc SY) (HeapS.s_memcpy SY) (HeapS.s_oft_exit_guard SY)
  (HeapS.s_atexit SY) (HeapS.s_LLVMFuzzerTestOneInput SY) (HeapS.s_emit_printf SY) (HeapS.s_free SY)
  (HeapS.x_got SY + 72) (HeapS.s_oft_argc SY) allF (proj1 CODE) (proj2 CODE)) (only parsing).
Local Notation trB f := (f segs 0x10000 (@img_top (HeapS.top SY)) ZA PIF (HeapS.s_malloc SY) (HeapS.s_memcpy SY)
  (HeapS.s_oft_exit_guard SY) (HeapS.s_atexit SY) (HeapS.s_LLVMFuzzerTestOneInput SY) (HeapS.s_emit_printf SY)
  (HeapS.s_free SY) (HeapS.x_got SY + 72) (HeapS.s_oft_argc SY) allF (proj1 CODE) (proj2 CODE)
  (HeapS.s_target_run_initialized_rng SY) tg_zir) (only parsing).

Definition tg_atxpre (m : word -> option byte) : Prop :=
  atexit_c.atexit_guard_spec_F_atexit.atx_cells0 segs SY m
  /\ exists (cdt thr sec : byte) (tm1 : word),
       rw_cells segs m (HeapS.s___libc SY) [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1].

(** memcpy's call in TRw's form at allF, from its contract. *)
Lemma tg_zbmc : ltac:(let t := type of (trA tr_copy (fun _ _ _ _ _ _ => True)) in
                      lazymatch t with ?T -> _ => exact T end).
Proof.
  unfold zbundle. intros until junk. intros SRC LEN DST SEP RN RS RD MI RQ ST LOQ DJ _ _ _ _.
  eapply evtF_mono.
  { apply evt_evtF_allF. eapply MCPY; [exact SRC| exact LEN| exact DST| exact SEP| exact MI| reflexivity| reflexivity|
      reflexivity| lia| lia| lia]. }
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI'
              & DST' & SRC').
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [exact E|]. split.
  { eapply munch_weaken; [| exact MU]. intros x (_ & H & _). exact (conj H I). }
  split; [exact WM|]. split; [exact MI'|]. split; [| split; [exact DST'| exact SRC']].
  eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. cbn. split; [lia| exact I].
Qed.

(** atexit's call in TRw's form at allF, from its contract. *)
Lemma tg_zbatx : ltac:(let t := type of (tr_init segs 0x10000 (@img_top (HeapS.top SY)) k5 ZA PIF (HeapS.s_malloc SY)
  (HeapS.s_memcpy SY)
    (HeapS.s_oft_exit_guard SY) (HeapS.s_atexit SY) (HeapS.s_LLVMFuzzerTestOneInput SY) (HeapS.s_emit_printf SY)
    (HeapS.s_free SY) (HeapS.x_got SY + 72) (HeapS.s_oft_argc SY) PATX (PATX + 544) allF tg_atxpre
    (atexit_c.atexit_guard_spec_F_atexit.atx_cellsA segs SY)) in
                       lazymatch t with _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> ?T -> _ => exact T end).
Proof.
  unfold zbundle. intros until lo. intros ST [AX0 (cdt & thr & sec & tm1 & LCH)] MI E0 LO KLO _.
  eapply evtF_mono.
  { apply evt_evtF_allF. eapply ATX; [exact ST| exact AX0| exact LCH| exact MI| exact E0| exact LO| exact KLO]. }
  intros ms' PO. exact PO.
Qed.

Lemma tg_zkatx : forall W m m', munch W m m' -> wmono segs m m' ->
  Forall (fun iv => k5 <= fst iv \/ snd iv <= PATX) W -> tg_atxpre m -> tg_atxpre m'.
Proof.
  intros W m m' MU WM FW [[A1 A2] (cdt & thr & sec & tm1 & LCH)]. ordf.
  split; [split|exists cdt, thr, sec, tm1];
    (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]);
    (eapply tg_disj; [exact FW| | |]); try unfold atexit_c.atexit_guard_spec_F_atexit.PATX; cbn; lia.
Qed.

(* The harness's static buffer lies between the init flag's 16 bytes and the thread block. *)
Hypothesis ORDH : ((PIF + 16 <=? HeapS.h_buf SY) && (HeapS.h_buf SY + 0x40000 <=? HeapS.s____environ SY + 8))%Z = true.
Lemma tg_ordh : PIF + 16 <= HeapS.h_buf SY /\ HeapS.h_buf SY + 0x40000 <= HeapS.s____environ SY + 8.
Proof using ORDH.
  ltac2:(PinC.pin_clear [@ORDH]). apply andb_prop in ORDH. destruct ORDH as [H1 H2]. split; apply Z.leb_le; assumption.
Qed.
Local Ltac ordh := ordf; pose proof tg_ordh as (OH2 & OH3).
Local Notation harness_pres := (driver_c.driver.harness_pres segs SY k2 k5).
Local Notation hbuf_addr := (driver_c.driver.hbuf_addr SY).

(** The same facts from [harness_pres]. *)
Lemma tg_hp_agree : forall LB SP m m', harness_pres LB SP m m' ->
  magree segs (fun a => malloc_c.rmalloc.rclient_addr SY k2 k5 LB SP a /\ ~ hbuf_addr a) m m'.
Proof using . ltac2:(PinC.pin_clear []). intros LB SP m m' H a Ha [Hc Hx]. exact (H a Ha Hc Hx). Qed.
Lemma tg_hp_weaken : forall LB LB' SP SP' m m',
  harness_pres LB SP m m' -> SP <= SP' -> (forall b, In b LB' -> In b LB) -> harness_pres LB' SP' m m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros LB LB' SP SP' m m' H HS HL a Ha Hc Hx. apply H; [exact Ha| | exact Hx].
  destruct Hc as [Hc|[Hc|(b & Hb & Hr)]]; [left; lia| right; left; exact Hc| right; right].
  exists b. split; [apply HL; exact Hb| exact Hr].
Qed.
Lemma tg_hp_rw : forall LB SP m m' A cs,
  harness_pres LB SP m m' -> rw_cells segs m A cs -> rclient_range LB SP A (Z.of_nat (cells_size cs)) ->
  (A + Z.of_nat (cells_size cs) <= HeapS.h_buf SY \/ HeapS.h_buf SY + 0x40000 <= A) -> rw_cells segs m' A cs.
Proof using ORD. ltac2:(PinC.pin_clear [@ORD]).
  intros LB SP m m' A cs HP H HR HX. eapply rw_cells_magree; [exact (tg_hp_agree _ _ _ _ HP)| exact H|].
  intros a Ha. split; [eapply tg_range_addr; [exact HR| exact Ha]| unfold driver_c.driver.hbuf_addr; lia].
Qed.
Lemma tg_hp_bytes : forall LB SP m m' A bs,
  harness_pres LB SP m m' -> bytes_at segs m A bs -> rclient_range LB SP A (Z.of_nat (length bs)) ->
  (A + Z.of_nat (length bs) <= HeapS.h_buf SY \/ HeapS.h_buf SY + 0x40000 <= A) -> bytes_at segs m' A bs.
Proof using ORD. ltac2:(PinC.pin_clear [@ORD]).
  intros LB SP m m' A bs HP H HR HX. eapply bytes_at_magree; [exact (tg_hp_agree _ _ _ _ HP)| exact H|].
  intros a Ha. split; [eapply tg_range_addr; [exact HR| exact Ha]| unfold driver_c.driver.hbuf_addr; lia].
Qed.
Lemma tg_hp_stderr : forall LB SP m m', harness_pres LB SP m m' -> stderr_file0 m -> stderr_file0 m'.
Proof using ALN ORD ORDH rcT. ltac2:(PinC.pin_clear [@ALN; @ORD; @ORDH; @rcT]).
  intros LB SP m m' HP. apply (tg_stderr_agree _ _ _ (tg_hp_agree _ _ _ _ HP)). intros a Ha. ordh.
  unfold driver_c.driver.hbuf_addr. split; [right; left| lia].
  unfold malloc_c.rmalloc.ralloc_static, malloc_c.rmalloc.RLIBC, malloc_c.rmalloc.RCTX, malloc_c_data.rmalloc.RERRNO,
    malloc_c.rmalloc.RSSP_GUARD, malloc_c.rmalloc.RGOT_SSP. lia.
Qed.
Lemma tg_hp_stdout : forall LB SP m m' so, harness_pres LB SP m m' -> stdout_file m so -> stdout_file m' so.
Proof using ALN ORD ORDH rcT. ltac2:(PinC.pin_clear [@ALN; @ORD; @ORDH; @rcT]).
  intros LB SP m m' so HP. apply (tg_stdout_agree _ _ _ _ (tg_hp_agree _ _ _ _ HP)). intros a Ha. ordh.
  unfold driver_c.driver.hbuf_addr. split; [right; left| lia].
  unfold malloc_c.rmalloc.ralloc_static, malloc_c.rmalloc.RLIBC, malloc_c.rmalloc.RCTX, malloc_c_data.rmalloc.RERRNO,
    malloc_c.rmalloc.RSSP_GUARD, malloc_c.rmalloc.RGOT_SSP. lia.
Qed.
Lemma tg_hp_atxA : forall LX SP' m m', harness_pres LX SP' m m' -> atx_cellsA m -> atx_cellsA m'.
Proof using ALN ORD ORDH rcT. ltac2:(PinC.pin_clear [@ALN; @ORD; @ORDH; @rcT]).
  intros LX SP' m m' HP H. apply (tg_atxA_agree _ _ _ (tg_hp_agree _ _ _ _ HP)); [| exact H]. intros a Ha. ordh.
  unfold driver_c.driver.hbuf_addr. split; [| lia]. eapply (tg_range_addr LX SP' PATX 296); [apply tg_client; lia| lia].
Qed.
Lemma tg_hp_pin : forall LX SP' c m m', harness_pres LX SP' m m' ->
  rw_cells segs m (PIF + 4) [C1 c] -> rw_cells segs m' (PIF + 4) [C1 c].
Proof using ALN ORD ORDH rcT. ltac2:(PinC.pin_clear [@ALN; @ORD; @ORDH; @rcT]).
  intros LX SP' c m m' HP H. ordh. eapply tg_hp_rw; [exact HP| exact H| cbn; apply tg_client; lia| cbn; lia].
Qed.
Lemma tg_pdrv_of_hp : forall LB SP m m', harness_pres LB SP m m' -> pdrv_pres LB SP m m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros LB SP m m' H a Ha Hc Hx. apply H; [exact Ha| exact Hc|]. intros Hb. apply Hx.
  unfold driver_c.driver.hbuf_addr in Hb. unfold driver_c.driver.pstdout_ivs. cbn
    [AD_main_C_generalAnd6More.AsanOutputAndExit_general2.ADriver_iface.rin_ivs].
  right; right; right; right; left. exact Hb.
Qed.

Section RUN.
  Variables (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m0 : word -> option byte)
            (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (AB lo : Z).
  Hypothesis INLB : In (p, A, cap) LB.
  Hypothesis FC : Forall (fun c => 0 <= c < 256) content.
  Hypothesis LC : zlength content <= cap.
  Hypothesis CAP : cap <= 2^26.
  Hypothesis L0 : 0 <= L.
  Hypothesis L6 : 6 + L <= zlength content.
  Hypothesis SPAB : bv_unsigned sp <= AB.
  Hypothesis ABB : AB <= 2^47.
  Hypothesis SP16 : bv_unsigned sp mod 16 = 0.
  Hypothesis CEIL : ATOP <= lo.
  Hypothesis LO : lo <= bv_unsigned sp - 16464.

  Local Notation usp := (bv_unsigned sp).
  Local Notation tpv := (Z_to_bv 64 (HeapS.s____environ SY + 208)).
  Local Notation SPF := (Z_to_bv 64 (bv_unsigned sp + -80)).
  Local Notation M2 := (Z_to_bv 64 (-2)).

  Local Abbreviation tg_plen := (P12tM_generalAnd8More.P12tM_general.P12tM.tg_plen L content).
  Definition tg_PAY : Z := A + 6 + L.
  Definition tg_payload : list Z := skipn (Z.to_nat (6 + L)) content.
  Definition tg_cfg : Z := if 0 <? L then znth content 2 else 0.
  Definition tg_calls : Z := 1 + Z.land tg_cfg 3.

  Local Abbreviation tg_LBT := (P12tM_generalAnd8More.P12tM_general.P12tM.tg_LBT LB L content).
  Definition tg_dptr (own : option (bptr * Z)) : Z := match own with None => PIF + 16 | Some (_, D) => D end.
  Definition tg_oreg (own : option (bptr * Z)) : Z := match own with None => 0 | Some (_, D) => D end.
  Definition tg_omodel (own : option (bptr * Z)) : option bptr :=
    match own with None => None | Some (q, _) => Some q end.

  Definition tg_FRAME (m : word -> option byte) : Prop :=
    exists jb : list byte,
      rw_cells segs m (usp + -80) [CB 8 jb; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

  Definition tg_PIN (c : Z) (m : word -> option byte) : Prop := rw_cells segs m (PIF + 4) [C1 (Z_to_bv 8 c)].

  Definition tg_INV0c (c : Z) (own : option (bptr * Z)) (st : PState) (m : word -> option byte) : Prop :=
    tg_FRAME m /\ bytes_at segs m (tg_dptr own) (zbytes tg_payload) /\ stderr_file0 m
    /\ (exists errv : word, rw_cells segs m RERRNO [C4 errv])
    /\ mem_inv segs m /\ stk segs m lo (usp + -80) /\ rauxv_ok m AB
    /\ stdout_file m (ps_so st) /\ pdrv_pres LB usp m0 m
    /\ tg_PIN c m /\ atx_cellsA m.

  Definition tg_RUNST0 (own : option (bptr * Z)) (k : Z) (rcw : word) (b : Z) (st : PState) (ms : machine_state)
      : Prop :=
    exists (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
           (m : word -> option byte),
      ms = MS (mkR x1 SPF gp tpv t0 t1 t2 (Z_to_bv 64 tg_plen) (Z_to_bv 64 (tg_dptr own)) a0 a1 a2 a3 a4 a5 a6 a7
                   (Z_to_bv 64 (tg_oreg own)) rcw (Z_to_bv 64 PIF) (Z_to_bv 64 k) (Z_to_bv 64 b) M2 s8 s9 s10 s11
                   t3 t4 t5 t6)
              F (Z_to_bv 64 (ZA + 184)) fc None m (seg_rom segs)
      /\ frm0 fc /\ RHEAP st (tg_LBT own) m /\ tg_INV0c 0 own st m.

  Definition tg_FREEST (own : option (bptr * Z)) (b : Z) (st : PState) (ms : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x19 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
           (m : word -> option byte),
      ms = MS (mkR (Z_to_bv 64 (ZA + 248)) SPF gp tpv t0 t1 t2 (Z_to_bv 64 tg_plen) (Z_to_bv 64 (tg_dptr own))
                   (Z_to_bv 64 (tg_oreg own)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (tg_oreg own)) x19 (Z_to_bv 64 PIF)
                   (Z_to_bv 64 0) (Z_to_bv 64 b) M2 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (HeapS.s_free SY)) fc None m (seg_rom segs)
      /\ frm0 fc /\ RHEAP st (tg_LBT own) m /\ tg_INV0c 0 own st m.

  Definition tg_NEXT (own : option (bptr * Z)) (k b : Z) (st : PState) (ms : machine_state) : Prop :=
    0 <= b <= 1 /\ (if k =? 1 then tg_FREEST own b st ms else exists rcw, tg_RUNST0 own (k - 1) rcw b st ms).

  (* The Proof using lines of tg_facts and tg_block_facts fix which section variables each closed statement takes;
     without them that depends on the facts that lia picks. *)
  Lemma tg_facts : 0 <= tg_plen /\ tg_plen < 2^26 /\ zlength tg_payload = tg_plen /\ 0 <= tg_cfg < 256
    /\ 1 <= tg_calls <= 4 /\ tg_PAY = A + 6 + L.
  Proof using CAP FC L0 L6 LC SY sp.
    unfold tg_calls, tg_cfg, tg_plen, tg_payload, tg_PAY. unfold zlength in *. rewrite length_skipn.
    assert (CF : 0 <= (if 0 <? L then znth content 2 else 0) < 256).
    { destruct (0 <? L); [|lia]. unfold znth. destruct (Z.ltb_spec 2 0); [lia|].
      assert (LT : (Z.to_nat 2 < length content)%nat) by lia.
      pose proof (proj1 (Forall_forall _ _) FC _ (nth_In content 0 LT)) as X. cbn beta in X. lia. }
    pose proof (land3_range (if 0 <? L then znth content 2 else 0) ltac:(lia)).
    repeat split; lia.
  Qed.

  Lemma tg_block_facts : forall st own m, RHEAP st (tg_LBT own) m ->
    0 < A /\ A + cap <= ATOP /\ (A + cap <= 0x10000 \/ k5 <= A)
    /\ match own with None => True
       | Some (_, D) => 0 < D /\ D mod 16 = 0 /\ D + tg_plen <= ATOP /\ (D + tg_plen <= 0x10000 \/ k5 <= D) end.
  Proof using CAP FC INLB KBR L0 L6 LC sp.
    intros st own m P.
    assert (HB : In (p, A, cap) (tg_LBT own)) by (destruct own as [[q D]|]; [right|]; exact INLB).
    pose proof (KBR _ _ _ _ P HB) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    split; [lia|]. split; [lia|]. split; [lia|].
    destruct own as [[q D]|]; [| exact I].
    pose proof (KBR _ _ _ _ P ltac:(left; reflexivity)) as (C1 & C2 & C3 & C4 & C5). cbn in C1, C2, C3, C4, C5.
    pose proof tg_facts. lia.
  Qed.

  Lemma tg_pdrv_of_munch : forall m m' W,
    munch W m m' -> wmono segs m m' ->
    Forall (fun iv => (snd iv <= usp /\ ATOP <= fst iv)
                      \/ (forall a, fst iv <= a < snd iv ->
                        AD_main_C_generalAnd6More.AsanOutputAndExit_general2.ADriver_iface.rin_ivs
                        (driver_c.driver.pstdout_ivs SY) a))
      W ->
    (forall b, In b LB -> blk_addr b + blk_size b <= ATOP) ->
    pdrv_pres LB usp m m'.
  Proof.
    intros m m' W MU WM HW HLB a Ha Hc Hx.
    destruct (magree_of_munch segs _ _ _ MU WM a Ha) as [E V]; [| split; [exact E| exact V]].
    clear MU WM. induction W as [|iv W IH]; cbn; [exact I|].
    inversion HW as [|iv' W' Hiv HW']; subst. destruct iv as [lo' hi']. cbn [fst snd] in Hiv.
    split; [| apply IH; exact HW'].
    destruct Hiv as [[H1 H2]|Hin].
    - pose proof tg_ord as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O13 & _). pose proof ATOP_lo.
      destruct Hc as [Hc|[Hc|(b & Hb & Hr)]].
      + lia.
      + lia.
      + pose proof (HLB b Hb). lia.
    - intros Hr. apply Hx. apply Hin. exact Hr.
  Qed.

  Lemma tg_LB_below : forall st own m, RHEAP st (tg_LBT own) m -> forall b, In b LB -> blk_addr b + blk_size b <= ATOP.
  Proof.
    intros st own m P b Hb.
    assert (HB : In b (tg_LBT own)) by (destruct own as [[q D]|]; [right|]; exact Hb).
    pose proof (KBR _ _ _ _ P HB) as (_ & _ & _ & B4 & _). exact B4.
  Qed.

  Lemma tg_INV0_after_heap : forall c own own' st st' LX SP' m m' (errv' : word),
    tg_INV0c c own st m ->
    harness_pres LX SP' m m' -> SP' <= usp + -80 -> (forall b, In b LB -> In b LX) ->
    bytes_at segs m' (tg_dptr own') (zbytes tg_payload) -> ps_so st' = ps_so st ->
    rw_cells segs m' RERRNO [C4 errv'] -> mem_inv segs m' -> stk segs m' lo (usp + -80) -> rauxv_ok m' AB ->
    tg_INV0c c own' st' m'.
  Proof.
    intros c own own' st st' LX SP' m m' errv' (FR & PB & SE & _ & _ & _ & _ & SO & DP0 & PN & AXA) HP HS HL PB' ESO
      ERR' MI' ST' AUX'.
    assert (HPW : harness_pres LB (usp + -80) m m') by (eapply tg_hp_weaken; [exact HP| exact HS| exact HL]).
    ordh.
    split. { destruct FR as [jb FR]. exists jb. eapply tg_hp_rw; [exact HPW| exact FR| left; cbn; lia| cbn; lia]. }
    split; [exact PB'|].
    split; [eapply tg_hp_stderr; [exact HPW| exact SE]|].
    split; [exists errv'; exact ERR'|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact AUX'|]. split.
    { rewrite ESO. eapply tg_hp_stdout; [exact HPW| exact SO]. }
    split. { eapply tg_pdrv_trans; [exact DP0|]. apply tg_pdrv_of_hp.
             eapply tg_hp_weaken; [exact HP| lia| exact HL]. }
    split; [eapply tg_hp_pin; [exact HPW| exact PN]| eapply tg_hp_atxA; [exact HPW| exact AXA]].
  Qed.

  (** The in-callback flag written (TRw's tr_fuzz and tr_emit): the invariant and the heap stay. *)
  Lemma tg_INV_after_incb : forall c c' own st m m',
    tg_INV0c c own st m -> RHEAP st (tg_LBT own) m ->
    munch [(PIF + 4, PIF + 5)] m m' -> wmono segs m m' -> mem_inv segs m' ->
    tg_PIN c' m' ->
    tg_INV0c c' own st m' /\ RHEAP st (tg_LBT own) m'.
  Proof.
    intros c c' own st m m' (FR & PB & SE & [errv ERR] & MI & ST & AUX & SO & DP & PN & AXA) P MU0 WM0 MI' PN'.
    pose proof tg_facts as (PL0 & PLM & PLEN & CFG & CALLS & EPAY).
    ordh. pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR.
    change (2 ^ Z.of_N 64) with (2^64) in SPR.
    pose proof (tg_block_facts _ _ _ P) as (BA1 & BA2 & BA3 & BOWN).
    pose proof (magree_of_munch segs _ _ _ MU0 WM0) as AG0.
    assert (OUT0 : forall a, ~ (PIF + 4 <= a < PIF + 5) -> (fun a0 : Z => outside [(PIF + 4, PIF + 5)] a0) a)
      by (intros a Ha; cbn; lia).
    split.
    2:{ eapply KFR; [exact P| exact MU0| exact WM0|]. constructor; [| constructor].
        apply KWS. cbn [fst snd]. lia. }
    split. { destruct FR as [jb FR]. exists jb. eapply rw_cells_magree; [exact AG0| exact FR|].
             intros a Ha; apply OUT0; cbn in Ha; lia. }
    split. { eapply bytes_at_magree; [exact AG0| exact PB|]. intros a Ha. apply OUT0. rewrite zbytes_length in Ha.
             unfold zlength in PLEN. destruct own as [[q D]|]; cbn [tg_dptr] in Ha, BOWN |- *; lia. }
    split. { eapply (tg_stderr_agree _ _ _ AG0); [| exact SE]. intros a Ha. apply OUT0. lia. }
    split. { exists errv. eapply rw_cells_magree; [exact AG0| exact ERR| intros a Ha; apply OUT0; cbn in Ha; lia]. }
    split; [exact MI'|]. split.
    { eapply stk_transport_disjoint; [exact ST| exact MU0| exact WM0|]. cbn. split; [lia| exact I]. }
    split. { eapply KAUX; [exact AUX| exact MU0| exact WM0|]. constructor; [cbn [fst snd]; lia| constructor]. }
    split. { eapply (tg_stdout_agree _ _ _ _ AG0); [| exact SO]. intros a Ha. apply OUT0. lia. }
    split. { eapply tg_pdrv_trans; [exact DP|]. eapply tg_pdrv_of_munch; [exact MU0| exact WM0| |
               apply (tg_LB_below st own m P)].
             constructor; [right| constructor]. intros a Ha. cbn [fst snd] in Ha.
             unfold driver_c.driver.pstdout_ivs, driver_c.driver.PINIT_FLAG. cbn
               [AD_main_C_generalAnd6More.AsanOutputAndExit_general2.ADriver_iface.rin_ivs].
             right; right; left. lia. }
    split; [exact PN'|].
    eapply (tg_atxA_agree _ _ _ AG0); [| exact AXA]. intros a Ha. apply OUT0. lia.
  Qed.

  Lemma tg_call_body : forall own k (rcw : word) b st ms {B} (K : Z -> RSimAnd8More.CMonad.MC PState B)
      (Q : B -> PState -> machine_state -> Prop),
    1 <= k <= 4 -> 0 <= b <= 1 -> match own with None => tg_plen = 0 | Some _ => True end ->
    tg_RUNST0 own k rcw b st ms ->
    (forall rc' st' ms', tg_NEXT own k (bad_upd b rc') st' ms' -> RSimAnd8More.CMonad.implMC segs (K rc') st' Q ms') ->
    RSimAnd8More.CMonad.implMC segs (RSimAnd8More.CMonad.cmbind (CRSimAnd7More.ProgC.fuzz_oneC tg_payload)
      (fun rc' => RSimAnd8More.CMonad.cmbind (RSimAnd8More.CMonad.clift (io_emit Prog.io rc')) (fun _ => K rc'))) st Q
        ms.
  Proof.
    intros own k rcw b st ms B K Q HK HB OWNZ R HKONT.
    destruct R as (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & m & -> & FRM
                   & P & IV).
    pose proof IV as (_ & _ & _ & _ & MI & ST & _ & _ & _ & PN & _).
    pose proof tg_facts as (PL0 & PLM & PLEN & CFG & CALLS & EPAY).
    ordh. pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR.
    change (2 ^ Z.of_N 64) with (2^64) in SPR.
    pose proof (tg_block_facts _ _ _ P) as (BA1 & BA2 & BA3 & BOWN).
    pose proof (proj1 CODE) as (_ & _ & ZAE & _).
    pose proof (proj1 (Z.eqb_eq _ _) ALN) as AL16.
    apply tg_implMC_evtF.
    eapply (trB tr_fuzz); [exact PN| exact MI|].
    intros mA MU0 WM0 MIA PNA. apply evtF_done.
    destruct (tg_INV_after_incb 0 1 own st m mA IV P MU0 WM0 MIA PNA) as [IVA PA].
    clear MU0 WM0 IV P PN. try clear MI.
    pose proof IVA as (FR & PB & SE & [errv ERR] & _ & STA & AUX & SO & DP & _ & AXA).
    eapply RSimAnd8More.CMonad.implMC_bind.
    { eapply FUZZ with (lo := lo) (AB := AB) (LB := tg_LBT own) (D := tg_dptr own) (payload := tg_payload)
        (errv := errv); rewrite ?(unsigned_lit (usp + -80)) by lia.
      - exact PA.
      - exact PB.
      - unfold tg_payload. apply tg_skipn. exact FC.
      - destruct own as [[q D]|]; cbn [tg_dptr tg_LBT] in BOWN, OWNZ |- *.
        + right; right. exists (q, D, tg_plen). split; [left; reflexivity|]. cbn. lia.
        + rewrite PLEN, OWNZ. apply tg_client_pif.
      - destruct own as [[q D]|]; cbn [tg_dptr] in BOWN, OWNZ |- *; [lia|].
        rewrite Z.add_mod by lia. rewrite AL16. reflexivity.
      - destruct own as [[q D]|]; cbn [tg_dptr] in BOWN, OWNZ |- *; lia.
      - destruct own as [[q D]|]; cbn [tg_dptr] in BOWN, OWNZ |- *; [lia| rewrite PLEN, OWNZ; lia].
      - lia.
      - exact I.
      - exact SE.
      - exact AUX.
      - lia.
      - exact STA.
      - exact CEIL.
      - unfold driver_c_generalAnd3More.driver_c_general.driver.HARNESS_STACK. lia.
      - rewrite tg_errno. exact ERR.
      - exact MIA.
      - exact FRM.
      - reflexivity.
      - clear -SP16 SPR. Z.div_mod_to_equations. lia.
      - reflexivity.
      - rewrite PLEN. reflexivity.
      - rewrite unsigned_lit by lia. Z.div_mod_to_equations. lia.
      - lia.
      - rewrite PLEN. destruct own as [[q D]|]; cbn [tg_dptr tg_LBT] in OWNZ |- *;
          [right; exists (q, D, tg_plen); split; [left; reflexivity| cbn; lia]| left; split; [exact OWNZ| reflexivity]].
            }
    cbv beta. intros r st1 ms1 PO.
    destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & m1 & errv1
                    & -> & RR & MI1 & FRM1 & ST1 & ERR1 & AUX1 & HPR & P1 & SOE).
    rewrite ?(unsigned_lit (usp + -80)) in ST1 by lia. rewrite ?(unsigned_lit (usp + -80)) in HPR by lia.
    rewrite tg_errno in ERR1.
    assert (IV1 : tg_INV0c 1 own st1 m1).
    { eapply (tg_INV0_after_heap 1 own own st st1 (tg_LBT own) (usp + -80)); [exact IVA| exact HPR| lia|
        intros bb Hb; destruct own as [[q D]|]; [right|]; exact Hb| | exact SOE| exact ERR1| exact MI1| exact ST1|
        exact AUX1].
      eapply tg_hp_bytes; [exact HPR| exact PB| | rewrite zbytes_length; unfold zlength in PLEN;
        destruct own as [[q D]|]; cbn [tg_dptr] in BOWN, OWNZ |- *; lia].
      destruct own as [[q D]|]; cbn [tg_dptr tg_LBT] in BOWN, OWNZ |- *.
      - right; right. exists (q, D, tg_plen). split; [left; reflexivity|]. cbn. rewrite zbytes_length.
        unfold zlength in PLEN. lia.
      - rewrite zbytes_length. unfold zlength in PLEN. rewrite OWNZ in PLEN. rewrite PLEN. apply tg_client_pif. }
    clear HPR IVA PA FR PB SE ERR AUX SO DP AXA STA.
    pose proof IV1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & PN1 & _).
    apply tg_implMC_evtF.
    eapply (trB tr_emit); [exact PN1| exact MI1|].
    intros mB MU1 WM1 MIB PNB. apply evtF_done.
    destruct (tg_INV_after_incb 1 0 own st1 m1 mB IV1 P1 MU1 WM1 MIB PNB) as [IVB PB1].
    clear MU1 WM1 IV1 P1 PN1. try clear MI1.
    pose proof IVB as (FR & PB & SE & [errv' ERR] & _ & STB & AUX & SO & DP & PNB' & AXB).
    eapply RSimAnd8More.CMonad.implMC_bind.
    { apply RSimAnd8More.CMonad.implMC_lift. eapply implM_keeps with (f := ps_heap); [| apply s_emit_heap].
      unfold io_emit, Prog.io, io_S.
      eapply EMIT with (lo := lo) (canary := CAN) (v := r);
        rewrite ?(unsigned_lit (usp + -80)) by lia.
      - intros; reflexivity.
      - intros; reflexivity.
      - exact FWXO.
      - exact SO.
      - lia.
      - apply tg_wz_mod32.
      - exact STB.
      - unfold emit_printf_c.emit_printf.EMIT_DEPTH. lia.
      - unfold emit_printf_c.emit_printf.GLOBALS_TOP. lia.
      - lia.
      - apply (KSSP _ _ _ PB1).
      - exact MIB.
      - exact FRM1. }
    cbv beta. intros [] st2 ms2 [PO EH].
    destruct PO as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 & -> & MUc
                    & WMc & MI2 & FRM2 & FEQ & ST2 & SO2 & SSP2).
    rewrite ?(unsigned_lit (usp + -80)) in MUc by lia. rewrite ?(unsigned_lit (usp + -80)) in ST2 by lia.
    pose proof (magree_of_munch segs _ _ _ MUc WMc) as AG.
    assert (OUT : forall a, (usp + -80 <= a \/ (a < lo /\ (a < HeapS.s___stdout_FILE SY
                              \/ (HeapS.s___stdout_FILE SY + 232 <= a < HeapS.s_ofl_lock SY + 32)
                              \/ HeapS.s_ofl_lock SY + 32 + 1024 <= a)))
                            -> (fun a0 : Z => outside [(lo, usp + -80); (HeapS.s___stdout_FILE SY,
                                  HeapS.s___stdout_FILE SY + 232); (HeapS.s_ofl_lock SY + 32,
                                  HeapS.s_ofl_lock SY + 32 + 1024)] a0) a).
    { intros a Ha. cbn. lia. }
    assert (P2 : RHEAP st2 (tg_LBT own) m2).
    { eapply tg_heap_ext with (s := st1); cycle 1.
      - unfold ps_heap in EH. congruence.
      - unfold ps_heap in EH. congruence.
      - eapply KFR; [exact PB1| exact MUc| exact WMc|].
        constructor; [apply KWA; cbn [fst snd]; lia|].
        constructor; [apply KWS; cbn [fst snd]; lia|].
        constructor; [apply KWS; cbn [fst snd]; lia| constructor]. }
    assert (IV2 : tg_INV0c 0 own st2 m2).
    { split. { destruct FR as [jb FR]. exists jb. eapply rw_cells_magree; [exact AG| exact FR|].
               intros a Ha; apply OUT; cbn in Ha; lia. }
      split. { eapply bytes_at_magree; [exact AG| exact PB|]. intros a Ha. apply OUT. rewrite zbytes_length in Ha.
               unfold zlength in PLEN. destruct own as [[q D]|]; cbn [tg_dptr] in Ha, BOWN, OWNZ |- *;
               [| rewrite OWNZ in PLEN]; lia. }
      split. { eapply (tg_stderr_agree _ _ _ AG); [| exact SE]. intros a Ha. apply OUT. lia. }
      split. { exists errv'. eapply rw_cells_magree; [exact AG| exact ERR| intros a Ha; apply OUT; cbn in Ha; lia]. }
      split; [exact MI2|]. split; [exact ST2|].
      split. { eapply KAUX; [exact AUX| exact MUc| exact WMc|].
               constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia|].
               constructor; [cbn [fst snd]; lia| constructor]. }
      split; [exact SO2|].
      split. { eapply tg_pdrv_trans; [exact DP|]. eapply tg_pdrv_of_munch; [exact MUc| exact WMc| |
                 apply (tg_LB_below _ _ _ PB1)].
               unfold driver_c.driver.pstdout_ivs. constructor; [left; cbn [fst snd]; lia|].
               constructor; [right; intros a Ha; cbn [fst snd] in Ha; cbn
                 [AD_main_C_generalAnd6More.AsanOutputAndExit_general2.ADriver_iface.rin_ivs]; left; lia|].
               constructor; [right; intros a Ha; cbn [fst snd] in Ha; cbn
                 [AD_main_C_generalAnd6More.AsanOutputAndExit_general2.ADriver_iface.rin_ivs]; right; left; lia|
                 constructor]. }
      split. { unfold tg_PIN in *. eapply rw_cells_magree; [exact AG| exact PNB'| intros a Ha; apply OUT; cbn in Ha;
        lia]. }
      eapply (tg_atxA_agree _ _ _ AG); [| exact AXB]. intros a Ha. apply OUT. lia. }
    clear AG OUT MUc WMc.
    apply tg_implMC_evtF.
    eapply (trA tr_loop) with (r := r) (k := k) (b := b); [exact RR| exact HK| exact HB| |].
    - intros KN x19. apply evtF_done. apply HKONT. split; [apply bad_upd_01; exact HB|].
      replace (k =? 1) with false by (symmetry; apply Z.eqb_neq; exact KN).
      exists x19. unfold tg_RUNST0. do 16 eexists. exists F2, fc2, m2.
      split; [cbv delta [mkR]; unfold bad_upd; reflexivity|]. split; [exact FRM2|]. split; [exact P2| exact IV2].
    - intros KN x19. apply evtF_done. apply HKONT. split; [apply bad_upd_01; exact HB|].
      replace (k =? 1) with true by (symmetry; apply Z.eqb_eq; exact KN).
      unfold tg_FREEST. do 15 eexists. exists F2, fc2, m2.
      split; [cbv delta [mkR]; unfold bad_upd; reflexivity|]. split; [exact FRM2|]. split; [exact P2| exact IV2].
  Qed.

  Lemma tg_calls_loop : forall (n : nat) own b (rcw : word) st ms,
    (1 <= n <= 4)%nat -> 0 <= b <= 1 -> match own with None => tg_plen = 0 | Some _ => True end ->
    tg_RUNST0 own (Z.of_nat n) rcw b st ms ->
    RSimAnd8More.CMonad.implMC segs (CRSimAnd7More.AdapterC.run_calls CRSimAnd7More.ProgC.fuzz_oneC (io_emit Prog.io) n
      tg_payload b) st
      (fun b' st' ms' => 0 <= b' <= 1 /\ tg_FREEST own b' st' ms') ms.
  Proof.
    induction n as [|n IH]; intros own b rcw st ms HN HB OWNZ R; [lia|].
    cbn [CRSimAnd7More.AdapterC.run_calls].
    eapply (tg_call_body own (Z.of_nat (S n)) rcw b st ms
              (fun rc' => CRSimAnd7More.AdapterC.run_calls CRSimAnd7More.ProgC.fuzz_oneC (io_emit Prog.io) n tg_payload
                (bad_upd b rc')));
      [lia| exact HB| exact OWNZ| exact R|].
    intros rc' st' ms' [HB' R']. destruct n as [|n'].
    - cbn [CRSimAnd7More.AdapterC.run_calls]. replace (Z.of_nat 1 =? 1) with true in R' by reflexivity. apply
      RSimAnd8More.CMonad.implMC_ret. apply
      evt_done.
      split; [exact HB'| exact R'].
    - replace (Z.of_nat (S (S n')) =? 1) with false in R' by (symmetry; apply Z.eqb_neq; lia).
      destruct R' as [rcw' R'].
      apply (IH own (bad_upd b rc') rcw'); [lia| exact HB'| exact OWNZ|].
      replace (Z.of_nat (S n')) with (Z.of_nat (S (S n')) - 1) by lia. exact R'.
  Qed.

  Definition tg_retv (b : Z) : Z := if b =? 0 then 0 else 78.

  Local Notation POST s := (driver_c.driver.ptarget_run_post segs SY k1 k2 k3 k4 k5 ra sp gp tpv s0 s1 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 s LB AB lo m0).

  Lemma tg_ret : forall (Q : machine_state -> Prop) x1 t0 t1 t2 y8 y9 a0 a1 a2 a3 a4 a5 a6 a7 y18 y19 y20 y21 y23 t3 t4
      t5 t6 F fc m jb b,
    rw_cells segs m (usp + -80) [CB 8 jb; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk segs m lo (usp + -80) -> 0 <= b <= 1 ->
    (stk segs m lo usp ->
     Q (MS (mkR ra sp gp tpv t0 t1 t2 s0 s1 (Z_to_bv 64 (tg_retv b)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom segs))) ->
    evt segs Q (MS (mkR x1 SPF gp tpv t0 t1 t2 y8 y9 a0 a1 a2 a3 a4 a5 a6 a7 y18 y19 y20 y21 (Z_to_bv 64 b) y23 s8 s9
                        s10 s11 t3 t4 t5 t6) F (ret_pc (Z_to_bv 64 (ZA + 248))) fc None m (seg_rom segs)).
  Proof.
    intros until b. intros FR ST RB K. ordh.
    apply (evtF_evt segs allF).
    eapply (trA tr_ret) with (lo := lo) (b := b); [exact FR| exact ST| lia| lia| exact RB|
      apply rng_allF; pose proof (bv_unsigned_in_range 64 sp) as SPR; unfold bv_modulus in SPR; cbn in SPR; lia|].
    intros ST'. apply evtF_done. apply K. exact ST'.
  Qed.

  Lemma tg_post_of : forall s r st m' (errv' : word) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc,
    0 <= r <= 78 -> mem_inv segs m' -> frm0 fc -> stk segs m' lo usp -> rw_cells segs m' RERRNO [C4 errv'] ->
    rauxv_ok m' AB -> pdrv_pres LB usp m0 m' -> RHEAP st LB m' -> stdout_file m' (ps_so st) -> atx_cellsA m' ->
    tg_PIN 0 m' ->
    POST s r st (MS (mkR ra sp gp tpv t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
      s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom segs)).
  Proof.
    intros until fc. intros RB MI FRM ST ERR AUX DP P SO AXA PN. ordh.
    unfold driver_c.driver.ptarget_run_post. do 16 eexists. exists m', errv'.
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact RB|]. split; [exact MI|]. split; [exact FRM|]. split; [exact ST|].
    split; [rewrite tg_errno; exact ERR|].
    split; [exact AUX|]. split; [exact DP|]. split; [exact P|]. split; [exact SO|].
    split; [exact AXA|]. unfold driver_c.driver.PAEF_INCB. rewrite <- O5. exact PN.
  Qed.

  Lemma tg_run_tail : forall own b st ms,
    0 <= b <= 1 -> tg_FREEST own b st ms ->
    RSimAnd8More.CMonad.implMC segs (RSimAnd8More.CMonad.cmbind (RSimAnd8More.CMonad.clift (match tg_omodel own with
      Some q => raw_free q | None => mret tt
      end))
                          (fun _ => RSimAnd8More.CMonad.cmret (tg_retv b))) st
          (POST st) ms.
  Proof.
    intros own b st ms HB R.
    destruct R as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x19 & t3 & t4 & t5 & t6 & F & fc & m & -> & FRM
                   & P & IV).
    pose proof IV as (FR & PB & SE & [errv ERR] & MI & ST & AUX & SO & DP & PN & AXA).
    pose proof tg_facts as (PL0 & PLM & PLEN & CFG & CALLS & EPAY).
    ordh. pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR.
    change (2 ^ Z.of_N 64) with (2^64) in SPR.
    pose proof (tg_block_facts _ _ _ P) as (BA1 & BA2 & BA3 & BOWN).
    destruct FR as [jb FR].
    assert (ESP : bv_unsigned (Z_to_bv 64 (usp + -80)) = usp + -80) by (apply unsigned_lit; lia).
    eapply RSimAnd8More.CMonad.implMC_bind with (Q1 := fun _ st' ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6'
      a7' t3' t4'
      t5' t6'
        : word) (m' : word -> option byte) (errv' : word),
        ms' = MS (mkR (Z_to_bv 64 (ZA + 248)) SPF gp tpv t0' t1' t2' (Z_to_bv 64 tg_plen) (Z_to_bv 64 (tg_dptr own))
                      a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (tg_oreg own)) x19 (Z_to_bv 64 PIF) (Z_to_bv 64 0)
                      (Z_to_bv 64 b) M2 s8 s9 s10 s11 t3' t4' t5' t6')
                 F (ret_pc (Z_to_bv 64 (ZA + 248))) fc None m' (seg_rom segs)
        /\ RHEAP st' LB m'
        /\ rw_cells segs m' (usp + -80) [CB 8 jb; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
        /\ rw_cells segs m' RERRNO [C4 errv'] /\ mem_inv segs m' /\ stk segs m' lo (usp + -80) /\ rauxv_ok m' AB
        /\ stdout_file m' (ps_so st') /\ pdrv_pres LB usp m0 m' /\ tg_PIN 0 m' /\ atx_cellsA m').
    { apply RSimAnd8More.CMonad.implMC_lift. destruct own as [[q D]|]; cbn [tg_omodel tg_oreg tg_dptr tg_LBT] in *.
      - eapply implM_mono.
        { eapply FREE with (lo := lo) (B := AB) (p := q) (A := D) (n := tg_plen) (errv := errv); rewrite ?ESP;
            [exact P| left; reflexivity| exact AUX| lia| exact ST| exact CEIL| lia| rewrite tg_errno; exact ERR|
             exact MI| reflexivity| reflexivity]. }
        cbv beta. intros [] st' ms' PO.
        destruct PO as (w0 & w1 & w2 & rb0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MI3 & ST3
                        & ERR3 & AUX3 & HPR3 & FAE3 & SOE3 & HEAP3).
        rewrite ?ESP in ST3, HPR3.
        rewrite tg_errno in ERR3.
        pose proof (KND _ _ _ P) as ND.
        rewrite (KLR (q, D, tg_plen) LB ND) in HPR3, HEAP3.
        do 15 eexists. exists m3, errv.
        split; [cbv delta [mkR]; reflexivity|]. split; [exact HEAP3|].
        split; [eapply tg_pres_rw; [exact HPR3| exact FR| left; cbn; lia]|].
        split; [exact ERR3|].
        split; [exact MI3|]. split; [exact ST3|]. split; [exact AUX3|].
        split; [rewrite SOE3; eapply tg_stdout_pres; [exact HPR3| exact SO]|].
        split; [eapply tg_pdrv_trans; [exact DP|]; apply tg_pdrv_of_heap;
                eapply tg_pres_weaken; [exact HPR3| lia| intros bb Hb; exact Hb]|].
        split; [eapply tg_pin_pres; [exact HPR3| exact PN]| eapply tg_atxA_pres; [exact HPR3| exact AXA]].
      - apply implM_ret. eapply evt_mono; [apply FNULL; reflexivity|].
        cbv beta. intros ms' ->.
        do 15 eexists. exists m, errv.
        split; [cbv delta [mkR]; reflexivity|]. split; [exact P|]. split; [exact FR|]. split; [exact ERR|]. split;
          [exact MI|].
        split; [exact ST|]. split; [exact AUX|].
        split; [exact SO|]. split; [exact DP|]. split; [exact PN| exact AXA]. }
    cbv beta. intros [] st' ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                                 & m' & errv' & -> & P' & FR' & ERR' & MI' & ST' & AUX' & SO' & DP' & PN' & AXA').
    apply RSimAnd8More.CMonad.implMC_ret.
    eapply tg_ret; [exact FR'| exact ST'| exact HB|].
    intros ST2. eapply tg_post_of; try eassumption. unfold tg_retv; destruct (b =? 0); lia.
  Qed.

  Definition tg_PRE1 (s : PState) (m : word -> option byte) : Prop :=
    RHEAP s LB m /\ tg_FRAME m /\ bytes_at segs m A (zbytes content) /\ stderr_file0 m
    /\ (exists errv : word, rw_cells segs m RERRNO [C4 errv]) /\ mem_inv segs m /\ stk segs m lo (usp + -80)
    /\ rauxv_ok m AB /\ stdout_file m (ps_so s) /\ pdrv_pres LB usp m0 m
    /\ tg_PIN 0 m /\ atx_cellsA m.

  Lemma tg_empty : forall s x1 t0 t1 t2 x10 a1 a2 a3 a4 a5 a6 a7 x19 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32)
      (m : word -> option byte),
    tg_plen = 0 -> frm0 fc -> tg_PRE1 s m ->
    RSimAnd8More.CMonad.implMC segs (CRSimAnd7More.ProgC.runC tg_cfg tg_payload) s (POST s)
      (MS (mkR x1 SPF gp tpv t0 t1 t2 (Z_to_bv 64 tg_plen) (Z_to_bv 64 (PIF + 16)) x10 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 0) x19 (Z_to_bv 64 PIF) (Z_to_bv 64 tg_calls) (Z_to_bv 64 0) M2 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (ZA + 184)) fc None m (seg_rom segs)).
  Proof.
    intros until m. intros PZ FRM (P & FR & CT & SE & [errv ERR] & MI & ST & AUX & SO & DP & PN & AXA).
    pose proof tg_facts as (PL0 & PLM & PLEN & CFG & CALLS & EPAY).
    unfold CRSimAnd7More.ProgC.runC, CRSimAnd7More.AdapterC.target_run, CRSimAnd7More.AdapterC.payload_copy. rewrite
      PLEN. replace (tg_plen =? 0) with true
      by (symmetry; apply Z.eqb_eq; exact PZ).
    change (1 + Z.land tg_cfg 3) with tg_calls.
    apply tg_liftret. cbv beta iota.
    eapply RSimAnd8More.CMonad.implMC_bind.
    { eapply (tg_calls_loop (Z.to_nat tg_calls) None 0 x19); [lia| lia| exact PZ|].
      unfold tg_RUNST0. do 16 eexists. exists F, fc, m. rewrite Z2Nat.id by lia.
      split; [cbn [tg_dptr tg_oreg]; cbv delta [mkR]; reflexivity|].
      split; [exact FRM|]. split; [exact P|].
      split; [exact FR|].
      assert (PE : tg_payload = []). { unfold tg_payload. apply skipn_all2. unfold tg_plen, zlength in PZ. lia. }
      ordh.
      split; [cbn [tg_dptr]; rewrite PE; cbn [zbytes map]; apply bytes_at_nil; lia|].
      split; [exact SE|]. split; [exists errv; exact ERR|]. split; [exact MI|]. split; [exact ST|].
      split; [exact AUX|]. split; [exact SO|].
      split; [exact DP|]. split; [exact PN| exact AXA]. }
    cbv beta. intros b st' ms' [HB R]. apply (tg_run_tail None b st' ms' HB R).
  Qed.

  Lemma tg_pdrv_of_newblock : forall st q D n m m',
    RHEAP st ((q, D, n) :: LB) m -> munch [(lo, usp + -80); (D, D + n)] m m' -> wmono segs m m' ->
    pdrv_pres LB usp m m'.
  Proof.
    intros st q D n m m' P MU WM a Ha Hc Hx.
    destruct (magree_of_munch segs _ _ _ MU WM a Ha) as [E V]; [| split; [exact E| exact V]].
    pose proof (KBR _ _ _ (q, D, n) P ltac:(left; reflexivity)) as (B1 & B2 & B3 & B4 & B5).
    cbn in B1, B2, B3, B4, B5. ordh.
    assert (HLB : forall b, In b LB -> blk_addr b + blk_size b <= ATOP).
    { intros b Hb. pose proof (KBR _ _ _ b P (or_intror Hb)) as (_ & _ & _ & X & _). exact X. }
    cbn. split; [| split; [| exact I]].
    { destruct Hc as [Hc|[Hc|(b & Hb & Hr)]]; [lia| lia| pose proof (HLB b Hb); lia]. }
    destruct Hc as [Hc|[Hc|(b & Hb & Hr)]]; [lia| lia|].
    pose proof (KND _ _ _ P) as ND.
    pose proof (KDJ _ _ _ (q, D, n) b P ltac:(left; reflexivity) ltac:(right; exact Hb)) as DJ.
    cbn [blk_id blk_addr blk_size fst snd] in DJ.
    assert (NE : q <> blk_id b).
    { cbn [map blk_id fst] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _]. intros E'. apply NI. rewrite E'.
      apply in_map. exact Hb. }
    specialize (DJ NE). destruct b as [[bi ba] bs]. cbn [blk_addr blk_size blk_id fst snd] in DJ, Hr. lia.
  Qed.

  Lemma tg_copy : forall s t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32)
      (m : word -> option byte),
    tg_plen <> 0 -> frm0 fc -> tg_PRE1 s m ->
    RSimAnd8More.CMonad.implMC segs (CRSimAnd7More.ProgC.runC tg_cfg tg_payload) s (POST s)
      (MS (mkR (Z_to_bv 64 (ZA + 100)) SPF gp tpv t0 t1 t2 (Z_to_bv 64 tg_plen) (Z_to_bv 64 tg_PAY)
               (Z_to_bv 64 tg_plen) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 L) (Z_to_bv 64 (A + 2)) (Z_to_bv 64 PIF)
               (Z_to_bv 64 tg_calls) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (HeapS.s_malloc SY)) fc None m (seg_rom segs)).
  Proof.
    intros until m. intros PZ FRM (P & FR & CT & SE & [errv ERR] & MI & ST & AUX & SO & DP & PN & AXA).
    pose proof tg_facts as (PL0 & PLM & PLEN & CFG & CALLS & EPAY).
    ordh. pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR.
    change (2 ^ Z.of_N 64) with (2^64) in SPR.
    pose proof (tg_block_facts s None m P) as (BA1 & BA2 & BA3 & _).
    pose proof (bytes_at_bound _ _ _ _ CT) as CTB. rewrite zbytes_length in CTB.
    assert (PLEN' : Z.of_nat (length tg_payload) = tg_plen) by (unfold zlength in PLEN; exact PLEN).
    unfold zlength in LC, L6.
    assert (EPL : tg_plen = Z.of_nat (length content) - 6 - L) by reflexivity.
    unfold CRSimAnd7More.ProgC.runC, CRSimAnd7More.AdapterC.target_run, CRSimAnd7More.AdapterC.payload_copy. rewrite
      !PLEN.
    replace (tg_plen =? 0) with false by (symmetry; apply Z.eqb_neq; exact PZ).
    change (1 + Z.land tg_cfg 3) with tg_calls.
    destruct FR as [jb FR].
    assert (ESP : bv_unsigned (Z_to_bv 64 (usp + -80)) = usp + -80) by (apply unsigned_lit; lia).
    eapply tg_liftbindret.
    { eapply MALLOC with (lo := lo) (B := AB) (n := tg_plen) (errv := errv); rewrite ?ESP;
        [exact P| exact AUX| lia| exact ST| exact CEIL| unfold malloc_c.rmalloc.RMALLOC_STACK; lia|
         rewrite tg_errno; exact ERR| exact MI| reflexivity| reflexivity| lia]. }
    cbv beta. intros r s1' ms1 PO.
    destruct PO as (u0 & u1 & u2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & errv1 & -> & MI1
                    & ST1 & ERR1 & AUX1 & HPR & FAE & SOE & RR).
    rewrite tg_errno in ERR1. rewrite ?ESP in ST1, HPR.
    assert (FR1 : rw_cells segs m1 (usp + -80) [CB 8 jb; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      by (eapply tg_pres_rw; [exact HPR| exact FR| left; cbn; lia]).
    assert (CT1 : bytes_at segs m1 A (zbytes content)).
    { eapply tg_pres_bytes; [exact HPR| exact CT|]. right; right. exists (p, A, cap). split; [exact INLB|]. cbn.
      rewrite zbytes_length. lia. }
    assert (PN1 : tg_PIN 0 m1) by (eapply tg_pin_pres; [exact HPR| exact PN]).
    assert (AXA1 : atx_cellsA m1) by (eapply tg_atxA_pres; [exact HPR| exact AXA]).
    destruct r as [nb|].
    2:{
        destruct RR as [-> HEAP1].
        cbv beta iota. apply RSimAnd8More.CMonad.implMC_ret.
        apply (evtF_evt segs allF).
        eapply (trA tr_null) with (lo := lo) (jb := jb); [exact FR1| exact ST1| lia| lia|
          apply rng_allF; lia|].
        intros ST2. apply evtF_done.
        eapply tg_post_of; try eassumption; [lia| |].
        - eapply tg_pdrv_trans; [exact DP|]. apply tg_pdrv_of_heap.
          eapply tg_pres_weaken; [exact HPR| lia| intros bb Hb; exact Hb].
        - rewrite SOE. eapply tg_stdout_pres; [exact HPR| exact SO]. }
    destruct RR as (A' & junk' & -> & BR' & HEAP1 & NBLK & _).
    pose proof BR' as (BQ1 & BQ2 & BQ3 & BQ4 & BQ5).
    pose proof (KND _ _ _ HEAP1) as ND.
    assert (DISJ : A' + tg_plen <= A \/ A + cap <= A').
    { pose proof (KDJ _ _ _ (nb, A', tg_plen) (p, A, cap) HEAP1 ltac:(left; reflexivity) ltac:(right; exact INLB)) as D.
      cbn [blk_id blk_addr blk_size fst snd] in D. apply D. cbn [map blk_id fst] in ND. apply NoDup_cons_iff in ND.
      destruct ND as [NI _]. intros E. apply NI. rewrite E.
      apply (in_map blk_id) in INLB. exact INLB. }
    assert (PB : bytes_at segs m1 tg_PAY (zbytes tg_payload)).
    { rewrite <- (firstn_skipn (Z.to_nat (6 + L)) (zbytes content)) in CT1. apply bytes_at_app in CT1.
      destruct CT1 as [_ X].
      rewrite length_firstn, zbytes_length in X. unfold tg_payload, zbytes. rewrite <- skipn_map. unfold zbytes in X.
      replace (A + Z.of_nat (Nat.min (Z.to_nat (6 + L)) (length content))) with tg_PAY in X by (rewrite EPAY; lia).
      exact X. }
    cbv beta iota.
    apply tg_implMC_evtF.
    eapply ((trA tr_copy) (fun _ _ _ _ _ _ => True) tg_zbmc) with (lo := lo) (D := A') (PAY := tg_PAY) (n := tg_plen)
      (src := zbytes tg_payload) (junk := junk');
      [reflexivity| lia| lia| lia| exact PB| rewrite zbytes_length; lia| exact NBLK| lia| lia| exact MI1| exact ST1|
        lia|
       lia| apply rng_allF; lia| apply rng_allF; lia| apply rng_allF; lia| exact I|].
    intros m2 u1' u2' u3' c1 c2 c3 c4 c5 c6 c7 u4' u5' u6' u7' MUc WMc MI2 ST2 NB2 PB2.
    apply evtF_done.
    assert (P2 : RHEAP s1' ((nb, A', tg_plen) :: LB) m2).
    { eapply KFR; [exact HEAP1| exact MUc| exact WMc|].
      constructor; [apply KWA; cbn [fst snd]; lia|]. constructor; [| constructor].
      apply KWB. exists (nb, A', tg_plen). split; [left; reflexivity|]. cbn. lia. }
    pose proof (magree_of_munch segs _ _ _ MUc WMc) as AG.
    assert (OUTK : forall a, 0x10000 <= a < k5 -> (fun a0 : Z => outside [(lo, usp + -80); (A', A' + tg_plen)] a0) a)
      by (intros a Ha; cbn; split; [lia| split; [lia| exact I]]).
    assert (IV2 : tg_INV0c 0 (Some (nb, A')) s1' m2).
    { split. { exists jb. eapply rw_cells_magree; [exact AG| exact FR1|]. intros a Ha. cbn in Ha |- *.
               split; [lia| split; [lia| exact I]]. }
      split; [cbn [tg_dptr]; apply (rw_cells_bytes_at segs) in NB2; cbn [cells_bytes cbytes app] in NB2;
              rewrite app_nil_r in NB2; exact NB2|].
      split. { eapply (tg_stderr_agree _ _ _ AG); [intros a Ha; apply OUTK, tg_stderr_box, Ha|].
               eapply tg_stderr_pres; [exact HPR| exact SE]. }
      split. { exists errv1. eapply rw_cells_magree; [exact AG| exact ERR1| intros a Ha; apply OUTK, tg_errno_box,
        Ha]. }
      split; [exact MI2|]. split; [exact ST2|].
      split. { eapply KAUX; [exact AUX1| exact MUc| exact WMc|].
               constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]. }
      split. { rewrite SOE. eapply (tg_stdout_agree _ _ _ _ AG); [intros a Ha; apply OUTK, tg_stdout_box, Ha|].
               eapply tg_stdout_pres; [exact HPR| exact SO]. }
      split. { eapply tg_pdrv_trans; [exact DP|]. eapply tg_pdrv_trans; [apply tg_pdrv_of_heap;
                 eapply tg_pres_weaken; [exact HPR| lia| intros bb Hb; exact Hb]|].
               eapply tg_pdrv_of_newblock; [exact HEAP1| exact MUc| exact WMc]. }
      split. { unfold tg_PIN in *. eapply rw_cells_magree; [exact AG| exact PN1| intros a Ha; apply OUTK, tg_pin_box,
        Ha]. }
      eapply (tg_atxA_agree _ _ _ AG); [| exact AXA1]. intros a Ha. apply OUTK, tg_atx_box, Ha. }
    clear AG OUTK MUc WMc.
    eapply RSimAnd8More.CMonad.implMC_bind.
    { eapply (tg_calls_loop (Z.to_nat tg_calls) (Some (nb, A')) 0 (Z_to_bv 64 (A + 2))); [lia| lia| exact I|].
      unfold tg_RUNST0. do 16 eexists. exists F, fc, m2. rewrite Z2Nat.id by lia.
      split; [cbn [tg_dptr tg_oreg]; cbv delta [mkR]; reflexivity|].
      split; [exact FRM|]. split; [exact P2| exact IV2]. }
    cbv beta. intros b st' ms'' [HB R]. apply (tg_run_tail (Some (nb, A')) b st' ms'' HB R).
  Qed.

  (** From target_run's entry: TRw's tr_init and tr_disp, then the copy or the empty payload. *)
  Lemma tg_main : forall (tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
      (s : PState) (errv : word),
    RHEAP s LB m0 -> bytes_at segs m0 A (zbytes content) -> driver_c.driver.trun_cells0 segs SY m0 ->
    stderr_file0 m0 -> rauxv_ok m0 AB -> stk segs m0 lo usp -> rw_cells segs m0 RERRNO [C4 errv] ->
    mem_inv segs m0 -> frm0 fc -> stdout_file m0 (ps_so s) ->
    tp = tpv -> a0 = Z_to_bv 64 (A + 2) -> a1 = Z_to_bv 64 L -> a2 = Z_to_bv 64 tg_PAY -> a3 = Z_to_bv 64 tg_plen ->
    RSimAnd8More.CMonad.implMC segs (CRSimAnd7More.ProgC.runC tg_cfg tg_payload) s (POST s)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 ZA) fc None m0 (seg_rom segs)).
  Proof.
    intros until errv. intros P CT TR0 SE AUX ST ERR MI FRM SO -> -> -> -> ->.
    pose proof tg_facts as (PL0 & PLM & PLEN & CFG & CALLS & EPAY).
    ordh. pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR.
    change (2 ^ Z.of_N 64) with (2^64) in SPR.
    pose proof (tg_block_facts s None m0 P) as (BA1 & BA2 & BA3 & _).
    pose proof (bytes_at_bound _ _ _ _ CT) as CTB. rewrite zbytes_length in CTB.
    unfold zlength in LC, L6.
    destruct (KLH _ _ _ P) as (cdt & thr & sec & tm1 & LCH).
    destruct TR0 as (PI & GFI & AX0).
    assert (PI' : rw_cells segs m0 PIF ([C1 (Z_to_bv 8 0)] ++ [CB 3 (repeat (Z_to_bv 8 0) 3)] ++ [C1 (Z_to_bv 8 0)]))
      by exact PI.
    apply Startup_kit.rw_cells_app in PI'. destruct PI' as [PI0 PI'].
    apply Startup_kit.rw_cells_app in PI'. destruct PI' as [_ PI4].
    change (Z.of_nat (cells_size [C1 (Z_to_bv 8 0)])) with 1 in PI4.
    change (Z.of_nat (cells_size [CB 3 (repeat (Z_to_bv 8 0) 3)])) with 3 in PI4.
    replace (PIF + 1 + 3) with (PIF + 4) in PI4 by lia.
    apply tg_implMC_evtF.
    eapply (tr_init segs 0x10000 (@img_top (HeapS.top SY)) k5 ZA PIF (HeapS.s_malloc SY) (HeapS.s_memcpy SY)
      (HeapS.s_oft_exit_guard SY) (HeapS.s_atexit SY) (HeapS.s_LLVMFuzzerTestOneInput SY) (HeapS.s_emit_printf SY)
      (HeapS.s_free SY) (HeapS.x_got SY + 72) (HeapS.s_oft_argc SY) PATX (PATX + 544) allF tg_atxpre
      (atexit_c.atexit_guard_spec_F_atexit.atx_cellsA segs SY) (proj1 CODE) (proj2 CODE)
      (HeapS.s_target_run_initialized_rng SY) ltac:(lia) tg_zir ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      tg_zbatx tg_zkatx) with (lo := lo);
      [exact ST| exact MI| exact PI0| exact GFI| unfold tg_atxpre; split; [exact AX0| exists cdt, thr, sec, tm1;
        exact LCH]|
       lia| lia| apply rng_allF; lia|].
    intros m1 jb x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR ST1 IF1 AXA1 MU WM MI1.
    pose proof (magree_of_munch segs _ _ _ MU WM) as AG.
    assert (OUT : forall a, ((a < usp - 128 \/ usp <= a) /\ (a < PIF \/ PIF + 1 <= a) /\ (a < PATX \/ PATX + 544 <= a))
                            -> (fun a0 : Z => outside [(usp - 128, usp); (PIF, PIF + 1); (PATX, PATX + 544)] a0) a)
      by (intros a Ha; cbn; lia).
    assert (CT1 : bytes_at segs m1 A (zbytes content)).
    { eapply bytes_at_magree; [exact AG| exact CT|]. intros a Ha. apply OUT. rewrite zbytes_length in Ha. lia. }
    assert (ERR1 : rw_cells segs m1 RERRNO [C4 errv]).
    { eapply rw_cells_magree; [exact AG| exact ERR|]. intros a Ha. apply OUT. cbn in Ha. lia. }
    assert (SE1 : stderr_file0 m1).
    { eapply (tg_stderr_agree _ _ _ AG); [| exact SE]. intros a Ha. apply OUT. lia. }
    assert (SO1 : stdout_file m1 (ps_so s)).
    { eapply (tg_stdout_agree _ _ _ _ AG); [| exact SO]. intros a Ha. apply OUT. lia. }
    assert (AUX1 : rauxv_ok m1 AB).
    { eapply KAUX; [exact AUX| exact MU| exact WM|].
      constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia|].
      constructor; [cbn [fst snd]; lia| constructor]. }
    assert (P1 : RHEAP s LB m1).
    { eapply KFR; [exact P| exact MU| exact WM|].
      constructor; [apply KWA; cbn [fst snd]; lia|]. constructor; [apply KWS; cbn [fst snd]; lia|].
      constructor; [apply KWS; cbn [fst snd]; lia| constructor]. }
    assert (DP1 : pdrv_pres LB usp m0 m1).
    { eapply tg_pdrv_of_munch; [exact MU| exact WM| | apply (tg_LB_below s None m0 P)].
      unfold driver_c.driver.pstdout_ivs, driver_c.driver.PINIT_FLAG, driver_c.driver.PATX.
      constructor; [left; cbn [fst snd]; lia|].
      constructor; [right; intros a Ha; cbn [fst snd] in Ha; cbn
        [AD_main_C_generalAnd6More.AsanOutputAndExit_general2.ADriver_iface.rin_ivs];
        right; right; left; lia|].
      constructor; [right; intros a Ha; cbn [fst snd] in Ha; cbn
        [AD_main_C_generalAnd6More.AsanOutputAndExit_general2.ADriver_iface.rin_ivs];
        right; right; right; left;
                    lia| constructor]. }
    assert (PRE : tg_PRE1 s m1).
    { split; [exact P1|]. split; [exists jb; exact FR|]. split; [exact CT1|]. split; [exact SE1|].
      split; [exists errv; exact ERR1|]. split; [exact MI1|]. split; [exact ST1|]. split; [exact AUX1|].
      split; [exact SO1|]. split; [exact DP1|].
      split; [unfold tg_PIN; eapply rw_cells_magree; [exact AG| exact PI4| intros a Ha; apply OUT; cbn in Ha; lia]|].
      exact AXA1. }
    clear AG OUT MU WM CT ERR SE SO AUX P ST MI PI PI0 PI4 GFI AX0 LCH.
    eapply (trA tr_disp) with (L := L) (A := A) (plen := tg_plen) (c2 := tg_cfg);
      [reflexivity| reflexivity| reflexivity| lia| lia| lia| | intros _; apply rng_allF; lia| |].
    - intros LN.
      destruct (nth_error content 2) as [c2|] eqn:EC2; [| exfalso; apply nth_error_None in EC2; lia].
      assert (EC : tg_cfg = c2).
      { unfold tg_cfg. replace (0 <? L) with true by (symmetry; apply Z.ltb_lt; lia). unfold znth.
        destruct (Z.ltb_spec 2 0); [lia|]. change (Z.to_nat 2) with 2%nat. rewrite (nth_error_nth _ _ _ EC2).
        reflexivity. }
      rewrite EC.
      exact (u8ro_read segs m1 A (zbytes content) 2 (Z_to_bv 8 c2) (Z_to_bv 64 (A + 2)) CT1
               ltac:(unfold zbytes; rewrite nth_error_map, EC2; reflexivity) ltac:(lia)
               ltac:(unfold wa; f_equal; lia)).
    - intros PZ. apply evtF_done.
      replace (1 + Z.land (if 0 <? L then tg_cfg else 0) 3) with tg_calls
        by (unfold tg_calls, tg_cfg; destruct (0 <? L); reflexivity).
      eapply tg_copy; [exact PZ| exact FRM| exact PRE].
    - intros PZ x10. apply evtF_done.
      replace (1 + Z.land (if 0 <? L then tg_cfg else 0) 3) with tg_calls
        by (unfold tg_calls, tg_cfg; destruct (0 <? L); reflexivity).
      eapply tg_empty; [exact PZ| exact FRM| exact PRE].
  Qed.

End RUN.

(** target_run's statement over the build's record. *)
Theorem tg_cw : driver_c.driver.ptarget_run_stmt segs SY k1 k2 k3 k4 k5.
Proof.
  unfold driver_c.driver.ptarget_run_stmt.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s LB p A
    cap L content AB lo errv.
  intros P0 INLB CT FC LC CAP L0 L6 TR0 SE0 AUX0 SPAB ABB ST0 CEIL LO ERR0 MI0 FRM SO0 -> SP16 -> -> -> ->.
  unfold driver_c.driver.PTARGET_RUN_STACK, driver_c_generalAnd3More.driver_c_general.driver.HARNESS_STACK in LO.
  unfold wz, malloc_c_data.rmalloc.RATP in ERR0. rewrite tg_errno in ERR0.
  unfold driver_c.driver.PTARGET_RUN, wz.
  eapply tg_main;
    first [ exact P0 | exact INLB | exact CT | exact FC | exact LC | exact CAP | exact L0 | exact L6 | exact TR0
          | exact SE0 | exact AUX0 | exact SPAB | exact ABB | exact ST0 | exact CEIL | exact ERR0 | exact MI0
          | exact FRM | exact SO0 | exact SP16 | reflexivity | lia ].
Qed.

End TRP.
End TargetRunT.

From Stdlib Require Strings.String.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require F_fmt_fp_lib
  FmtFpAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require RunDraw.
Import P12tM_generalAnd8More.P12tM_general.P12tM_2.
(** main's closing part over HeapS.t: main's driver contract from the segments of main's walk at the footprint allF. *)
Section MainT.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation Stdlib.Strings.String.
Import LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.StackLayout
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run.
Import Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
Import Lib.Tac Lib.ITree Lib.Nodes Lib.Arr MemAnd3More.FP SysStepAndMonadX.MonadX MachineSteps_MStateAndPropExec.MState
  MemAnd3More.Mem SysStepAndMonadX.SysStep
  Lib.InitMem RegsEquivAnd2More.Frame
  Lib.RunConst RegsEquivAnd2More.Image.
Import SFW1_lemmasAnd2More.DrvAgree Printf_piecesAnd4More.Keeps Common.F_fmt_fp_lib FmtFpAnd2More.FmtFp.
Import StepFAndExecF.ExecF StepFAndExecF.StepF.
Import Spec.Prelim StdioAnd5More.Monad StdioAnd5More.Stdio StdioAnd5More.Driver ProgramModel.Adapter Spec.Prog
  KStepAnd2More.PState.
Import Malloc_ifaceAnd2More.MallocBlocks Malloc_ifaceAnd2More.Malloc_iface Malloc.MallocRep.
Import Plain.RunDraw.
Import OffsetPairAnd3More.CodeAt OffsetPairAnd3More.SymZb SymPlainAnd3More.SymPlain.
Import Prog.HeapS.
Import P12w_general.P12w P12w.
Import ListNotations.
Import ITree.Exc.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Open Scope mspec_scope.
Import PerFun.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).

(** Helpers that name no field. *)
Lemma mp_zimg {ZT : imgTopT} : 0 <= 0x10000 /\ 0x10000 + (img_top - 0x10000) <= 0x7fff8000.
Proof. exact img_top_box. Qed.

(** The three messages that main writes with fwrite. *)
Definition s_oom : list Z := (str "cli: out of memory"%string ++ [10])%list.
Definition s_short : list Z := (str "cli: input shorter than header"%string ++ [10])%list.
Definition s_over : list Z := (str "cli: config_len overruns input"%string ++ [10])%list.

Lemma mp_soom_range : Forall (fun c => 0 <= c < 256) s_oom.
Proof. unfold s_oom. apply Forall_app. split; [apply mp_str_range|]. apply Forall_cons; [lia|]. apply Forall_nil. Qed.

Lemma mp_soom_len : zlength s_oom = 19.
Proof. reflexivity. Qed.

(* Lemmas about the header's bytes. *)
Lemma list6 : forall (l : list byte), (6 <= length l)%nat ->
  exists d0 d1 d2 d3 d4 d5 r, l = d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: r.
Proof.
  intros l H. destruct l as [|d0 [|d1 [|d2 [|d3 [|d4 [|d5 r]]]]]]; cbn in H; try lia. do 7 eexists. reflexivity.
Qed.
Lemma skipn4 : forall (l : list byte) n, (n + 4 <= length l)%nat ->
  exists q0 q1 q2 q3 r, skipn n l = q0 :: q1 :: q2 :: q3 :: r.
Proof.
  intros l n H. pose proof (length_skipn n l) as L.
  destruct (skipn n l) as [|q0 [|q1 [|q2 [|q3 r]]]]; cbn in L; try lia. do 5 eexists. reflexivity.
Qed.
Lemma le16_cons : forall d0 d1 (r : list byte),
  le16 (map bv_unsigned (d0 :: d1 :: r)) = bv_unsigned d0 + bv_unsigned d1 * 256.
Proof.
  intros. reflexivity. Qed.
Lemma znth2_cons : forall d0 d1 d2 (r : list byte), znth (map bv_unsigned (d0 :: d1 :: d2 :: r)) 2 = bv_unsigned d2.
Proof.
  intros. reflexivity. Qed.

(* Cells and binds over any build's segments. *)
Section Cb.
  Variable segs : list Segment.

  Lemma mp_cb0 : forall m A, 0 <= A <= 2^64 -> rw_cells segs m A [CB 0%nat []].
  Proof.
    intros m A H. split; [split|].
    - cbn. split; [reflexivity| exact I].
    - cbn [cells_bytes cbytes app]. apply bytes_at_nil. exact H.
    - cbn [cells_size csize Nat.add]. split; [lia|]. split; [lia|]. intros i Hi. lia.
  Qed.

End Cb.

(* The entry block's pieces, from InitMem's lemmas over any build's segments, program headers and entry. *)
Section Blk.
  Context {rl : runLaunchT}.
  Variables (segs : list Segment) (ipc : N) (phdrs : PhdrInfo).
  Variables (sp : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw).
  Notation usp := (bv_unsigned sp).
  Notation IMGB := (driver_c.driver.pimg ipc phdrs sp argv envp uid hw draw).
  Hypothesis ROK : launch_ok RL_la sp RL_top argv envp RL_execfn.

  Lemma mp_str_base_lo : usp + 8 * (argc argv + envc envp) + 184 <= str_base RL_top argv envp RL_execfn.
  Proof.
    destruct ROK as (G & _). pose proof (str_base_ge _ _ _ _ _ _ G) as SB.
    pose proof (head_len_ge (la_rseq RL_la) argv envp) as HL.
    assert (ASZ : (160 <= auxv_size (la_rseq RL_la))%nat)
      by (unfold auxv_size, auxv_count; destruct (la_rseq RL_la); lia).
    lia.
  Qed.

  Lemma mp_pimg_end : usp + Z.of_nat (length IMGB) = bv_unsigned RL_top /\ bv_unsigned RL_top <= 0x800000000000.
  Proof.
    destruct ROK as (G & TW). unfold sp_window_hi in TW.
    pose proof (img_length RL_la phdrs (Z_to_bv 64 (Z.of_N ipc)) sp RL_top argv envp RL_execfn uid RL_gid hw draw G)
      as L.
    unfold driver_c.driver.pimg. split; lia.
  Qed.

  Variable m : word -> option byte.
  Hypothesis IMG : bytes_at segs m usp IMGB.

  Lemma mp_argv_ptrs : bytes_at segs m (usp + 8) (u64s (argv_ptrs RL_top argv envp RL_execfn ++ [Z_to_bv 64 0])).
  Proof.
    destruct ROK as (G & _).
    exact (proj1 (proj2 (img_pieces segs RL_la phdrs (Z_to_bv 64 (Z.of_N ipc)) sp RL_top argv envp RL_execfn uid RL_gid
      hw draw m IMG G))).
  Qed.

  Lemma mp_argv_cstring : forall i s, nth_error argv i = Some s ->
    exists p slack, nth_error (argv_ptrs RL_top argv envp RL_execfn) i = Some (Z_to_bv 64 p)
      /\ str_base RL_top argv envp RL_execfn <= p
      /\ p + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= usp + Z.of_nat (length IMGB)
      /\ bytes_at segs m p (s ++ Z_to_bv 8 0 :: slack)
      /\ (- (p + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack).
  Proof.
    intros i s Hn. destruct ROK as (G & _).
    exact (img_argv_cstring segs RL_la phdrs (Z_to_bv 64 (Z.of_N ipc)) sp RL_top argv envp RL_execfn uid RL_gid hw draw
      m IMG G i s Hn).
  Qed.
End Blk.

Section MP.
Context {rc : runConstT} {rl : runLaunchT}.
Variable segs : list Segment.
Variable SY : HeapS.t.
Variables k1 k2 k3 k4 k5 k7 : Z.
Variable ipc : N.
Variable phdrs : PhdrInfo.
(* Read-only data that is no symbol: the formats and messages that main passes. *)
Variables d_424 d_452 d_480 d_568 d_596 d_628 d_668 : Z.
Local Notation RHEAP := (malloc_c.rmalloc.RHEAP segs SY k1 k2 k3 k4).
Local Notation rheap_pres := (malloc_c.rmalloc.rheap_pres segs SY k2 k5).
Local Notation rauxv_ok := (malloc_c.rmalloc.rauxv_ok segs SY).
Local Notation pdrv_pres := (driver_c.driver.pdrv_pres segs SY k2 k5).
Local Notation stdout_file := (driver_c.driver.stdout_file segs SY).
Local Notation stderr_file := (driver_c.driver.stderr_file segs SY).
Local Notation stderr_file0 := (driver_c.driver.stderr_file0 segs SY).
Local Notation trun_cells0 := (driver_c.driver.trun_cells0 segs SY).
Local Notation atx_cells0 := (driver_c.driver.atx_cells0 segs SY).
Local Notation atx_cellsR := (driver_c.driver.atx_cellsR segs SY).
Local Notation ssp_cells := (emit_printf_c.emit_printf.ssp_cells segs SY).
Local Notation pat_exit := (driver_c.driver.pat_exit segs SY k5).
Local Notation pimg := (driver_c.driver.pimg ipc phdrs).
Local Notation pcrt := (driver_c.driver.pcrt_written SY).
Local Notation RSTDERR := (HeapS.s_oft_argc SY + 24).
Local Notation RERRNO := (HeapS.s____environ SY + 44).
Local Notation RATP := (HeapS.s____environ SY + 208).
Local Notation PIF := (HeapS.s_target_run_initialized SY).
Local Notation PATX := (HeapS.s_finished_atexit SY).
Local Notation PSTAGE := (HeapS.s_read_stage SY).
Local Notation ZA := (HeapS.s_main SY).
Local Notation ZB := (HeapS.s_libc_start_main_stage2 SY + 68).
Local Notation mem := (word -> option byte).

(** The callees, at their contracts; free's statement is [rfree_stmt] of Plain/RF_ntf_EAnd4More.v (module RMalloc_iface)
    over the contract's names, and the fprintf and fwrite statements are over the kit definitions' Variables. *)
Hypothesis MALLOC : malloc_c.rmalloc.rmalloc_c segs SY k1 k2 k3 k4 k5.
Hypothesis FREE : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    : word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : PState) (LB : list block) (p : bptr)
    (A n lo B : Z) (errv : word),
  RHEAP s LB m -> In (p, A, n) LB -> rauxv_ok m B -> bv_unsigned sp <= B ->
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 8192 ->
  rw_cells segs m (errno_addr tp) [C4 errv] -> mem_inv segs m -> tp = Z_to_bv 64 (HeapS.s____environ SY + 208) ->
  a0 = Z_to_bv 64 A ->
  implM segs (raw_free p) s
    (fun (_ : unit) s' ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
       ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (ret_pc ra) fc None m' (seg_rom segs)
       /\ mem_inv segs m' /\ stk segs m' lo (bv_unsigned sp) /\ rw_cells segs m' (errno_addr tp) [C4 errv]
       /\ rauxv_ok m' B /\ rheap_pres (lb_remove p LB) (bv_unsigned sp) m m' /\ ps_fa s' = ps_fa s
       /\ ps_so s' = ps_so s /\ RHEAP s' (lb_remove p LB) m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (HeapS.s_free SY)) fc None m (seg_rom segs)).
Variables FWXT SWFT TOWT : Prop.
Hypothesis FWX : FWXT.
Hypothesis SWF : SWFT.
Hypothesis TOW : TOWT.
Variable stderr_wfile : mem -> Prop.
Variable stderr_wfile0 : mem -> Prop.
Variable diag_args : diag_msg -> mem -> word -> word -> Z -> Z -> Prop.
Variable fprintf_diag_post : word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word ->
  word -> word -> word -> word -> word -> bvmap 5 word -> Z -> word -> mem -> PState -> unit -> PState ->
  machine_state -> Prop.
Variable fwrite_diag_post : word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word ->
  word -> word -> word -> word -> word -> bvmap 5 word -> bv 32 -> Z -> word -> mem -> PState -> unit -> PState ->
  machine_state -> Prop.
Hypothesis FPR : forall (d : diag_msg)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (lo : Z) (canary : word),
  FWXT -> SWFT -> stderr_wfile m ->
  a0 = Z_to_bv 64 RSTDERR -> diag_args d m a1 a2 lo (bv_unsigned sp) ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 5632) -> (k5 <= lo) ->
  (bv_unsigned sp < 2^47) ->
  ssp_cells m canary -> mem_inv segs m -> frm0 fc ->
  implM segs (s_diag (St:=PState) d) st
        (fprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (HeapS.s_fprintf SY)) fc None m (seg_rom segs)).
Hypothesis FWR : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (lo : Z) (canary : word) (s : list Z),
  TOWT ->
  stderr_wfile0 m ->
  bytes_at segs m (bv_unsigned a0) (zb s) -> Forall (fun c => 0 <= c < 256) s -> 0 < zlength s < 2^31 ->
  a1 = Z_to_bv 64 (zlength s) -> a2 = Z_to_bv 64 1 -> a3 = Z_to_bv 64 RSTDERR ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 240) -> (k5 <= lo) ->
  (bv_unsigned sp < 2^47) -> (bv_unsigned a0 + zlength s <= 2^47) ->
  (bv_unsigned a0 + zlength s <= lo \/ bv_unsigned sp <= bv_unsigned a0) ->
  (bv_unsigned a0 + zlength s <= RSTDERR \/ RSTDERR + 232 <= bv_unsigned a0) ->
  ssp_cells m canary -> mem_inv segs m ->
  implM segs (stderr_fwrite s : M PState unit) st
        (fwrite_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo canary m st)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (HeapS.s_fwrite_unlocked SY)) fc None m (seg_rom segs)).
Hypothesis TRUN : driver_c.driver.ptarget_run_stmt segs SY k1 k2 k3 k4 k5.
Hypothesis MCPY : memcpy_c.rmemcpy.rmemcpy_c segs SY.

(** Kit definitions' equations (each link: reflexivity). *)
Hypothesis KSWF : stderr_wfile = fun m => exists (flags mode : word) (e wend : Z) (tail : list byte),
    rw_cells segs m RSTDERR (driver_c.driver.file_cells SY flags wend e e (HeapS.s___stdio_write SY)
      (HeapS.s_ofl_lock SY + 24) 0 2 mode 0xffffffff tail)
    /\ Z.land (bv_unsigned flags) 40 = 0.
Hypothesis KSWF0 : stderr_wfile0 = fun m => exists (flags mode : word) (e wend : Z) (tail : list byte),
    rw_cells segs m RSTDERR (driver_c.driver.file_cells SY flags wend e e (HeapS.s___stdio_write SY)
      (HeapS.s_ofl_lock SY + 24) 0 2 mode 0xffffffff tail)
    /\ Z.land (bv_unsigned flags) 40 = 0
    /\ (wend = 0 \/ (wend = HeapS.s_ofl_lock SY + 24 /\ e = HeapS.s_ofl_lock SY + 24))
    /\ 0 <= e < 2^63.
Hypothesis KDA : diag_args = fun (d : diag_msg) (m : mem) (fmtp argw : word) (lo sp : Z) =>
    match d with
    | DUsage s | DCannotOpen s | DReadError s =>
        fmtp = Z_to_bv 64 (match d with DUsage _ => d_424 | DCannotOpen _ => d_668 | _ => d_568 end)
        /\ exists slack : list byte,
             bytes_at segs m (bv_unsigned argw) (zb s ++ Z_to_bv 8 0 :: slack)
             /\ Forall (fun c => 0 < c < 256) s
             /\ ((- (bv_unsigned argw + zlength s + 1)) mod 8 <= zlength slack)
             /\ (zlength s < INT_MAX - 256)
             /\ (bv_unsigned argw + zlength s + 1 + zlength slack <= lo \/ sp <= bv_unsigned argw)
             /\ (k5 <= bv_unsigned argw)
             /\ (bv_unsigned argw + zlength s + 1 <= 2^47)
    | DTooBig => fmtp = Z_to_bv 64 d_596 /\ bv_unsigned argw mod 2^32 = 67108864
    | _ => False
    end.
Hypothesis KFPP : fprintf_diag_post = fun (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (lo : Z) (canary : word) (m : mem) (st : PState) (_ : unit) (st' : PState) (ms' : machine_state)
    => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom segs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m'
      /\ wmono segs m m' /\ mem_inv segs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk segs m' lo (bv_unsigned sp)
      /\ stderr_wfile m'
      /\ ssp_cells m' canary
      /\ st' = st.
Hypothesis KFWP : fwrite_diag_post = fun (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (canary : word) (m : mem) (st : PState) (_ : unit) (st' : PState)
    (ms' : machine_state)
    => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m'
      /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ stderr_wfile0 m'
      /\ ssp_cells m' canary
      /\ st' = st.

(** Kit theorems (each link: exact of the build's theorem). *)
Hypothesis KWF : forall m, stderr_wfile m -> stderr_file m.
Hypothesis KW0F : forall m, stderr_wfile0 m -> stderr_file m.

(** The system-call wrappers: their posts' kit definitions with equations (each link: reflexivity) and their statements
    over the contract's names (each link: exact of the build's theorem). *)
Variable read_ret : read_ans -> word.
Variable read_post : word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word ->
  word -> word -> word -> word -> bvmap 5 word -> bv 32 -> Z -> nat -> list byte -> word -> Z -> mem -> read_ans ->
  machine_state -> Prop.
Hypothesis KRDR : read_ret = fun a => match a with
  | RdErr _ => Z_to_bv 64 (-1) | RdData bs => Z_to_bv 64 (Z.of_nat (length bs)) end.
Hypothesis KRDP : read_post = fun (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (B : Z) (n : nat) (junk : list byte) (errv : word) (lo : Z) (m : mem) (a : read_ans)
    (ms' : machine_state) =>
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (read_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                  t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (B, B + Z.of_nat n); (errno_addr tp, errno_addr tp + 4)] m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ match a with
       | RdErr e => rw_cells segs m' B [CB n junk]
                    /\ rw_cells segs m' (errno_addr tp) [C4 (Z_to_bv 64 e)] /\ (1 <= e <= 4095)
       | RdData bs => rw_cells segs m' B [CB (length bs) bs; CB (n - length bs) (skipn (length bs) junk)]
                      /\ rw_cells segs m' (errno_addr tp) [C4 errv] /\ (length bs <= n)%nat
       end.
Hypothesis KRD : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (fd count : Z) (junk : list byte) (errv : word) (lo : Z),
  stk segs m lo (bv_unsigned sp) ->
  rw_cells segs m (bv_unsigned a1) [CB (Z.to_nat count) junk] ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 fd -> a2 = Z_to_bv 64 count ->
  (3 <= fd < 2^32) -> (1 <= count <= 16777216) ->
  (bv_unsigned a1 + count <= 2^47) ->
  (lo <= bv_unsigned sp - 16) ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp) ->
  (bv_unsigned a1 + count <= bv_unsigned sp - 16 \/ bv_unsigned sp <= bv_unsigned a1) ->
  (bv_unsigned a1 + count <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a1) ->
  (164 <= bv_unsigned tp) ->
  impl segs (at_node segs) (enode (NRead fd (bv_unsigned a1) count) (dec_read (bv_unsigned a1) count))
       (epost (read_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a1) (Z.to_nat count) junk
                 errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (HeapS.s_read SY)) fc None m (seg_rom segs)).
Variable close_ret : sret -> word.
Variable close_errno : sret -> word -> word.
Variable close_post : word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word ->
  word -> word -> word -> word -> bvmap 5 word -> bv 32 -> word -> Z -> mem -> sret -> machine_state -> Prop.
Hypothesis KCLP : close_post = fun (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (errv : word) (lo : Z) (m : mem) (a : sret) (ms' : machine_state) =>
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (close_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                  t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)] m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (errno_addr tp) [C4 (close_errno a errv)].
Hypothesis KCL : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (fd : Z) (errv : word) (lo : Z),
  stk segs m lo (bv_unsigned sp) ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 fd -> (3 <= fd < 2^32) ->
  (lo <= bv_unsigned sp - 32) ->
  (errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp) ->
  (164 <= bv_unsigned tp) ->
  impl segs (at_node segs) (enode (NClose fd) dec_close)
       (epost (close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (HeapS.s_close SY)) fc None m (seg_rom segs)).
Variable open_ret : sret -> word.
Variable open_errno : sret -> word -> word.
Variable open_post : word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word ->
  word -> word -> word -> word -> bvmap 5 word -> bv 32 -> Z -> list byte -> word -> word -> Z -> mem -> sret ->
  machine_state -> Prop.
Hypothesis KOPR : open_ret = fun a => match a with SVal fd => Z_to_bv 64 fd | SErr _ => Z_to_bv 64 (-1) end.
Hypothesis KOPP : open_post = fun (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (P : Z) (path : list byte) (errv canary : word) (lo : Z) (m : mem) (a : sret) (ms' : machine_state) =>
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (open_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                  t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 112, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)] m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (errno_addr tp) [C4 (open_errno a errv)]
    /\ bytes_at segs m' P (path ++ [Z_to_bv 8 0])
    /\ rw_cells segs m' (HeapS.g___stack_chk_guard SY) [C8 (Z_to_bv 64 (HeapS.s___stack_chk_guard SY))]
    /\ rw_cells segs m' (HeapS.s___stack_chk_guard SY) [C8 canary]
    /\ match a with SVal fd => (3 <= fd <= 4096) | SErr e => (1 <= e <= 4095) end.
Hypothesis KOP : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (path : list byte) (errv canary : word) (lo : Z),
  stk segs m lo (bv_unsigned sp) ->
  bytes_at segs m (bv_unsigned a0) (path ++ [Z_to_bv 8 0]) ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  rw_cells segs m (HeapS.g___stack_chk_guard SY) [C8 (Z_to_bv 64 (HeapS.s___stack_chk_guard SY))] ->
  rw_cells segs m (HeapS.s___stack_chk_guard SY) [C8 canary] ->
  mem_inv segs m ->
  a1 = Z_to_bv 64 0 ->
  ~ In (Z_to_bv 8 0) path ->
  path_has_slash path = false ->
  (lo <= bv_unsigned sp - 112) ->
  (errno_addr tp + 4 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= errno_addr tp) ->
  (bv_unsigned a0 + Z.of_nat (length path) + 1 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= bv_unsigned a0) ->
  (bv_unsigned a0 + Z.of_nat (length path) + 1 <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a0) ->
  (HeapS.s___stack_chk_guard SY + 8 <= bv_unsigned sp - 112) ->
  (errno_addr tp + 4 <= HeapS.s___stack_chk_guard SY \/ HeapS.s___stack_chk_guard SY + 8 <= errno_addr tp) ->
  (HeapS.g___stack_chk_guard SY + 8 <= errno_addr tp \/ errno_addr tp + 4 <= HeapS.g___stack_chk_guard SY) ->
  (164 <= bv_unsigned tp) ->
  (bv_unsigned a0 + Z.of_nat (length path) < 2^47) ->
  impl segs (at_node segs) (enode (NOpen path) dec_open)
       (epost (open_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a0) path errv canary lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (HeapS.s_open SY)) fc None m (seg_rom segs)).
Hypothesis KENODE : forall {A} (n : node) (pl : resp -> option A) (P : A -> machine_state -> Prop) (s : PState) ms,
  impl segs (at_node segs) (enode n pl) (epost P) ms ->
  implM segs (msys n pl) s (fun a s' ms' => P a ms' /\ s' = s) ms.
Hypothesis KAI : forall (bitmap : Z) (s : PState)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  implM segs (Prog.alloc_init bitmap) s
        (fun _ s' ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                                       s11 t3 t4 t5 t6)
                                   F (ret_pc ra) fc None m (seg_rom segs) /\ s' = s)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (HeapS.s_target_alloc_init SY)) fc None m (seg_rom segs)).
Hypothesis KAC : forall (s : PState)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  implM segs Prog.alloc_count s
        (fun r s' ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                       s8 s9 s10 s11 t3 t4 t5 t6)
                                   F (ret_pc ra) fc None m (seg_rom segs) /\ s' = s /\ r = 0)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (HeapS.s_target_alloc_count SY)) fc None m (seg_rom segs)).

(** The start-up memory facts: section [InitFacts] of Plain/RDriver_kitAnd2More.v (module RDriver_kit) over the
    contract's names (each link:
    exact). *)
Variable STG : mem -> Prop.
Hypothesis KSTG : STG = fun m => exists sj, rw_cells segs m PSTAGE [CB PSTAGE_LEN sj].
Local Notation NONE m := (forall a : word, k2 <= bv_unsigned a < k5 -> outside pcrt (bv_unsigned a) -> m a = None).
Hypothesis KHI : forall (sp0 : word) (argv envp : list (list byte)) (m : mem), NONE m ->
  rw_cells segs m (HeapS.s___libc SY) [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
    C4 (Z_to_bv 64 0)] ->
  rw_cells segs m (HeapS.s___libc SY + 8) [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp)); C8 (Z_to_bv 64 0);
    C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)] ->
  rw_cells segs m (HeapS.g___stack_chk_guard SY) [C8 (Z_to_bv 64 (HeapS.s___stack_chk_guard SY))] ->
  rw_cells segs m (HeapS.s___stack_chk_guard SY) [C8 CAN] ->
  mem_inv segs m ->
  RHEAP (ps_init (reservedZ segs) ATOP) [] m
  /\ rw_cells segs m (HeapS.s___libc SY + 8) [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp))].
Hypothesis KAUXI : forall (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (m : mem),
  NONE m ->
  rw_cells segs m (HeapS.s___libc SY) [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
    C4 (Z_to_bv 64 0)] ->
  rw_cells segs m (HeapS.s___libc SY + 8) [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp)); C8 (Z_to_bv 64 0);
    C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)] ->
  rw_cells segs m (HeapS.g___stack_chk_guard SY) [C8 (Z_to_bv 64 (HeapS.s___stack_chk_guard SY))] ->
  rw_cells segs m (HeapS.s___stack_chk_guard SY) [C8 CAN] ->
  mem_inv segs m ->
  bytes_at segs m (bv_unsigned sp0) (pimg sp0 argv envp uid hw draw) ->
  SECRET = InitMem.draw_secret draw ->
  ATOP = bv_unsigned sp0 - 8388608 ->
  launch_ok RL_la sp0 RL_top argv envp RL_execfn ->
  rauxv_ok m (bv_unsigned sp0).
Hypothesis KSTGI : forall m : mem, NONE m -> STG m.
Hypothesis KTR0 : forall m : mem, NONE m -> trun_cells0 m.
Hypothesis KDSO : forall m : mem, NONE m ->
  rw_cells segs m (HeapS.s___dso_handle SY) [C8 (Z_to_bv 64 (HeapS.s___dso_handle SY))].
Hypothesis KSE0 : forall m : mem, NONE m -> stderr_file0 m.

(** The heap's kit facts, as in TRp ([rclient_write_ok] is the build's kit definition). *)
Variable rclient_write_ok : list block -> Z * Z -> Prop.
Hypothesis KWA : forall LB iv, ATOP <= fst iv -> rclient_write_ok LB iv.
Hypothesis KWS : forall LB iv, k2 <= fst iv /\ snd iv <= k5
  /\ (snd iv <= HeapS.s___libc SY \/ HeapS.s___malloc_context SY + 928 <= fst iv)
  /\ (snd iv <= HeapS.s___stack_chk_guard SY \/ HeapS.s___stack_chk_guard SY + 8 <= fst iv)
  /\ (snd iv <= HeapS.g___stack_chk_guard SY \/ HeapS.g___stack_chk_guard SY + 8 <= fst iv) -> rclient_write_ok LB iv.
Hypothesis KWB : forall LB iv, (exists b, In b LB /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) ->
  rclient_write_ok LB iv.
Hypothesis KFR : forall s LB m m' W,
  RHEAP s LB m -> munch W m m' -> wmono segs m m' -> Forall (rclient_write_ok LB) W -> RHEAP s LB m'.
Hypothesis KBR : forall s LB m b, RHEAP s LB m -> In b LB ->
  malloc_c_data.rmalloc_2.rblock_range k5 (blk_addr b) (blk_size b).
Hypothesis KND : forall s LB m, RHEAP s LB m -> List.NoDup (map blk_id LB).
Hypothesis KDJ : forall s LB m b1 b2,
  RHEAP s LB m -> In b1 LB -> In b2 LB -> blk_id b1 <> blk_id b2 ->
  blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.
Hypothesis KSSP : forall s LB m, RHEAP s LB m -> ssp_cells m CAN.
Hypothesis KLH : forall s LB m, RHEAP s LB m ->
  exists (cdt thr sec : byte) (tm1 : word),
    rw_cells segs m (HeapS.s___libc SY) [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1].
Hypothesis KAUX : forall m m' B W,
  rauxv_ok m B -> munch W m m' -> wmono segs m m' ->
  Forall (fun iv : Z * Z => snd iv <= B /\ (snd iv <= HeapS.s___libc SY + 8 \/ HeapS.s___libc SY + 8 + 8 <= fst iv))
    W ->
  rauxv_ok m' B.
Hypothesis KLR : forall b LB, List.NoDup (map blk_id (b :: LB)) -> lb_remove (blk_id b) (b :: LB) = LB.
Hypothesis KLR2 : forall p b0 b LB, blk_id b = p -> List.NoDup (map blk_id (b0 :: b :: LB)) ->
  lb_remove p (b0 :: b :: LB) = b0 :: LB.

(** The image: main's code and the start-up stage's call of exit after main (each link: [code_okb_sound] and a
    computation), and the three messages that main writes with fwrite (each link: one computation). *)
Hypothesis CODE : code_ok segs ZA (main_items (HeapS.s_open SY) (HeapS.s_malloc SY) PSTAGE (HeapS.s_memcpy SY)
  (HeapS.s_free SY) (HeapS.s_read SY) (HeapS.s_close SY) (HeapS.s_target_alloc_init SY) (HeapS.s_target_run SY)
  (HeapS.s_target_alloc_count SY) (HeapS.x_got SY + 64) d_424 (HeapS.s_fprintf SY) d_452 d_480
  (HeapS.s_fwrite_unlocked SY) d_568 d_596 d_628 (HeapS.s_exit SY) d_668).
Hypothesis CODE2 : code_ok segs ZB [IJ 1 (HeapS.s_exit SY)].
Hypothesis KRO : (ro_bytes_b segs d_628 (zbytes s_oom) && ro_bytes_b segs d_452 (zbytes s_short)
  && ro_bytes_b segs d_480 (zbytes s_over))%bool = true.
(* ORD: first TRp's order chain, word for word; then the cells that main and the exit path keep, in this order from
   k2: __fini, stderr, the __cxa_finalize GOT pair, the stderr GOT slot (x_got + 64, next to the fuzz-init slot at
   x_got + 72); the stderr GOT pair after the stack guard's GOT slot, then __dso_handle, stderr's FILE, __stderr_used,
   stdout's FILE, __stdout_used, the finalized flag, the read stage (65536 bytes), the init flag's 16 bytes, the
   thread block (environ + 8, 36 bytes, errno after it); the exit lock after the atexit block, then the stack guard;
   __stdin_used after the malloc context, then ofl_lock + 8; and the depth k7 of main's stack window between the
   deepest callee frame below main's 128 bytes (target_run's 80 + 16384) and the 8 MiB stack; last, the three messages
   that main writes with fwrite lie below k2 (d_628: 19 bytes, d_452 and d_480: 31 bytes each). Each link proves it by
   computation. *)
Hypothesis ORD : (((k2 <=? HeapS.x_got SY + 72) &&
  ((HeapS.x_got SY + 80 <=? HeapS.g___stack_chk_guard SY) &&
  ((HeapS.g___stack_chk_guard SY + 8 <=? HeapS.s_oft_argc SY + 24) &&
  ((HeapS.s_oft_argc SY + 256 <=? HeapS.s___stdout_FILE SY) &&
  ((HeapS.s___stdout_FILE SY + 232 <=? PIF) &&
  ((PIF + 4 =? HeapS.s_oft_in_callback SY) &&
  ((PIF + 16 <=? HeapS.s____environ SY + 44) &&
  ((HeapS.s____environ SY + 48 <=? PATX) &&
  ((PATX + 544 <=? HeapS.s___stack_chk_guard SY) &&
  ((HeapS.s___stack_chk_guard SY + 8 <=? HeapS.s___libc SY) &&
  ((HeapS.s___libc SY + 16 <=? HeapS.s___malloc_context SY) &&
  ((HeapS.s___malloc_context SY + 928 <=? HeapS.s_ofl_lock SY + 32) &&
  ((HeapS.s_ofl_lock SY + 1056 <=? k5) &&
  ((k5 <=? 0x7fff7f800000) && (0x10000 <=? k2))))))))))))))) &&
  ((k2 <=? HeapS.s___fini SY) &&
  ((HeapS.s___fini SY + 8 <=? HeapS.s_stderr SY) &&
  ((HeapS.s_stderr SY + 8 <=? HeapS.g___cxa_finalize SY) &&
  ((HeapS.g___cxa_finalize SY + 16 <=? HeapS.x_got SY + 64) &&
  ((HeapS.g___stack_chk_guard SY + 8 <=? HeapS.g_stderr SY) &&
  ((HeapS.g_stderr SY + 16 <=? HeapS.s___dso_handle SY) &&
  ((HeapS.s___dso_handle SY + 8 <=? HeapS.s_oft_argc SY + 24) &&
  ((HeapS.s_oft_argc SY + 256 <=? HeapS.s___stderr_used SY) &&
  ((HeapS.s___stderr_used SY + 8 <=? HeapS.s___stdout_FILE SY) &&
  ((HeapS.s___stdout_FILE SY + 232 <=? HeapS.s___stdout_used SY) &&
  ((HeapS.s___stdout_used SY + 8 <=? HeapS.s___do_fini___finalized SY) &&
  ((HeapS.s___do_fini___finalized SY + 1 <=? PSTAGE) &&
  ((PSTAGE + 65536 <=? PIF) &&
  ((PIF + 16 <=? HeapS.s____environ SY + 8) &&
  ((PATX + 544 <=? HeapS.s_exit_exit_lock SY) &&
  ((HeapS.s_exit_exit_lock SY + 4 <=? HeapS.s___stack_chk_guard SY) &&
  ((HeapS.s___malloc_context SY + 928 <=? HeapS.s___stdin_used SY) &&
  ((HeapS.s___stdin_used SY + 8 <=? HeapS.s_ofl_lock SY + 8) &&
  ((16592 <=? k7) && ((k7 <=? 8388608) &&
  ((0 <=? d_628) && ((d_628 + 19 <=? k2) && ((0 <=? d_452) && ((d_452 + 31 <=? k2) &&
  ((0 <=? d_480) && (d_480 + 31 <=? k2)))))))))))))))))))))))))))%Z = true.
Hypothesis ALN : Z.eqb (PIF mod 16) 0 = true.

(* The harness's buffer, as in TargetRunT. *)
Hypothesis ORDH : ((PIF + 16 <=? HeapS.h_buf SY) &&
  (HeapS.h_buf SY + 0x40000 <=? HeapS.s____environ SY + 8))%Z = true.

(** ORD's two chains as facts. *)
Lemma mp_ordt : ltac:(let t := type of (proj1 (andb_prop _ _ ORD)) in exact t).
Proof. exact (proj1 (andb_prop _ _ ORD)). Qed.

Lemma mp_ord : k2 <= HeapS.s___fini SY /\ HeapS.s___fini SY + 8 <= HeapS.s_stderr SY
  /\ HeapS.s_stderr SY + 8 <= HeapS.g___cxa_finalize SY /\ HeapS.g___cxa_finalize SY + 16 <= HeapS.x_got SY + 64
  /\ HeapS.g___stack_chk_guard SY + 8 <= HeapS.g_stderr SY /\ HeapS.g_stderr SY + 16 <= HeapS.s___dso_handle SY
  /\ HeapS.s___dso_handle SY + 8 <= HeapS.s_oft_argc SY + 24 /\ HeapS.s_oft_argc SY + 256 <= HeapS.s___stderr_used SY
  /\ HeapS.s___stderr_used SY + 8 <= HeapS.s___stdout_FILE SY
  /\ HeapS.s___stdout_FILE SY + 232 <= HeapS.s___stdout_used SY
  /\ HeapS.s___stdout_used SY + 8 <= HeapS.s___do_fini___finalized SY
  /\ HeapS.s___do_fini___finalized SY + 1 <= PSTAGE /\ PSTAGE + 65536 <= PIF /\ PIF + 16 <= HeapS.s____environ SY + 8
  /\ PATX + 544 <= HeapS.s_exit_exit_lock SY /\ HeapS.s_exit_exit_lock SY + 4 <= HeapS.s___stack_chk_guard SY
  /\ HeapS.s___malloc_context SY + 928 <= HeapS.s___stdin_used SY
  /\ HeapS.s___stdin_used SY + 8 <= HeapS.s_ofl_lock SY + 8 /\ 16592 <= k7 /\ k7 <= 8388608
  /\ 0 <= d_628 /\ d_628 + 19 <= k2 /\ 0 <= d_452 /\ d_452 + 31 <= k2 /\ 0 <= d_480 /\ d_480 + 31 <= k2.
Proof.
  pose proof (proj2 (andb_prop _ _ ORD)) as H.
  repeat lazymatch type of H with (_ && _) = true => apply andb_prop in H; destruct H as [?H H] end.
  repeat match goal with X : (_ <=? _) = true |- _ => apply Z.leb_le in X end.
  repeat split; assumption.
Qed.

Local Ltac ordf :=
  pose proof (tg_ord SY k2 k5 mp_ordt ALN) as (O0 & O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12
    & O13 & O14);
  pose proof mp_ord as (M0 & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12 & M13 & M14 & M15 & M16
    & M17 & M18 & M19 & M20 & M21 & M22 & M23 & M24 & M25);
  pose proof (tg_ordh SY ORDH) as (OH2 & OH3);
  pose proof ATOP_lo as ATL.

Lemma mp_zrg408 : 0x10000 <= HeapS.x_got SY + 64 /\ HeapS.x_got SY + 64 + 0x1000 <= (@img_top (HeapS.top SY)).
Proof. ordf. pose proof (HeapS.x_got_rng SY). pose proof (HeapS.g___stack_chk_guard_rng SY). lia. Qed.

(** The read stage and errno between k2 and k5, from ORD's chains. *)
Lemma mp_lay : 0x10000 <= k2 /\ k2 <= PSTAGE /\ PSTAGE + 65536 <= RERRNO /\ RERRNO + 4 <= k5
  /\ k5 <= 0x7fff7f800000 /\ k2 <= RSTDERR /\ RSTDERR + 232 <= PSTAGE.
Proof. ordf. lia. Qed.

(** MW's segments at main's instance: the plain footprint [allF], the image box 0x10000 .. img_top (the box of
    HeapS's [_rng] facts), the stack above k5, and TRp's memcpy bundle from memcpy's contract. *)
Local Notation mwA f := (f segs 0x10000 (@img_top (HeapS.top SY)) k5 ZA (HeapS.s_open SY) (HeapS.s_malloc SY) PSTAGE
  (HeapS.s_memcpy SY) (HeapS.s_free SY) (HeapS.s_read SY) (HeapS.s_close SY) (HeapS.s_target_alloc_init SY)
  (HeapS.s_target_run SY) (HeapS.s_target_alloc_count SY) (HeapS.x_got SY + 64) d_424 (HeapS.s_fprintf SY) d_452
  d_480 (HeapS.s_fwrite_unlocked SY) d_568 d_596 d_628 (HeapS.s_exit SY) d_668 (HeapS.s_stderr SY) allF
  (proj1 CODE) (proj2 CODE) mp_zrg408 (HeapS.s_stderr_rng SY) mp_zimg (tg_zir SY) (fun _ _ _ _ _ _ => True)
  (tg_zbmc segs SY MCPY)).
Local Notation pres_rw := (tg_pres_rw segs SY k2 k5 mp_ordt).
Local Notation pres_bytes := (tg_pres_bytes segs SY k2 k5 mp_ordt).

Lemma mp_pdrv_agree : forall LB SP m m', pdrv_pres LB SP m m' ->
  SFW1_lemmasAnd2More.DrvAgree.magree segs (fun a => malloc_c.rmalloc.rclient_addr SY k2 k5 LB SP a
                                 /\ ~ AD_main_C_generalAnd6More.AsanOutputAndExit_general2.ADriver_iface.rin_ivs
                                   (driver_c.driver.pstdout_ivs SY)
                                   a) m m'.
Proof. intros LB SP m m' H a Ha [Hc Hx]. apply H; assumption. Qed.

Lemma mp_atx0_agree : forall (P : Z -> Prop) m m', SFW1_lemmasAnd2More.DrvAgree.magree segs P m m' ->
  (forall a, (PATX <= a < PATX + 40) \/ (PATX + 288 <= a < PATX + 296) -> P a) -> atx_cells0 m -> atx_cells0 m'.
Proof.
  intros P m m' AG HP [A1 A2]. split.
  - eapply rw_cells_magree; [exact AG| exact A1|]. intros a Ha. apply HP. cbn in Ha.
    unfold driver_c.driver.PATX in Ha. lia.
  - eapply rw_cells_magree; [exact AG| exact A2|]. intros a Ha. apply HP. cbn in Ha.
    unfold driver_c.driver.PATX in Ha. lia.
Qed.

Lemma mp_atxR_agree : forall (P : Z -> Prop) m m', SFW1_lemmasAnd2More.DrvAgree.magree segs P m m' ->
  (forall a, (PATX <= a < PATX + 40) \/ (PATX + 288 <= a < PATX + 296)
             \/ (HeapS.s_oft_in_callback SY <= a < HeapS.s_oft_in_callback SY + 1) -> P a) ->
  atx_cellsR m -> atx_cellsR m'.
Proof.
  intros P m m' AG HP [A1 A2]. split.
  - eapply tg_atxA_agree; [exact AG| | exact A1]. intros a Ha. apply HP. lia.
  - eapply rw_cells_magree; [exact AG| exact A2|]. intros a Ha. apply HP. cbn in Ha.
    unfold driver_c.driver.PAEF_INCB in Ha. lia.
Qed.

Lemma mp_trun0_agree : forall (P : Z -> Prop) m m', SFW1_lemmasAnd2More.DrvAgree.magree segs P m m' ->
  (forall a, (PIF <= a < PIF + 5) \/ (HeapS.x_got SY + 72 <= a < HeapS.x_got SY + 80)
             \/ (PATX <= a < PATX + 40) \/ (PATX + 288 <= a < PATX + 296) -> P a) ->
  trun_cells0 m -> trun_cells0 m'.
Proof.
  intros P m m' AG HP (A1 & A2 & A3). split; [| split].
  - eapply rw_cells_magree; [exact AG| exact A1|]. intros a Ha. apply HP. cbn in Ha.
    unfold driver_c.driver.PINIT_FLAG in Ha. lia.
  - eapply rw_cells_magree; [exact AG| exact A2|]. intros a Ha. apply HP. cbn in Ha.
    unfold driver_c.driver.PGOT_FUZZ_INIT in Ha. lia.
  - eapply mp_atx0_agree; [exact AG| | exact A3]. intros a Ha. apply HP. lia.
Qed.

Lemma mp_stderr_file0_wfile : forall m, stderr_file0 m -> stderr_wfile m.
Proof.
  rewrite KSWF. intros m H. exists (Z_to_bv 64 5), (wz 0), 0, 0, (repeat (Z_to_bv 8 0) 80).
  split; [exact H| reflexivity].
Qed.

Lemma mp_stderr_file0_wfile0 : forall m, stderr_file0 m -> stderr_wfile0 m.
Proof.
  rewrite KSWF0. intros m H. exists (Z_to_bv 64 5), (wz 0), 0, 0, (repeat (Z_to_bv 8 0) 80).
  split; [exact H|]. split; [reflexivity|]. split; [left; reflexivity| lia].
Qed.

(** The cells that main keeps through its run, over the contract's names. *)
Definition mp_RSTAT (TID : Z) (mm : mem) : Prop :=
  rw_cells segs mm (HeapS.s____environ SY + 8) [C8 (Z_to_bv 64 (HeapS.s____environ SY + 8));
    C8 (Z_to_bv 64 (HeapS.s____environ SY + 8)); C8 (Z_to_bv 64 (HeapS.s____environ SY + 8)); C8 (Z_to_bv 64 0);
    C4 (Z_to_bv 64 TID)]
  /\ rw_cells segs mm (HeapS.s_exit_exit_lock SY) [C4 (Z_to_bv 64 0)]
  /\ rw_cells segs mm (HeapS.g_stderr SY) [C8 (Z_to_bv 64 (HeapS.s_stderr SY)); C8 (Z_to_bv 64 (HeapS.s___fini SY))]
  /\ rw_cells segs mm (HeapS.s___fini SY) [C8 (Z_to_bv 64 (HeapS.s___do_fini SY))]
  /\ rw_cells segs mm (HeapS.s___do_fini___finalized SY) [C1 (Z_to_bv 8 0)]
  /\ rw_cells segs mm (HeapS.g___cxa_finalize SY) [C8 (Z_to_bv 64 (HeapS.s___cxa_finalize SY)); C8 (Z_to_bv 64 0)]
  /\ rw_cells segs mm (HeapS.s___dso_handle SY) [C8 (Z_to_bv 64 (HeapS.s___dso_handle SY))]
  /\ rw_cells segs mm (HeapS.s_ofl_lock SY + 8) [C8 (Z_to_bv 64 0)]
  /\ rw_cells segs mm (HeapS.s___stdin_used SY) [C8 (Z_to_bv 64 0)]
  /\ rw_cells segs mm (HeapS.s___stdout_used SY) [C8 (Z_to_bv 64 (HeapS.s___stdout_FILE SY))]
  /\ rw_cells segs mm (HeapS.s___stderr_used SY) [C8 (Z_to_bv 64 RSTDERR)]
  /\ rw_cells segs mm (HeapS.x_got SY + 64) [C8 (Z_to_bv 64 (HeapS.s_stderr SY))]
  /\ rw_cells segs mm (HeapS.s_stderr SY) [C8 (Z_to_bv 64 RSTDERR)].

Definition mp_rstat_addr (a : Z) : Prop :=
  (HeapS.s____environ SY + 8 <= a < HeapS.s____environ SY + 44)
  \/ (HeapS.s_exit_exit_lock SY <= a < HeapS.s_exit_exit_lock SY + 4)
  \/ (HeapS.g_stderr SY <= a < HeapS.g_stderr SY + 16) \/ (HeapS.s___fini SY <= a < HeapS.s___fini SY + 8)
  \/ (HeapS.s___do_fini___finalized SY <= a < HeapS.s___do_fini___finalized SY + 1)
  \/ (HeapS.g___cxa_finalize SY <= a < HeapS.g___cxa_finalize SY + 16)
  \/ (HeapS.s___dso_handle SY <= a < HeapS.s___dso_handle SY + 8)
  \/ (HeapS.s_ofl_lock SY + 8 <= a < HeapS.s_ofl_lock SY + 16)
  \/ (HeapS.s___stdin_used SY <= a < HeapS.s___stdin_used SY + 8)
  \/ (HeapS.s___stdout_used SY <= a < HeapS.s___stdout_used SY + 8)
  \/ (HeapS.s___stderr_used SY <= a < HeapS.s___stderr_used SY + 8)
  \/ (HeapS.x_got SY + 64 <= a < HeapS.x_got SY + 72) \/ (HeapS.s_stderr SY <= a < HeapS.s_stderr SY + 8).

(* [k]: the cell's place in [mp_rstat_addr], a nat *)
Local Ltac mp_sel k := lazymatch k with O => try left | S ?k' => right; mp_sel k' end.
Local Ltac mp_tr AG HP A k := eapply rw_cells_magree; [exact AG| exact A| intros a Ha; apply HP; unfold mp_rstat_addr;
  mp_sel k; cbn in Ha; lia].

Lemma mp_rstat_agree : forall TID (P : Z -> Prop) m m', SFW1_lemmasAnd2More.DrvAgree.magree segs P m m' ->
  (forall a, mp_rstat_addr a -> P a) -> mp_RSTAT TID m -> mp_RSTAT TID m'.
Proof.
  intros TID P m m' AG HP (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13). unfold mp_RSTAT.
  split; [mp_tr AG HP A1 0%nat|]. split; [mp_tr AG HP A2 1%nat|]. split; [mp_tr AG HP A3 2%nat|].
  split; [mp_tr AG HP A4 3%nat|]. split; [mp_tr AG HP A5 4%nat|]. split; [mp_tr AG HP A6 5%nat|].
  split; [mp_tr AG HP A7 6%nat|]. split; [mp_tr AG HP A8 7%nat|]. split; [mp_tr AG HP A9 8%nat|].
  split; [mp_tr AG HP A10 9%nat|]. split; [mp_tr AG HP A11 10%nat|]. split; [mp_tr AG HP A12 11%nat|].
  mp_tr AG HP A13 12%nat.
Qed.

Local Ltac unf_static := unfold malloc_c.rmalloc.rclient_addr, malloc_c.rmalloc.ralloc_static,
  malloc_c.rmalloc.RLIBC, malloc_c.rmalloc.RCTX, malloc_c_data.rmalloc.RERRNO, malloc_c.rmalloc.RSSP_GUARD,
  malloc_c.rmalloc.RGOT_SSP in *.

Lemma mp_rstat_heap_pres : forall TID LB SP m m', rheap_pres LB SP m m' -> mp_RSTAT TID m -> mp_RSTAT TID m'.
Proof.
  intros TID LB SP m m' HP. apply (mp_rstat_agree TID _ _ _ HP). intros a Ha. right; left.
  ordf. unfold mp_rstat_addr in Ha. unf_static. lia.
Qed.

Lemma mp_rstat_drv_pres : forall TID LB SP m m', pdrv_pres LB SP m m' -> mp_RSTAT TID m -> mp_RSTAT TID m'.
Proof.
  intros TID LB SP m m' HP. apply (mp_rstat_agree TID _ _ _ (mp_pdrv_agree _ _ _ _ HP)). intros a Ha.
  ordf. unfold mp_rstat_addr in Ha. split.
  - right; left. unf_static. lia.
  - cbn. unfold driver_c.driver.PINIT_FLAG, driver_c.driver.PATX. lia.
Qed.

Lemma mp_rstat_munch : forall TID W m m', munch W m m' -> wmono segs m m' ->
  (forall a, mp_rstat_addr a -> outside W a) -> mp_RSTAT TID m -> mp_RSTAT TID m'.
Proof.
  intros TID W m m' MU WM HW. apply (mp_rstat_agree TID _ _ _ (magree_of_munch _ _ _ _ MU WM)). exact HW.
Qed.

Lemma mp_stdout_munch : forall W m m' so, munch W m m' -> wmono segs m m' ->
  (forall a, (HeapS.s___stdout_FILE SY <= a < HeapS.s___stdout_FILE SY + 232)
             \/ (HeapS.s_ofl_lock SY + 32 <= a < HeapS.s_ofl_lock SY + 32 + 1024) -> outside W a) ->
  stdout_file m so -> stdout_file m' so.
Proof.
  intros W m m' so MU WM HW. apply (tg_stdout_agree _ _ _ _ _ _ (magree_of_munch _ _ _ _ MU WM)). exact HW.
Qed.

Lemma mp_stderr0_munch : forall W m m', munch W m m' -> wmono segs m m' ->
  (forall a, RSTDERR <= a < RSTDERR + 232 -> outside W a) -> stderr_file0 m -> stderr_file0 m'.
Proof. intros W m m' MU WM HW. apply (tg_stderr_agree _ _ _ _ _ (magree_of_munch _ _ _ _ MU WM)). exact HW. Qed.

Lemma mp_trun0_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> trun_cells0 m -> trun_cells0 m'.
Proof.
  intros LB SP m m' HP. apply (mp_trun0_agree _ _ _ HP). intros a Ha. right; left.
  ordf. pose proof (HeapS.x_got_rng SY). unf_static. lia.
Qed.

Lemma mp_atxR_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> atx_cellsR m -> atx_cellsR m'.
Proof.
  intros LB SP m m' HP. apply (mp_atxR_agree _ _ _ HP). intros a Ha. right; left. ordf. unf_static. lia.
Qed.

Lemma mp_atx0_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> atx_cells0 m -> atx_cells0 m'.
Proof.
  intros LB SP m m' HP. apply (mp_atx0_agree _ _ _ HP). intros a Ha. right; left. ordf. unf_static. lia.
Qed.

Section A.
Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (TID : Z).
Hypothesis VSP : driver_c.driver.dvalid_sp sp0 argv envp.
Local Notation usp0 := (bv_unsigned sp0).
Local Notation gpv := (Z_to_bv 64 (HeapS.x_gp SY)).
Local Notation tpv := (Z_to_bv 64 RATP).
Local Notation IMGB := (pimg sp0 argv envp uid hw draw).
Local Notation LO := (usp0 - k7).

Lemma mp_sp_facts : 0x7fff80000000 <= usp0 <= 0x800000000000 /\ usp0 mod 16 = 0 /\ ATOP = usp0 - 8388608.
Proof.
  destruct VSP as ((A & B & C) & HATOP & _). unfold sp_window_lo, sp_window_hi, stack_max_size in *.
  repeat split; lia.
Qed.

Local Ltac spf := pose proof mp_sp_facts as (SF1 & SF2 & SF3); ordf.

Definition mp_MFRAME (mm : mem) (j8 : list byte) (s7v s6v s5v s4v : word) : Prop :=
  rw_cells segs mm (usp0 + -128)
    [CB 8 j8; C8 s7v; C8 s6v; C8 s5v; C8 s4v; C8 (Z_to_bv 64 (envp_addr sp0 argv)); C8 (Z_to_bv 64 ZA);
     C8 (Z_to_bv 64 (argc argv)); C8 (Z_to_bv 64 (usp0 + 8)); C8 (Z_to_bv 64 ZB)].

Definition mp_BASE (mm : mem) : Prop :=
  stk segs mm LO (usp0 + -128) /\ mem_inv segs mm /\ mp_RSTAT TID mm /\ rauxv_ok mm usp0 /\ bytes_at segs mm usp0 IMGB
  /\ stderr_file0 mm /\ stdout_file mm stdout_init /\ trun_cells0 mm.

Lemma mp_IMGB_top : usp0 + Z.of_nat (length IMGB) <= 2^47.
Proof.
  destruct VSP as (_ & _ & _ & ROK). destruct (mp_pimg_end ipc phdrs sp0 argv envp uid hw draw ROK) as [PE TW].
  lia.
Qed.

Lemma mp_BASE_heap_pres : forall LB m m', mp_BASE m -> rheap_pres LB (usp0 + -128) m m' ->
  mem_inv segs m' -> stk segs m' LO (usp0 + -128) -> rauxv_ok m' usp0 -> mp_BASE m'.
Proof.
  intros LB m m' (ST & MI & RS & AUX & IMG & SE & SO & TR) HP MI' ST' AUX'.
  split; [exact ST'|]. split; [exact MI'|]. split; [eapply mp_rstat_heap_pres; [exact HP| exact RS]|].
  split; [exact AUX'|].
  split; [eapply pres_bytes; [exact HP| exact IMG| left; lia]|].
  split; [eapply (tg_stderr_pres segs SY k2 k5 mp_ordt ALN); [exact HP| exact SE]|].
  split; [eapply (tg_stdout_pres segs SY k2 k5 mp_ordt ALN); [exact HP| exact SO]|].
  eapply mp_trun0_heap_pres; [exact HP| exact TR].
Qed.

Definition mp_WOK (iv : Z * Z) : Prop :=
  (LO <= fst iv /\ snd iv <= usp0 + -128) \/ (fst iv = RERRNO /\ snd iv = RERRNO + 4)
  \/ (snd iv <= ATOP /\ (snd iv <= 0x10000 \/ k5 <= fst iv))
  \/ (PSTAGE <= fst iv /\ snd iv <= PSTAGE + 65536).

Lemma mp_WOK_outside : forall W a, Forall mp_WOK W ->
  (usp0 + -128 <= a \/ (0x10000 <= a < k5 /\ ~ (RERRNO <= a < RERRNO + 4) /\ ~ (PSTAGE <= a < PSTAGE + 65536))) ->
  outside W a.
Proof.
  spf. induction W as [|[lo1 hi1] W IH]; intros a HW Ha; cbn; [exact I|].
  inversion HW as [|x l H1 H2]; subst. split; [| apply IH; assumption].
  unfold mp_WOK in H1. cbn [fst snd] in H1. lia.
Qed.

Lemma mp_BASE_munch : forall W m m', mp_BASE m -> Forall mp_WOK W -> munch W m m' -> wmono segs m m' ->
  mem_inv segs m' -> stk segs m' LO (usp0 + -128) -> mp_BASE m'.
Proof.
  intros W m m' (ST & MI & RS & AUX & IMG & SE & SO & TR) HW MU WM MI' ST'. pose proof mp_IMGB_top as IL. spf.
  pose proof (HeapS.x_got_rng SY) as XR.
  split; [exact ST'|]. split; [exact MI'|].
  split; [eapply mp_rstat_munch; [exact MU| exact WM| intros a Ha; apply mp_WOK_outside; [exact HW|
    unfold mp_rstat_addr in Ha; lia]| exact RS]|].
  split.
  { eapply KAUX; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact HW]. intros [lo1 hi1] H. unfold mp_WOK in H. cbn [fst snd] in *. lia. }
  split.
  { eapply bytes_at_magree; [eapply magree_of_munch; [exact MU| exact WM]| exact IMG|]. intros a Ha. cbn.
    apply mp_WOK_outside; [exact HW| left; lia]. }
  split.
  { eapply mp_stderr0_munch; [exact MU| exact WM| | exact SE]. intros a Ha. apply mp_WOK_outside; [exact HW| lia]. }
  split.
  { eapply mp_stdout_munch; [exact MU| exact WM| | exact SO]. intros a Ha. apply mp_WOK_outside; [exact HW| lia]. }
  eapply mp_trun0_agree; [eapply magree_of_munch; [exact MU| exact WM]| | exact TR]. intros a Ha. cbn.
  apply mp_WOK_outside; [exact HW| lia].
Qed.

Lemma mp_RHEAP_munchW : forall s LB W m m', Forall mp_WOK W -> munch W m m' -> wmono segs m m' ->
  (forall iv, In iv W -> snd iv <= ATOP -> (snd iv <= 0x10000 \/ k5 <= fst iv) ->
              exists b, In b LB /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) ->
  RHEAP s LB m -> RHEAP s LB m'.
Proof.
  intros s LB W m m' HW MU WM HB HP. spf.
  eapply KFR; [exact HP| exact MU| exact WM|].
  apply Forall_forall. intros [lo1 hi1] Hin. pose proof (proj1 (Forall_forall _ _) HW _ Hin) as H.
  unfold mp_WOK in H. cbn [fst snd] in *.
  destruct H as [H|[H|[H|H]]].
  - apply KWA. cbn. lia.
  - apply KWS. cbn. lia.
  - apply KWB. apply (HB (lo1, hi1)); [exact Hin| cbn; lia| cbn; lia].
  - apply KWS. cbn. lia.
Qed.

Definition mp_P1 (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (fc : bv 32) (mm : mem)
         (j8 : list byte),
    ms = MS (mkR (Z_to_bv 64 ZB) (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2
                 (Z_to_bv 64 2) (Z_to_bv 64 2) (Z_to_bv 64 2) (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (envp_addr sp0 argv))
                 a3 a4 a5 a6 a7 (Z_to_bv 64 ZA) (Z_to_bv 64 (envp_addr sp0 argv)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            bvmap_empty (Z_to_bv 64 (ZA + 48)) fc None mm (seg_rom segs)
    /\ mp_MFRAME mm j8 s7 s6 s5 s4 /\ mp_BASE mm /\ RHEAP (ps_init (reservedZ segs) ATOP) [] mm
    /\ rw_cells segs mm RERRNO [C4 (Z_to_bv 64 0)] /\ frm0 fc /\ STG mm.

Lemma mp_pat_exit_intro : forall (code : Z) (s : PState) (LB : list block) (SP : Z)
    (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
  stk segs m lo SP -> lo <= SP - 176 -> k5 <= lo -> 0 <= SP < 2^47 ->
  mp_RSTAT TID m -> RHEAP s LB m -> stdout_file m (ps_so s) -> stderr_file m -> mem_inv segs m ->
  atx_cells0 m \/ atx_cellsR m -> 0 < TID < 4194304 ->
  pat_exit code s (MS (mkR ra (Z_to_bv 64 SP) gp tpv t0 t1 t2 s0 s1 (Z_to_bv 64 code) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                           s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (HeapS.s_exit SY)) fc None m (seg_rom segs)).
Proof.
  intros until lo. intros ST LOS LOLO SPR (TD & EXL & GF & FA & FIN & GCX & DSO & OFL & SIN & SOU & SEU & _ & _) HP SOF
    SEF MI ATX HT.
  destruct (KLH _ _ _ HP) as (cdt & thr & sec & tm1 & LC).
  pose proof (KSSP _ _ _ HP) as [G1 G2].
  unfold driver_c.driver.pat_exit. do 33 eexists.
  exists m, lo, TID, (Z_to_bv 64 (HeapS.s____environ SY + 8)), (Z_to_bv 64 (HeapS.s____environ SY + 8)),
    (Z_to_bv 64 (HeapS.s____environ SY + 8)), (Z_to_bv 64 0), CAN.
  exists cdt, thr, sec, tm1.
  split; [cbv delta [mkR]; reflexivity|]. rewrite !unsigned_lit by lia. split; [exact ST|]. split; [exact TD|]. split;
    [exact EXL|].
  split; [exact GF|]. split; [exact FA|]. split; [exact FIN|]. split; [exact GCX|]. split; [exact DSO|].
  split; [exact LC|]. split; [exact ATX|]. split; [exact OFL|]. split; [exact SIN|]. split; [exact SOU|].
  split; [exact SEU|]. split; [exact SOF|]. split; [exact SEF|]. split; [exact G1|]. split; [exact G2|].
  split; [exact MI|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HT|]. lia.
Qed.

(** At main's epilogue [ZA + 508] with the frame [mp_MFRAME]: main returns into the start-up stage, which calls exit
    with main's status. *)
Lemma mp_main_return : forall (code : Z) (s : PState) (LB : list block)
    (x1 t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (j8 : list byte) (s7v s6v s5v s4v : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mp_MFRAME m j8 s7v s6v s5v s4v -> stk segs m LO (usp0 + -128) ->
  mp_RSTAT TID m -> RHEAP s LB m -> stdout_file m (ps_so s) -> stderr_file m -> mem_inv segs m ->
  atx_cells0 m \/ atx_cellsR m -> 0 < TID < 4194304 ->
  evtF segs allF (pat_exit code s)
    (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2 (Z_to_bv 64 code) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
             s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (ZA + 508)) fc None m (seg_rom segs)).
Proof.
  intros until m. intros FR ST RS HP SOF SEF MI ATX HT. spf. unfold mp_MFRAME in FR.
  replace (usp0 + -128) with (bv_unsigned (Z_to_bv 64 (usp0 + -48)) + -80) in FR, ST |- * by
    (rewrite unsigned_lit by lia; lia).
  eapply (mwA P12w.mw_ret); [exact FR| exact ST| rewrite unsigned_lit by lia; lia| lia|
    apply rng_allF; rewrite ?unsigned_lit by lia; lia|].
  intros ST'. rewrite unsigned_lit in ST' by lia.
  apply (P12w.mw_st2 segs ZB (HeapS.s_exit SY) allF (proj1 CODE2) (proj2 CODE2)).
  apply evtF_done. eapply mp_pat_exit_intro; [exact ST'| lia| lia| lia| exact RS| exact HP| exact SOF| exact SEF|
    exact MI| exact ATX| exact HT].
Qed.

(** At [ZA + 612] or [ZA + 648] after a diagnostic: exit with status 2. *)
Lemma mp_exit2_tail : forall (s : PState) (LB : list block) (k : Z)
    (x1 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  k = 612 \/ k = 648 ->
  stk segs m LO (usp0 + -128) ->
  mp_RSTAT TID m -> RHEAP s LB m -> stdout_file m (ps_so s) -> stderr_file m -> mem_inv segs m ->
  atx_cells0 m \/ atx_cellsR m -> 0 < TID < 4194304 ->
  evtF segs allF (pat_exit 2 s)
    (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6)
        F (ret_pc (Z_to_bv 64 (ZA + k))) fc None m (seg_rom segs)).
Proof.
  intros until m. intros HK ST RS HP SOF SEF MI ATX HT. spf.
  apply (mwA P12w.mw_exit2); [exact HK|].
  apply evtF_done. eapply mp_pat_exit_intro; [exact ST| lia| lia| lia| exact RS| exact HP| exact SOF| exact SEF|
    exact MI| exact ATX| exact HT].
Qed.

End A.

Local Notation pat_main := (driver_c.driver.pat_main segs SY k2 k5 k7 ipc phdrs).

Section A2.
Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw).
Hypothesis VSP : driver_c.driver.dvalid_sp sp0 argv envp.
Hypothesis HSEC : SECRET = InitMem.draw_secret draw.
Hypothesis VARGV : valid_argv argv.
Local Notation usp0 := (bv_unsigned sp0).
Local Notation gpv := (Z_to_bv 64 (HeapS.x_gp SY)).
Local Notation tpv := (Z_to_bv 64 RATP).
Local Notation BASE TID := (mp_BASE sp0 argv envp uid hw draw TID).
Local Notation MFRAME := (mp_MFRAME sp0 argv).
Local Ltac spf := pose proof (mp_sp_facts sp0 argv envp VSP) as (SF1 & SF2 & SF3); ordf.

(** From main's entry to the test of argc at [ZA + 44]: the frame, and the cells that the run keeps. *)
Lemma mp_to_test : forall (ms : machine_state) (Q : machine_state -> Prop),
  pat_main sp0 argv envp uid hw draw CAN ms ->
  (forall (TID : Z) (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (mm : mem) (j8 : list byte),
      0 < TID < 4194304 ->
      MFRAME mm j8 s7 s6 s5 s4 -> BASE TID mm -> RHEAP (ps_init (reservedZ segs) ATOP) [] mm ->
      rw_cells segs mm RERRNO [C4 (Z_to_bv 64 0)] -> STG mm ->
      evtF segs allF Q (MS (mkR (Z_to_bv 64 ZB) (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2
                        (Z_to_bv 64 2) (Z_to_bv 64 (argc argv)) (Z_to_bv 64 (argc argv)) (Z_to_bv 64 (usp0 + 8))
                        (Z_to_bv 64 (envp_addr sp0 argv)) a3 a4 a5 a6 a7
                        (Z_to_bv 64 ZA) (Z_to_bv 64 (envp_addr sp0 argv)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      bvmap_empty (Z_to_bv 64 (ZA + 44)) (Z_to_bv 32 0) None mm (seg_rom segs))) ->
  evtF segs allF Q ms.
Proof.
  intros ms Q AM K.
  destruct AM as (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6
    & t & P0 & pg & m & -> & MI & ST & TD & ERR & TLS & LIBC1 & LIBC2 & MTLS & SYSI & PROG & HWCAP & ENV & DSS & GUARD
    & GOT0 & GOTM & GCX & G28 & G38 & G50 & GOTG & GF & IA & FA & GD0 & INI & FIN & EXL & SOU & SEU & SIN & OFL & SOF
    & SEF & IMG & IMGW & HP0 & NONE & HT).
  spf. pose proof (mp_IMGB_top sp0 argv envp uid hw draw VSP) as IL.
  pose proof (KHI sp0 argv envp m NONE LIBC1 LIBC2 GOTG GUARD MI) as [HP0i AUXC].
  pose proof (KAUXI sp0 argv envp uid hw draw m NONE LIBC1 LIBC2 GOTG GUARD MI IMG HSEC (proj1 (proj2 VSP))
    (proj2 (proj2 (proj2 VSP)))) as AI.
  pose proof (KTR0 m NONE) as TR0. pose proof (KDSO m NONE) as DSO. pose proof (KSE0 m NONE) as SE.
  pose proof (KSTGI m NONE) as STG0.
  clear TLS MTLS SYSI PROG HWCAP ENV DSS GOT0 GOTM G38 G50 IA INI IMGW HP0 NONE.
  eapply (mwA P12w.mw_pro); [rewrite unsigned_lit by lia; exact ST| exact MI| lia| rewrite unsigned_lit by lia; lia|
    apply rng_allF; rewrite ?unsigned_lit by lia; lia|].
  intros m1 j8 FR ST1 MU WM MI1. rewrite unsigned_lit in FR, ST1, MU |- * by lia.
  replace (usp0 + -48 + -80) with (usp0 + -128) in FR, ST1 |- * by lia.
  replace (usp0 + -48 - 80) with (usp0 - 128) in MU by lia.
  pose proof (magree_of_munch segs _ _ _ MU WM) as AG.
  assert (OUT : forall a, (a < usp0 - 128 \/ usp0 + -48 <= a) ->
                          (fun a0 : Z => outside [(usp0 - 128, usp0 + -48)] a0) a)
    by (intros a Ha; cbn; lia).
  apply (K t t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 m1 j8 HT).
  - exact FR.
  - split; [exact ST1|]. split; [exact MI1|].
    split. { eapply (mp_rstat_agree t _ _ _ AG); [intros a Ha; apply OUT; unfold mp_rstat_addr in Ha; lia|].
             split; [exact TD|]. split; [exact EXL|]. split; [exact GF|]. split; [exact FA|]. split; [exact FIN|].
             split; [exact GCX|]. split; [exact DSO|]. split; [exact OFL|]. split; [exact SIN|]. split; [exact SOU|].
             split; [exact SEU|]. split; [exact G28| exact GD0]. }
    split. { eapply KAUX; [exact AI| exact MU| exact WM|]. constructor; [| constructor]. cbn [fst snd]. lia. }
    split. { eapply bytes_at_magree; [exact AG| exact IMG| intros a Ha; apply OUT; lia]. }
    split. { eapply (tg_stderr_agree _ _ _ _ _ AG); [intros a Ha; apply OUT; lia| exact SE]. }
    split. { eapply (tg_stdout_agree _ _ _ _ _ _ AG); [intros a Ha; apply OUT; lia| exact SOF]. }
    eapply (mp_trun0_agree _ _ _ AG); [intros a Ha; apply OUT; pose proof (HeapS.x_got_rng SY); lia| exact TR0].
  - eapply KFR; [exact HP0i| exact MU| exact WM|]. constructor; [| constructor]. apply KWA. cbn [fst]. lia.
  - eapply rw_cells_magree; [exact AG| exact ERR| intros a Ha; apply OUT; cbn in Ha; lia].
  - rewrite KSTG in STG0 |- *. destruct STG0 as [sj SJ]. exists sj.
    eapply rw_cells_magree; [exact AG| exact SJ| intros a Ha; apply OUT; cbn in Ha; lia].
Qed.

(** With two arguments: on to [ZA + 48]. *)
Lemma mp_to_P1 : forall (arg0 arg1 : list byte) (ms : machine_state) (Q : machine_state -> Prop),
  argv = [arg0; arg1] -> pat_main sp0 argv envp uid hw draw CAN ms ->
  (forall TID ms', 0 < TID < 4194304 -> mp_P1 sp0 argv envp uid hw draw TID ms' -> evtF segs allF Q ms') ->
  evtF segs allF Q ms.
Proof.
  intros arg0 arg1 ms Q EARGV AM K.
  eapply mp_to_test; [exact AM|]. intros TID t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 mm j8 HT FR
    BA HP ERR SJ.
  unfold argc. rewrite EARGV. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]. rewrite <- EARGV.
  apply (mwA P12w.mw_argc2).
  apply (K TID); [exact HT|].
  unfold mp_P1. do 20 eexists. exists (Z_to_bv 32 0), mm, j8. split; [cbv delta [mkR]; reflexivity|].
  split; [exact FR|]. split; [exact BA|]. split; [exact HP|]. split; [exact ERR|].
  split; [reflexivity| exact SJ].
Qed.

(** With another number of arguments: the usage diagnostic, then exit with status 2. *)
Lemma mp_usage : forall ms, pat_main sp0 argv envp uid hw draw CAN ms -> Z.of_nat (length argv) <> 2 ->
  RSimAnd8More.CMonad.implMC segs (CRSimAnd7More.DriverC.main_model Prog.io raw_malloc raw_free
    (driver_c.driver.PREAD_STAGE SY) Prog.alloc_init
                CRSimAnd7More.ProgC.runC Prog.alloc_count (argv_Z argv))
        (ps_init (reservedZ segs) ATOP) (fun code s' ms' => pat_exit code s' ms') ms.
Proof.
  intros ms AM HARGC.
  unfold CRSimAnd7More.DriverC.main_model. unfold argv_Z at 1. rewrite length_map.
  replace (Z.of_nat (length argv) =? 2) with false by (symmetry; apply Z.eqb_neq; exact HARGC). cbn [negb].
  apply RSimAnd8More.CMonad.implMC_lift.
  change (implM segs (io_diag Prog.io (DUsage (nth 0 (argv_Z argv) []));;; mret 2) (ps_init (reservedZ segs) ATOP)
    (fun code s' ms' => pat_exit code s' ms') ms).
  apply tg_implM_evtF.
  eapply mp_to_test; [exact AM|]. intros TID t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 mm j8 HT FR
    BA HP ERR _.
  spf. pose proof (mp_IMGB_top sp0 argv envp uid hw draw VSP) as IL.
  pose proof BA as (ST & MI & RS & AUX & IMG & SE & SO & TR).
  pose proof RS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G28 & GD0).
  pose proof VSP as (_ & _ & _ & ROK).
  destruct VARGV as (ARGC & _ & ARGLEN & NONUL & _).
  destruct argv as [|arg0 argv'] eqn:EARGV; [cbn in ARGC; lia|]. rewrite <- EARGV in *.
  destruct (mp_argv_cstring segs ipc phdrs sp0 argv envp uid hw draw ROK mm IMG 0 arg0
    ltac:(rewrite EARGV; reflexivity)) as (p0 & slack0 & HP0 & P0LO & P0HI & STR0 & SLK0).
  pose proof (mp_str_base_lo sp0 argv envp ROK) as SBL. unfold argc, envc in SBL.
  pose proof (mp_argv_ptrs segs ipc phdrs sp0 argv envp uid hw draw ROK mm IMG) as ARGVP.
  assert (A0NN : ~ In (Z_to_bv 8 0) arg0) by (rewrite EARGV in NONUL; inversion NONUL; assumption).
  assert (A0LEN : Z.of_nat (length arg0) <= 131071) by (rewrite EARGV in ARGLEN; inversion ARGLEN; assumption).
  pose proof (u64ro_read segs mm (usp0 + 8) (argv_ptrs RL_top argv envp RL_execfn ++ [Z_to_bv 64 0]) 0 (Z_to_bv 64 p0)
    (Z_to_bv 64 (usp0 + 8)) ARGVP
    ltac:(rewrite nth_error_app1 by (rewrite argv_ptrs_length, EARGV; cbn; lia); exact HP0)
    ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  unfold argc in *.
  eapply (mwA P12w.mw_usage); [lia| exact HARGC| reflexivity| exact G28| exact GD0| exact RD|
    apply rng_allF; lia|].
  clear RD. apply evtF_done.
  eapply implM_bind.
  { eapply (FPR (DUsage (nth 0 (argv_Z argv) []))) with (lo := usp0 - k7) (canary := CAN);
      [exact FWX| exact SWF| apply mp_stderr_file0_wfile; exact SE| reflexivity| | rewrite unsigned_lit by lia; exact ST
      | rewrite unsigned_lit by lia; lia| lia| rewrite unsigned_lit by lia; lia
      | apply (KSSP _ _ _ HP)| exact MI| reflexivity].
    rewrite KDA. cbv beta iota. split; [reflexivity|]. exists slack0.
    rewrite EARGV. cbn [argv_Z map nth]. rewrite unsigned_lit by lia.
    unfold F_fmt_fp_lib.zb. rewrite zbytes_map_unsigned'. unfold zlength. rewrite !length_map.
    split; [exact STR0|]. split; [apply map_unsigned_pos; exact A0NN|]. split; [lia|].
    split; [unfold FmtFpAnd2More.FmtFp.INT_MAX; lia|]. split; [right; rewrite unsigned_lit by lia; lia|]. split; [lia|].
      lia. }
  cbv beta. intros [] st' ms' PO. rewrite KFPP in PO.
  destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m2 & -> & MUc
    & WMc & MI2 & FRM2 & FEQ & ST2 & SEW & SSP2 & ->).
  rewrite !unsigned_lit in MUc, ST2 by lia.
  pose proof (magree_of_munch segs _ _ _ MUc WMc) as AG.
  apply implM_ret. apply (evtF_evt segs allF).
  apply (mwA P12w.mw_j436).
  unfold mp_MFRAME in FR.
  apply (rw_cells_magree segs _ _ _ _ _ AG) in FR; [| intros a Ha; cbn in Ha |- *; lia].
  eapply (mp_main_return sp0 argv envp TID VSP 2 (ps_init (reservedZ segs) ATOP) []).
  - unfold mp_MFRAME. exact FR.
  - exact ST2.
  - eapply (mp_rstat_agree TID _ _ _ AG); [intros a Ha; cbn; unfold mp_rstat_addr in Ha; lia| exact RS].
  - eapply KFR; [exact HP| exact MUc| exact WMc|].
    constructor; [apply KWA; cbn [fst]; lia|]. constructor; [| constructor].
    apply KWS. cbn [fst snd]. lia.
  - cbn [ps_so ps_init]. eapply (tg_stdout_agree _ _ _ _ _ _ AG); [intros a Ha; cbn; lia| exact SO].
  - apply KWF. exact SEW.
  - exact MI2.
  - left. eapply (mp_atx0_agree _ _ _ AG); [intros a Ha; cbn; lia| exact (proj2 (proj2 TR))].
  - exact HT.
Qed.

End A2.

(** The read buffer, over the contract's names. *)
Definition mp_BUF (mm : mem) (s : PState) (bufp : bptr) (A cap : Z) (DATA junk : list byte) : Prop :=
  RHEAP s [(bufp, A, cap)] mm /\ ps_fa s = tt /\ ps_so s = stdout_init
  /\ rw_cells segs mm A [CB (length DATA) DATA; CB (Z.to_nat (cap - Z.of_nat (length DATA))) junk]
  /\ (65536 <= cap <= MAX_INPUT /\ exists k, 0 <= k /\ cap = 2 ^ k) /\ Z.of_nat (length DATA) <= cap
  /\ malloc_c_data.rmalloc_2.rblock_range k5 A cap.

(** One read of the loop, after the growth. *)
Definition mp_rd_read_part (fd : Z) (path : list Z) (st1 : rd_st (ptr:=bptr))
    : M PState (rd_st + rd_result (ptr:=bptr)) :=
  let len := zlength (rd_content st1) in
  let want0 := rd_cap st1 - len in
  let cnt := if 65536 <? want0 then 65536 else want0 in
  a <- msys (NRead fd (driver_c.driver.PREAD_STAGE SY) cnt) (dec_read (driver_c.driver.PREAD_STAGE SY) cnt) ;;
  match a with
  | RdErr _ => io_diag Prog.io (DReadError path) ;;; mret (inr RdExit)
  | RdData bs =>
      if (length bs =? 0)%nat then mret (inr (RdDone (rd_buf st1) (rd_content st1)))
      else mret (inl (mkRd (rd_buf st1) (rd_cap st1) (rd_content st1 ++ u8s_of_bytes bs)))
  end.

(** The loop's body after its test found the buffer full. *)
Definition mp_after_test (fd : Z) (path : list Z) (st : rd_st (ptr:=bptr)) : M PState (rd_st + rd_result (ptr:=bptr)) :=
  g <- (if MAX_INPUT <=? rd_cap st then io_diag Prog.io DTooBig ;;; mret None
        else nb <- raw_malloc (rd_cap st * 2) ;;
             match nb with
             | None => io_diag Prog.io DOom ;;; mret None
             | Some nb' => raw_free (rd_buf st) ;;; mret (Some (mkRd nb' (rd_cap st * 2) (rd_content st)))
             end) ;;
  match g with None => mret (inr RdExit) | Some st1 =>
       let want0 := rd_cap st1 - zlength (rd_content st) in
       let cnt := if 65536 <? want0 then 65536 else want0 in
       a <- msys (NRead fd (driver_c.driver.PREAD_STAGE SY) cnt) (dec_read (driver_c.driver.PREAD_STAGE SY) cnt) ;;
       match a with
       | RdErr _ => io_diag Prog.io (DReadError path) ;;; mret (inr RdExit)
       | RdData bs =>
           if (length bs =? 0)%nat then mret (inr (RdDone (rd_buf st1) (rd_content st1)))
           else mret (inl (mkRd (rd_buf st1) (rd_cap st1) (rd_content st1 ++ u8s_of_bytes bs)))
       end end.

(** Main after read_all. *)
Definition mp_main_tail (buf : bptr) (cw cfg : Z) (payload : list Z) : RSimAnd8More.CMonad.MC PState Z :=
  RSimAnd8More.CMonad.cmbind (CRSimAnd7More.ProgC.runC cfg payload) (fun status =>
  RSimAnd8More.CMonad.cmbind (RSimAnd8More.CMonad.clift (if Z.testbit cw 15 then
                n <- Prog.alloc_count ;; mret (if n <? COUNT_MAX then n else COUNT_MAX)
              else mret status)) (fun status' =>
  RSimAnd8More.CMonad.cmbind (RSimAnd8More.CMonad.clift (raw_free buf)) (fun _ =>
  RSimAnd8More.CMonad.cmret status'))).

Definition mp_main_rest (buf : bptr) (content : list Z) : RSimAnd8More.CMonad.MC PState Z :=
  let len := zlength content in
  if len <? HDR_MIN then RSimAnd8More.CMonad.clift (io_diag Prog.io DShortHdr ;;; raw_free buf ;;; mret 2)
  else
    let cfg_word := le16 content in
    let config_len := Z.land cfg_word 0x7fff in
    if len <? HDR_MIN + config_len then RSimAnd8More.CMonad.clift (io_diag Prog.io DCfgOverrun ;;; raw_free buf ;;; mret
      2)
    else
      let bitmap := le32 (skipn (Z.to_nat (2 + config_len)) content) in
      let payload := skipn (Z.to_nat (6 + config_len)) content in
      let cfg := if 0 <? config_len then znth content 2 else 0 in
      RSimAnd8More.CMonad.cmbind (RSimAnd8More.CMonad.clift (Prog.alloc_init bitmap)) (fun _ => mp_main_tail buf
        cfg_word cfg payload).

Lemma mp_wfile0_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> stderr_wfile0 m -> stderr_wfile0 m'.
Proof.
  intros LB SP m m' HP H. rewrite KSWF0 in H |- *. destruct H as (flags & mode & e & wend & tail & H1 & H2).
  exists flags, mode, e, wend, tail. split; [| exact H2].
  eapply pres_rw; [exact HP| exact H1|]. ordf. pose proof mp_lay. rewrite tg_fc_size. apply tg_client; lia.
Qed.

Section B.
Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (arg0 arg1 : list byte)
  (TID : Z) (J8 : list byte) (S4 S5 S6 S7 S8 S9 S10 S11 : word).
Hypothesis VSP : driver_c.driver.dvalid_sp sp0 argv envp.
Hypothesis VARGV : valid_argv argv.
Hypothesis EARGV : argv = [arg0; arg1].
Hypothesis HT : 0 < TID < 4194304.
Local Notation usp0 := (bv_unsigned sp0).
Local Notation gpv := (Z_to_bv 64 (HeapS.x_gp SY)).
Local Notation tpv := (Z_to_bv 64 RATP).
Local Notation LO := (usp0 - k7).
Local Notation BASE := (mp_BASE sp0 argv envp uid hw draw TID).
Local Notation FRAME mm := (mp_MFRAME sp0 argv mm J8 S7 S6 S5 S4).
Local Ltac spf := pose proof (mp_sp_facts sp0 argv envp VSP) as (SF1 & SF2 & SF3); ordf;
  pose proof mp_lay as (LY0 & LY1 & LY2 & LY3 & LY4 & LY5 & LY6).

(* Main's state with its frame at [usp0 - 128]: s0 = 2 and s8 .. s11 untouched. *)
Local Notation GST pcw x1 t0 t1 t2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
  (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2 (Z_to_bv 64 2) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
      F pcw fc None mm (seg_rom segs)).

(** A diagnostic by fprintf at its call (returning to [ZA + 612]), then exit with status 2. *)
Lemma mp_fprintf_exit : forall (d : diag_msg) {R} (K : M PState R) (Q : R -> PState -> machine_state -> Prop)
    (s : PState) (LB : list block) t0 t1 t2 x9 (a1v a2v : word) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5
    t6 (F : bvmap 5 word) (fc : bv 32) (mm : mem),
  diag_args d mm a1v a2v LO (usp0 + -128) ->
  BASE mm -> RHEAP s LB mm -> ps_so s = stdout_init -> frm0 fc ->
  (forall ms', pat_exit 2 s ms' -> implM segs K s Q ms') ->
  implM segs (s_diag d ;;; K) s Q
    (GST (Z_to_bv 64 (HeapS.s_fprintf SY)) (Z_to_bv 64 (ZA + 612)) t0 t1 t2 x9 (Z_to_bv 64 RSTDERR) a1v a2v x13 x14
         x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm).
Proof.
  intros until mm. intros DA BA HP SO FRM HK. spf.
  pose proof BA as (ST & MI & RS & AUX & IMG & SE & SOF & TR).
  eapply implM_bind.
  { eapply (FPR d) with (lo := LO) (canary := CAN);
      [exact FWX| exact SWF| apply mp_stderr_file0_wfile; exact SE| reflexivity| rewrite unsigned_lit by lia; exact DA
      | rewrite unsigned_lit by lia; exact ST| rewrite unsigned_lit by lia; lia| lia| rewrite unsigned_lit by lia; lia
      | apply (KSSP _ _ _ HP)| exact MI| exact FRM]. }
  cbv beta. intros [] st' ms' PO. rewrite KFPP in PO.
  destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m2 & -> & MUc
    & WMc & MI2 & FRM2 & FEQ & ST2 & SEW & SSP2 & ->).
  rewrite !unsigned_lit in MUc, ST2 by lia.
  pose proof (magree_of_munch segs _ _ _ MUc WMc) as AG.
  eapply implM_evt; [| intros ms'' H; apply HK; exact H].
  apply (evtF_evt segs allF).
  eapply (mp_exit2_tail sp0 argv envp TID VSP s LB 612); [left; reflexivity| exact ST2| | | | | exact MI2| | exact HT].
  - eapply (mp_rstat_agree TID _ _ _ AG); [intros a Ha; cbn; unfold mp_rstat_addr in Ha; lia| exact RS].
  - eapply KFR; [exact HP| exact MUc| exact WMc|].
    constructor; [apply KWA; cbn [fst]; lia|]. constructor; [| constructor]. apply KWS. cbn [fst snd]. lia.
  - rewrite SO. eapply (tg_stdout_agree _ _ _ _ _ _ AG); [intros a Ha; cbn; lia| exact SOF].
  - apply KWF. exact SEW.
  - left. eapply (mp_atx0_agree _ _ _ AG); [intros a Ha; cbn; lia| exact (proj2 (proj2 TR))].
Qed.

Lemma mp_kro : ro_bytes_b segs d_628 (zbytes s_oom) = true /\ ro_bytes_b segs d_452 (zbytes s_short) = true
  /\ ro_bytes_b segs d_480 (zbytes s_over) = true.
Proof.
  pose proof KRO as H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. split; [exact H1|].
  split; [exact H2| exact H3].
Qed.

(** The "out of memory" message by fwrite at its call (returning to [ZA + 648]), then exit with status 2. *)
Lemma mp_fwrite_exit : forall {R} (K : M PState R) (Q : R -> PState -> machine_state -> Prop) (s : PState)
    (LB : list block) t0 t1 t2 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32)
    (mm : mem),
  BASE mm -> RHEAP s LB mm -> ps_so s = stdout_init ->
  (forall ms', pat_exit 2 s ms' -> implM segs K s Q ms') ->
  implM segs (s_diag DOom ;;; K) s Q
    (GST (Z_to_bv 64 (HeapS.s_fwrite_unlocked SY)) (Z_to_bv 64 (ZA + 648)) t0 t1 t2 x9 (Z_to_bv 64 d_628)
         (Z_to_bv 64 19) (Z_to_bv 64 1) (Z_to_bv 64 RSTDERR) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc
         mm).
Proof.
  intros until mm. intros BA HP SO HK. spf. pose proof mp_kro as (KR1 & _ & _).
  pose proof BA as (ST & MI & RS & AUX & IMG & SE & SOF & TR).
  cbn [s_diag]. change (concat pieces_oom) with s_oom.
  eapply implM_bind.
  { eapply FWR with (lo := LO) (canary := CAN) (s := s_oom);
      [exact TOW| apply mp_stderr_file0_wfile0; exact SE
      | rewrite unsigned_lit by lia; apply ro_bytes_at; [exact MI| lia| rewrite zbytes_length; cbn; lia
        | apply (ro_bytes_b_sound segs); exact KR1]
      | exact mp_soom_range
      | rewrite mp_soom_len; lia| reflexivity| reflexivity| reflexivity
      | rewrite unsigned_lit by lia; exact ST
      | rewrite unsigned_lit by lia; lia| lia
      | rewrite unsigned_lit by lia; lia
      | rewrite !unsigned_lit by lia; rewrite mp_soom_len; lia
      | rewrite !unsigned_lit by lia; rewrite mp_soom_len; lia
      | rewrite !unsigned_lit by lia; rewrite mp_soom_len; lia
      | apply (KSSP _ _ _ HP)| exact MI]. }
  cbv beta. intros [] st' ms' PO. rewrite KFWP in PO.
  destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MUc & WMc & MI2
    & ST2 & SEW & SSP2 & ->).
  rewrite !unsigned_lit in MUc, ST2 by lia.
  pose proof (magree_of_munch segs _ _ _ MUc WMc) as AG.
  eapply implM_evt; [| intros ms'' H; apply HK; exact H].
  apply (evtF_evt segs allF).
  eapply (mp_exit2_tail sp0 argv envp TID VSP s LB 648); [right; reflexivity| exact ST2| | | | | exact MI2| | exact HT].
  - eapply (mp_rstat_agree TID _ _ _ AG); [intros a Ha; cbn; unfold mp_rstat_addr in Ha; lia| exact RS].
  - eapply KFR; [exact HP| exact MUc| exact WMc|].
    constructor; [apply KWA; cbn [fst]; lia|]. constructor; [| constructor]. apply KWS. cbn [fst snd]. lia.
  - rewrite SO. eapply (tg_stdout_agree _ _ _ _ _ _ AG); [intros a Ha; cbn; lia| exact SOF].
  - apply KW0F. exact SEW.
  - left. eapply (mp_atx0_agree _ _ _ AG); [intros a Ha; cbn; lia| exact (proj2 (proj2 TR))].
Qed.

(** The diagnostics that name argv[1] (the path): their arguments. *)
Lemma mp_da1 : forall (P1v : Z) (mm : mem),
  nth_error (argv_ptrs RL_top argv envp RL_execfn) 1 = Some (Z_to_bv 64 P1v) -> BASE mm ->
  diag_args (DCannotOpen (map bv_unsigned arg1)) mm (Z_to_bv 64 d_668) (Z_to_bv 64 P1v) LO (usp0 + -128)
  /\ diag_args (DReadError (map bv_unsigned arg1)) mm (Z_to_bv 64 d_568) (Z_to_bv 64 P1v) LO (usp0 + -128).
Proof.
  intros P1v mm HP1 BA. spf. pose proof (mp_IMGB_top sp0 argv envp uid hw draw VSP) as IL.
  pose proof BA as (ST & MI & RS & AUX & IMG & SE & SOF & TR).
  pose proof VSP as (_ & _ & _ & ROK).
  pose proof VARGV as (ARGC & _ & ARGLEN & NONUL & _).
  destruct (mp_argv_cstring segs ipc phdrs sp0 argv envp uid hw draw ROK mm IMG 1 arg1
    ltac:(rewrite EARGV; reflexivity)) as (p1 & slack1 & HP1' & P1LO & P1HI & STR1 & SLK1).
  pose proof (mp_str_base_lo sp0 argv envp ROK) as SBL. unfold argc, envc in SBL.
  rewrite HP1 in HP1'. assert (EP : Z_to_bv 64 P1v = Z_to_bv 64 p1) by congruence. rewrite EP. clear HP1' EP.
  assert (A1NN : ~ In (Z_to_bv 8 0) arg1)
    by (rewrite EARGV in NONUL; inversion NONUL as [|? ? ? X]; inversion X; assumption).
  assert (A1LEN : Z.of_nat (length arg1) <= 131071)
    by (rewrite EARGV in ARGLEN; inversion ARGLEN as [|? ? ? X]; inversion X; assumption).
  rewrite KDA. split; cbv beta iota; (split; [reflexivity|]); exists slack1; rewrite unsigned_lit by lia;
    unfold F_fmt_fp_lib.zb; rewrite zbytes_map_unsigned'; unfold zlength; rewrite !length_map;
    (split; [exact STR1|]); (split; [apply map_unsigned_pos; exact A1NN|]); (split; [lia|]);
    (split; [unfold FmtFpAnd2More.FmtFp.INT_MAX; lia|]); (split; [right; lia|]); (split; [lia|]); lia.
Qed.

(** The read loop's invariant at its test: at [ZA + 136] with the buffer in s1, or at the first test [ZA + 104] with
    nothing read. *)
Definition mp_RDINV (fd P1v : Z) (st : rd_st) (s : PState) (ms : machine_state) : Prop :=
  exists (x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (mm : mem)
         (A : Z) (DATA junk : list byte) (errv : word) (sj : list byte) (pc : Z),
    ms = GST (Z_to_bv 64 pc) x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 P1v)
             (Z_to_bv 64 (zlength (rd_content st))) (Z_to_bv 64 fd) (Z_to_bv 64 (rd_cap st)) (Z_to_bv 64 PSTAGE)
             (Z_to_bv 64 A) t3 t4 t5 t6 F fc mm
    /\ ((pc = ZA + 136 /\ x9 = Z_to_bv 64 A) \/ (pc = ZA + 104 /\ rd_content st = []))
    /\ rd_content st = map bv_unsigned DATA
    /\ mp_BUF mm s (rd_buf st) A (rd_cap st) DATA junk /\ rw_cells segs mm PSTAGE [CB PSTAGE_LEN sj]
    /\ FRAME mm /\ BASE mm /\ rw_cells segs mm RERRNO [C4 errv] /\ frm0 fc.

(** The loop's end: read gave 0 bytes; close's call with the descriptor, returning to [ZA + 252]. *)
Definition mp_RDBRK (fd P1v : Z) (bufp : bptr) (content : list Z) (s : PState) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (mm : mem)
         (A cap : Z) (DATA junk : list byte) (errv : word),
    ms = GST (Z_to_bv 64 (HeapS.s_close SY)) (Z_to_bv 64 (ZA + 252)) t0 t1 t2 (Z_to_bv 64 A) (Z_to_bv 64 fd) a1 a2 a3
             a4 a5 a6 a7 (Z_to_bv 64 P1v) (Z_to_bv 64 (zlength content)) (Z_to_bv 64 fd) (Z_to_bv 64 cap)
             (Z_to_bv 64 PSTAGE) (Z_to_bv 64 0) t3 t4 t5 t6 F fc mm
    /\ content = map bv_unsigned DATA
    /\ mp_BUF mm s bufp A cap DATA junk
    /\ FRAME mm /\ BASE mm /\ rw_cells segs mm RERRNO [C4 errv] /\ frm0 fc.

Definition mp_POSTBODY (fd P1v : Z) (r : rd_st + rd_result) (s : PState) (ms : machine_state) : Prop :=
  match r with
  | inl st' => mp_RDINV fd P1v st' s ms
  | inr RdExit => pat_exit 2 s ms
  | inr (RdDone b c) => mp_RDBRK fd P1v b c s ms
  end.

(** At [ZA + 204] with the buffer in s1: one read into the stage, its bytes copied to the buffer's end. *)
Lemma mp_rd_read : forall (fd P1v : Z) (st1 : rd_st) (s : PState) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (x23 : word)
    t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (mm : mem) (A : Z) (DATA junk sj : list byte) (errv : word),
  3 <= fd < 2^32 -> nth_error (argv_ptrs RL_top argv envp RL_execfn) 1 = Some (Z_to_bv 64 P1v) ->
  rd_content st1 = map bv_unsigned DATA -> mp_BUF mm s (rd_buf st1) A (rd_cap st1) DATA junk ->
  rw_cells segs mm PSTAGE [CB PSTAGE_LEN sj] -> Z.of_nat (length DATA) < rd_cap st1 ->
  FRAME mm -> BASE mm -> rw_cells segs mm RERRNO [C4 errv] -> frm0 fc ->
  implM segs (mp_rd_read_part fd (map bv_unsigned arg1) st1) s (mp_POSTBODY fd P1v)
    (GST (Z_to_bv 64 (ZA + 204)) x1 t0 t1 t2 (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 P1v)
         (Z_to_bv 64 (zlength (rd_content st1))) (Z_to_bv 64 fd) (Z_to_bv 64 (rd_cap st1)) (Z_to_bv 64 PSTAGE) x23
         t3 t4 t5 t6 F fc mm).
Proof.
  intros until errv. intros FD HP1 HC BU SJ LT FR BA ERR FRM. spf. pose proof PSTAGE_LEN_Z as PSTAGER.
  pose proof BU as (P0 & FA0 & SO0 & BLK & [CAPR CAPK] & LENR & BR). pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5).
  pose proof BA as (ST & MI & RS & AUX & IMG & SE & SOF & TR).
  assert (LENZ : zlength (rd_content st1) = Z.of_nat (length DATA))
    by (rewrite HC; unfold zlength; rewrite length_map; reflexivity).
  unfold MAX_INPUT in CAPR.
  apply tg_implM_evtF. rewrite LENZ.
  eapply (mwA P12w.mw_read); [lia| lia|]. intros cnt ECNT. apply evtF_done.
  assert (CNTR : 1 <= cnt <= 65536 /\ cnt <= rd_cap st1 - Z.of_nat (length DATA)) by (rewrite ECNT; lia).
  unfold mp_rd_read_part. cbv zeta. rewrite LENZ.
  replace (if 65536 <? rd_cap st1 - Z.of_nat (length DATA) then 65536 else rd_cap st1 - Z.of_nat (length DATA))
    with cnt by (rewrite ECNT; destruct (Z.ltb_spec 65536 (rd_cap st1 - Z.of_nat (length DATA)));
                 [rewrite Z.min_r by lia| rewrite Z.min_l by lia]; reflexivity).
  apply (rw_cells_split_CB segs _ _ [] _ _ [] [Z.to_nat cnt; (PSTAGE_LEN - Z.to_nat cnt)%nat]) in SJ; [| cbn; lia].
  cbn [mk_CB_cells app] in SJ.
  apply (proj1 (Startup_kit.rw_cells_app _ _ _ [_] _)) in SJ. destruct SJ as [SJ1 SJ2].
  cbn [cells_size csize Nat.add] in SJ2.
  unfold mp_MFRAME in FR.
  eapply implM_bind.
  { apply KENODE.
    replace (driver_c.driver.PREAD_STAGE SY) with (bv_unsigned (Z_to_bv 64 PSTAGE))
      by (unfold driver_c.driver.PREAD_STAGE; rewrite unsigned_lit by lia; reflexivity).
    eapply KRD with (lo := LO) (junk := firstn (Z.to_nat cnt) sj) (errv := errv);
      rewrite ?(tg_errno SY); rewrite ?unsigned_lit by lia; try reflexivity;
      first [exact ST | exact SJ1 | exact ERR | exact MI | lia]. }
  cbv beta. intros r s' ms' [PO ->]. rewrite KRDP in PO. cbv beta in PO.
  destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MUc & WMc & MI2 & ST2
    & RES).
  rewrite ?(tg_errno SY) in MUc. rewrite ?(tg_errno SY) in RES.
  rewrite ?unsigned_lit in MUc by lia. rewrite ?unsigned_lit in ST2 by lia. rewrite ?unsigned_lit in RES by lia.
  assert (WOKW : Forall (mp_WOK sp0) [(usp0 + -128 - 16, usp0 + -128); (PSTAGE, PSTAGE + Z.of_nat (Z.to_nat cnt));
                                       (RERRNO, RERRNO + 4)]).
  { constructor; [unfold mp_WOK; left; cbn [fst snd]; lia|].
    constructor; [unfold mp_WOK; right; right; right; cbn [fst snd]; lia|].
    constructor; [unfold mp_WOK; right; left; cbn [fst snd]; lia| constructor]. }
  assert (P2 : RHEAP s [(rd_buf st1, A, rd_cap st1)] m2).
  { eapply (mp_RHEAP_munchW sp0 argv envp VSP); [exact WOKW| exact MUc| exact WMc| | exact P0].
    intros iv [<-|[<-|[<-|[]]]]; cbn [fst snd]; intros; exfalso; lia. }
  assert (BA2 : BASE m2)
    by (eapply (mp_BASE_munch sp0 argv envp uid hw draw TID VSP); [exact BA| exact WOKW| exact MUc| exact WMc
        | exact MI2| exact ST2]).
  clear BA WOKW P0 ST MI RS AUX IMG SE SOF TR ERR SJ1.
  transport_after_call segs mm m2 MUc WMc. clear MUc WMc.
  pose proof BA2 as (ST3 & MI3 & RS3 & AUX3 & IMG3 & SE3 & SOF3 & TR3).
  pose proof RS3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G28 & GD0).
  rewrite KRDR. destruct r as [e|bs]; cbv beta iota.
  - (* a read error: the diagnostic, then exit *)
    destruct RES as (SJ1' & ERR2 & He).
    replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 18446744073709551615) by (apply Z_to_bv_eqm; reflexivity).
    apply tg_implM_evtF. eapply (mwA P12w.mw_read_err); [lia| exact G28| exact GD0|]. apply evtF_done.
    cbn [io_diag Prog.io io_S].
    eapply (mp_fprintf_exit (DReadError (map bv_unsigned arg1)));
      [exact (proj2 (mp_da1 P1v m2 HP1 BA2))| exact BA2| exact P2| exact SO0| exact FRM|
       intros ms'' AE; apply implM_ret; apply evt_done; exact AE].
  - destruct RES as (SJ1' & ERR2 & Hbs).
    destruct (Nat.eqb_spec (length bs) 0) as [L0|L0].
    + (* end of input: close's call *)
      destruct bs; [| discriminate]. cbn [length Z.of_nat Nat.eqb].
      apply implM_ret. apply (evtF_evt segs allF). apply (mwA P12w.mw_read_eof). apply evtF_done.
      cbn [mp_POSTBODY]. unfold mp_RDBRK.
      do 14 eexists. exists F, fc, m2, A, (rd_cap st1), DATA, junk, errv.
      split; [rewrite LENZ; cbv delta [mkR]; reflexivity|]. split; [exact HC|].
      split; [| split; [unfold mp_MFRAME; exact FR| split; [exact BA2| split; [exact ERR2| exact FRM]]]].
      split; [exact P2|]. split; [exact FA0|]. split; [exact SO0|]. split; [exact BLK|].
      split; [split; [exact CAPR| exact CAPK]|]. split; [exact LENR| exact BR].
    + (* bytes read: copied to the buffer's end *)
      replace (length bs =? 0)%nat with false by (symmetry; apply Nat.eqb_neq; exact L0).
      apply (proj1 (Startup_kit.rw_cells_app _ _ _ [CB (length bs) bs] _)) in SJ1'. destruct SJ1' as [SJa SJb].
      cbn [cells_size csize Nat.add] in SJb.
      pose proof (rw_cells_bytes_at _ _ _ _ SJa) as SRCB. cbn [cells_bytes cbytes app] in SRCB.
      rewrite app_nil_r in SRCB.
      pose proof BLK as BLKx. apply (proj1 (Startup_kit.rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in BLKx.
      destruct BLKx as [BLKa BLKb]. cbn [cells_size csize Nat.add] in BLKb.
      replace (length DATA + 0)%nat with (length DATA) in BLKb by lia.
      apply (rw_cells_split_CB segs _ _ [] _ _ []
        [length bs; (Z.to_nat (rd_cap st1 - Z.of_nat (length DATA)) - length bs)%nat]) in BLKb; [| cbn; lia].
      cbn [mk_CB_cells app] in BLKb.
      apply (proj1 (Startup_kit.rw_cells_app _ _ _ [_] _)) in BLKb. destruct BLKb as [BLKc BLKd].
      cbn [cells_size csize Nat.add] in BLKd.
      apply implM_ret. apply (evtF_evt segs allF).
      eapply (mwA P12w.mw_read_data) with (lo := LO) (src := bs) (junk := firstn (length bs) junk);
        first [exact SRCB| exact MI3| exact ST3| exact I| rewrite Nat2Z.id; exact BLKc| apply rng_allF; lia| lia
              | idtac].
      intros m3 len' v1 v2 v3 c1 c2 c3 c4 c5 c6 c7 v4 v5 v6 v7 ELEN' MU3 WM3 MI4 ST4 NB SRC3.
      apply evtF_done. cbn [mp_POSTBODY]. unfold mp_RDINV. cbn [rd_content rd_cap rd_buf].
      assert (WOKD : Forall (mp_WOK sp0)
                       [(LO, usp0 + -128);
                        (A + Z.of_nat (length DATA), A + Z.of_nat (length DATA) + Z.of_nat (length bs))]).
      { constructor; [unfold mp_WOK; left; cbn [fst snd]; lia|].
        constructor; [unfold mp_WOK; right; right; left; cbn [fst snd]; lia| constructor]. }
      assert (P3 : RHEAP s [(rd_buf st1, A, rd_cap st1)] m3).
      { eapply (mp_RHEAP_munchW sp0 argv envp VSP); [exact WOKD| exact MU3| exact WM3| | exact P2].
        intros iv [<-|[<-|[]]]; cbn [fst snd]; intros; [exfalso; lia|].
        exists (rd_buf st1, A, rd_cap st1). split; [left; reflexivity|]. cbn [blk_addr blk_size fst snd]. lia. }
      assert (BA4 : BASE m3)
        by (eapply (mp_BASE_munch sp0 argv envp uid hw draw TID VSP); [exact BA2| exact WOKD| exact MU3| exact WM3
            | exact MI4| exact ST4]).
      clear BA2 ST3 MI3 RS3 AUX3 IMG3 SE3 SOF3 TR3 G28 GD0 P2 WOKD BLK BLKc SRCB.
      transport_after_call segs m2 m3 MU3 WM3.
      assert (LEN' : zlength (rd_content st1 ++ u8s_of_bytes bs) = len').
      { rewrite ELEN'. unfold zlength, u8s_of_bytes. rewrite length_app, length_map. rewrite <- LENZ.
        unfold zlength. lia. }
      rewrite LEN'.
      pose proof (mp_cb_join segs _ _ _ _ _ _ BLKa ltac:(rewrite Nat2Z.id in NB; exact NB)) as BLK1'.
      assert (BLK' : rw_cells segs m3 A [CB (length (DATA ++ bs)) (DATA ++ bs);
        CB (Z.to_nat (rd_cap st1 - Z.of_nat (length (DATA ++ bs))))
           (firstn (Z.to_nat (rd_cap st1 - Z.of_nat (length DATA)) - length bs) (skipn (length bs) junk))]).
      { apply (proj2 (Startup_kit.rw_cells_app _ _ _ [CB (length (DATA ++ bs)) (DATA ++ bs)] _)). rewrite length_app.
        split; [exact BLK1'|]. cbn [cells_size csize Nat.add].
        replace (A + Z.of_nat (length DATA + length bs + 0))
          with (A + Z.of_nat (length DATA) + Z.of_nat (length bs + 0)) by lia.
        replace (Z.to_nat (rd_cap st1 - Z.of_nat (length DATA + length bs)))
          with (Z.to_nat (rd_cap st1 - Z.of_nat (length DATA)) - length bs)%nat by lia.
        exact BLKd. }
      pose proof (mp_cb_join segs _ _ _ _ _ _ SJb ltac:(
        replace (PSTAGE + Z.of_nat (length bs + 0) + Z.of_nat (Z.to_nat cnt - length bs))
          with (PSTAGE + Z.of_nat (Z.to_nat cnt + 0)) by lia; exact SJ2)) as SJc.
      pose proof (mp_cb_join segs _ _ _ _ _ _ SJa ltac:(
        replace (PSTAGE + Z.of_nat (length bs)) with (PSTAGE + Z.of_nat (length bs + 0)) by lia; exact SJc)) as SJ'.
      do 17 eexists. exists F, fc, m3, A, (DATA ++ bs),
        (firstn (Z.to_nat (rd_cap st1 - Z.of_nat (length DATA)) - length bs) (skipn (length bs) junk)), errv.
      exists (bs ++ (skipn (length bs) (firstn (Z.to_nat cnt) sj) ++
                     firstn (PSTAGE_LEN - Z.to_nat cnt) (skipn (Z.to_nat cnt) sj))), (ZA + 136).
      split; [cbv delta [mkR]; reflexivity|]. split; [left; split; reflexivity|].
      split; [rewrite HC; unfold u8s_of_bytes; rewrite map_app; reflexivity|].
      split; [| split; [| split; [unfold mp_MFRAME; exact FR| split; [exact BA4| split; [exact ERR2| exact FRM]]]]].
      * split; [exact P3|]. split; [exact FA0|]. split; [exact SO0|]. split; [exact BLK'|].
        split; [split; [exact CAPR| exact CAPK]|]. split; [rewrite length_app; lia| exact BR].
      * assert (ESJ : (length bs + (Z.to_nat cnt - length bs + (PSTAGE_LEN - Z.to_nat cnt)))%nat = PSTAGE_LEN)
          by (cbn; lia).
        rewrite ESJ in SJ'. exact SJ'.
Qed.

(** At [ZA + 140], room left: s1 := s7, then the read. *)
Lemma mp_rd_nogrow : forall (fd P1v : Z) (st : rd_st) (s : PState) x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (mm : mem) (A : Z) (DATA junk sj : list byte) (errv : word),
  3 <= fd < 2^32 -> nth_error (argv_ptrs RL_top argv envp RL_execfn) 1 = Some (Z_to_bv 64 P1v) ->
  rd_content st = map bv_unsigned DATA -> mp_BUF mm s (rd_buf st) A (rd_cap st) DATA junk ->
  rw_cells segs mm PSTAGE [CB PSTAGE_LEN sj] -> Z.of_nat (length DATA) < rd_cap st ->
  FRAME mm -> BASE mm -> rw_cells segs mm RERRNO [C4 errv] -> frm0 fc ->
  implM segs (mp_rd_read_part fd (map bv_unsigned arg1) st) s (mp_POSTBODY fd P1v)
    (GST (Z_to_bv 64 (ZA + 140)) x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 P1v)
         (Z_to_bv 64 (zlength (rd_content st))) (Z_to_bv 64 fd) (Z_to_bv 64 (rd_cap st)) (Z_to_bv 64 PSTAGE)
         (Z_to_bv 64 A) t3 t4 t5 t6 F fc mm).
Proof.
  intros until errv. intros FD HP1 HC BU SJ LT FR BA ERR FRM.
  apply tg_implM_evtF. apply (mwA P12w.mw_nogrow). apply evtF_done.
  exact (mp_rd_read fd P1v st s x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 A) t3 t4 t5 t6 F fc mm A DATA junk sj
    errv FD HP1 HC BU SJ LT FR BA ERR FRM).
Qed.

(** At [ZA + 148], the buffer full: the "too big" diagnostic, or malloc of twice the room, memcpy of the bytes, free of
    the full buffer and the read. *)
Lemma mp_rd_grow : forall (fd P1v : Z) (st : rd_st) (s : PState) x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (mm : mem) (A : Z) (DATA junk sj : list byte) (errv : word),
  3 <= fd < 2^32 -> nth_error (argv_ptrs RL_top argv envp RL_execfn) 1 = Some (Z_to_bv 64 P1v) ->
  rd_content st = map bv_unsigned DATA -> mp_BUF mm s (rd_buf st) A (rd_cap st) DATA junk ->
  rw_cells segs mm PSTAGE [CB PSTAGE_LEN sj] -> Z.of_nat (length DATA) = rd_cap st ->
  FRAME mm -> BASE mm -> rw_cells segs mm RERRNO [C4 errv] -> frm0 fc ->
  implM segs (mp_after_test fd (map bv_unsigned arg1) st) s (mp_POSTBODY fd P1v)
    (GST (Z_to_bv 64 (ZA + 148)) x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 P1v)
         (Z_to_bv 64 (zlength (rd_content st))) (Z_to_bv 64 fd) (Z_to_bv 64 (rd_cap st)) (Z_to_bv 64 PSTAGE)
         (Z_to_bv 64 A) t3 t4 t5 t6 F fc mm).
Proof.
  intros until errv. intros FD HP1 HC BU SJ K00 FR BA ERR FRM. spf. pose proof PSTAGE_LEN_Z as PSTAGER.
  pose proof BU as (P0 & FA0 & SO0 & BLK & [CAPR [k [K0' CAPK]]] & LENR & BR).
  pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5).
  pose proof BA as (ST & MI & RS & AUX & IMG & SE & SOF & TR).
  pose proof RS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G28 & GD0).
  assert (LENZ : zlength (rd_content st) = Z.of_nat (length DATA))
    by (rewrite HC; unfold zlength; rewrite length_map; reflexivity).
  unfold MAX_INPUT in CAPR. unfold mp_MFRAME in FR. unfold mp_after_test.
  apply tg_implM_evtF. rewrite LENZ.
  eapply (mwA P12w.mw_full); [lia| exact G28| exact GD0| |].
  { (* too big: the diagnostic, then exit *)
    intros TB. apply evtF_done.
    replace (MAX_INPUT <=? rd_cap st) with true by (symmetry; apply Z.leb_le; unfold MAX_INPUT; lia).
    apply implM_bind_assoc. cbn [io_diag Prog.io io_S].
    eapply (mp_fprintf_exit DTooBig);
      [| exact BA| exact P0| exact SO0| exact FRM| intros ms'' AE; apply implM_retb; cbv beta iota; apply implM_ret;
         apply evt_done; exact AE].
    rewrite KDA. cbv beta iota. split; [reflexivity|]. rewrite unsigned_lit by lia. reflexivity. }
  intros TS. apply evtF_done.
  assert (LTM : rd_cap st < 67108864) by lia.
  replace (MAX_INPUT <=? rd_cap st) with false by (symmetry; apply Z.leb_gt; unfold MAX_INPUT; lia).
  apply implM_bind_assoc.
  replace (2 * Z.of_nat (length DATA)) with (rd_cap st * 2) by lia.
  eapply implM_bind.
  { eapply MALLOC with (lo := LO) (B := usp0) (errv := errv); rewrite ?(tg_errno SY); rewrite ?unsigned_lit by lia;
      first [reflexivity| exact P0| exact AUX| exact ST| exact ERR| exact MI
            | unfold malloc_c.rmalloc.RMALLOC_STACK; lia| lia]. }
  cbv beta. intros r s1 ms1 PO.
  destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & errv1 & -> & MI1 & ST1
    & ERR1 & AUX1 & HPR & FAE & SOE & RR).
  rewrite ?(tg_errno SY) in ERR1. rewrite ?unsigned_lit in ST1 by lia. rewrite ?unsigned_lit in HPR by lia.
  assert (BA1 : BASE m1)
    by (eapply (mp_BASE_heap_pres sp0 argv envp uid hw draw TID); [exact BA| exact HPR| exact MI1| exact ST1
        | exact AUX1]).
  assert (FR1 : FRAME m1) by (unfold mp_MFRAME; eapply pres_rw; [exact HPR| exact FR| left; cbn; lia]).
  unfold mp_MFRAME in FR1.
  assert (BLK1 : rw_cells segs m1 A [CB (length DATA) DATA; CB (Z.to_nat (rd_cap st - Z.of_nat (length DATA))) junk]).
  { eapply pres_rw; [exact HPR| exact BLK|]. right; right. exists (rd_buf st, A, rd_cap st).
    split; [left; reflexivity|]. cbn [blk_addr blk_size fst snd cells_size csize Nat.add]. lia. }
  assert (SJ1 : rw_cells segs m1 PSTAGE [CB PSTAGE_LEN sj]).
  { eapply pres_rw; [exact HPR| exact SJ|]. eapply tg_client; cbn [cells_size csize Nat.add]; lia. }
  clear FR BLK SJ ST MI RS AUX IMG SE SOF TR ERR G28 GD0.
  destruct r as [nb|].
  2:{ (* malloc's null: the "out of memory" message, then exit *)
      destruct RR as [-> HEAP1].
      pose proof BA1 as (ST' & MI' & RS' & AUX' & IMG' & SE' & SOF' & TR').
      pose proof RS' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G28' & GD0').
      cbv beta iota.
      apply tg_implM_evtF. eapply (mwA P12w.mw_m2_null); [exact G28'| exact GD0'|]. apply evtF_done.
      apply implM_bind_assoc. cbn [io_diag Prog.io io_S].
      eapply mp_fwrite_exit; [exact BA1| exact HEAP1| rewrite SOE; exact SO0|
        intros ms'' AE; apply implM_retb; cbv beta iota; apply implM_ret; apply evt_done; exact AE]. }
  destruct RR as (A' & junk' & -> & BR' & HEAP1 & NBLK & _).
  pose proof BR' as (BQ1 & BQ2 & BQ3 & BQ4 & BQ5).
  assert (DISJ : A' + rd_cap st * 2 <= A \/ A + rd_cap st <= A').
  { pose proof (KND _ _ _ HEAP1) as ND.
    pose proof (KDJ _ _ _ (nb, A', rd_cap st * 2) (rd_buf st, A, rd_cap st) HEAP1 ltac:(left; reflexivity)
      ltac:(right; left; reflexivity)) as D.
    cbn [blk_id blk_addr blk_size fst snd] in D. apply D. cbn [map blk_id fst] in ND.
    apply NoDup_cons_iff in ND. destruct ND as [NI _]. intros E. apply NI. rewrite E. left. reflexivity. }
  cbv beta iota. apply implM_bind_assoc.
  apply (rw_cells_split_CB segs _ _ [] _ _ [] [length DATA; (Z.to_nat (rd_cap st * 2) - length DATA)%nat]) in NBLK;
    [| cbn; lia].
  cbn [mk_CB_cells app] in NBLK.
  apply (proj1 (Startup_kit.rw_cells_app _ _ _ [_] _)) in NBLK. destruct NBLK as [NB1 NB2].
  cbn [cells_size csize Nat.add] in NB2.
  pose proof BLK1 as SRC. apply (proj1 (Startup_kit.rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in SRC.
  destruct SRC as [SRC _].
  pose proof (rw_cells_bytes_at _ _ _ _ SRC) as SRCB. cbn [cells_bytes cbytes app] in SRCB.
  rewrite app_nil_r in SRCB. clear SRC.
  apply tg_implM_evtF.
  eapply (mwA P12w.mw_m2_ok) with (lo := LO) (src := DATA) (junk := firstn (length DATA) junk');
    first [exact SRCB| exact MI1| exact ST1| exact I| rewrite Nat2Z.id; exact NB1| apply rng_allF; lia| lia| idtac].
  intros m2 v1 v2 v3 c1 c2 c3 c4 c5 c6 c7 v4 v5 v6 v7 MU2 WM2 MI2 ST2 NB1' SRC2. apply evtF_done.
  assert (WOKW : Forall (mp_WOK sp0) [(LO, usp0 + -128); (A', A' + Z.of_nat (length DATA))]).
  { constructor; [unfold mp_WOK; left; cbn [fst snd]; lia|].
    constructor; [unfold mp_WOK; right; right; left; cbn [fst snd]; lia| constructor]. }
  assert (P2 : RHEAP s1 [(nb, A', rd_cap st * 2); (rd_buf st, A, rd_cap st)] m2).
  { eapply (mp_RHEAP_munchW sp0 argv envp VSP); [exact WOKW| exact MU2| exact WM2| | exact HEAP1].
    intros iv [<-|[<-|[]]]; cbn [fst snd]; intros; [exfalso; lia|].
    exists (nb, A', rd_cap st * 2). split; [left; reflexivity|]. cbn [blk_addr blk_size fst snd]. lia. }
  assert (BA2 : BASE m2)
    by (eapply (mp_BASE_munch sp0 argv envp uid hw draw TID VSP); [exact BA1| exact WOKW| exact MU2| exact WM2
        | exact MI2| exact ST2]).
  clear BA BA1 WOKW HEAP1 MI1 ST1 AUX1 BLK1 SRCB SRC2 HPR NB1.
  transport_after_call segs m1 m2 MU2 WM2. clear MU2 WM2.
  pose proof BA2 as (STb & MIb & RSb & AUXb & IMGb & SEb & SOFb & TRb).
  eapply implM_bind.
  { eapply FREE with (lo := LO) (B := usp0) (p := rd_buf st) (A := A) (n := rd_cap st) (errv := errv1);
      rewrite ?(tg_errno SY); rewrite ?unsigned_lit by lia;
      first [reflexivity| exact P2| right; left; reflexivity| exact AUXb| exact STb| exact ERR1| exact MIb| lia]. }
  cbv beta. intros [] s2 ms2 PO.
  destruct PO as (w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MI3 & ST3 & ERR3
    & AUX3 & HPR3 & FAE3 & SOE3 & HEAP3).
  rewrite ?(tg_errno SY) in ERR3. rewrite ?unsigned_lit in ST3 by lia. rewrite ?unsigned_lit in HPR3 by lia.
  pose proof (KND _ _ _ P2) as ND2.
  rewrite (KLR2 (rd_buf st) (nb, A', rd_cap st * 2) (rd_buf st, A, rd_cap st) [] eq_refl ND2) in HPR3, HEAP3.
  assert (BA3 : BASE m3)
    by (eapply (mp_BASE_heap_pres sp0 argv envp uid hw draw TID); [exact BA2| exact HPR3| exact MI3| exact ST3
        | exact AUX3]).
  assert (FR3 : FRAME m3) by (unfold mp_MFRAME; eapply pres_rw; [exact HPR3| exact FR1| left; cbn; lia]).
  assert (NB3 : rw_cells segs m3 A' [CB (length DATA) DATA; CB (Z.to_nat (rd_cap st * 2 - Z.of_nat (length DATA)))
    (firstn (Z.to_nat (rd_cap st * 2) - length DATA) (skipn (length DATA) junk'))]).
  { eapply pres_rw; [exact HPR3| |].
    - apply (proj2 (Startup_kit.rw_cells_app _ _ _ [CB (length DATA) DATA] _)).
      split; [rewrite Nat2Z.id in NB1'; exact NB1'|].
      cbn [cells_size csize Nat.add].
      replace (Z.to_nat (rd_cap st * 2 - Z.of_nat (length DATA))) with (Z.to_nat (rd_cap st * 2) - length DATA)%nat
        by lia.
      exact NB2.
    - right; right. exists (nb, A', rd_cap st * 2). split; [left; reflexivity|].
      cbn [blk_addr blk_size fst snd cells_size csize Nat.add]. lia. }
  assert (SJ3 : rw_cells segs m3 PSTAGE [CB PSTAGE_LEN sj]).
  { eapply pres_rw; [exact HPR3| exact SJ1|]. eapply tg_client; cbn [cells_size csize Nat.add]; lia. }
  apply implM_retb. cbv beta iota.
  apply tg_implM_evtF. apply (mwA P12w.mw_rp); [lia| reflexivity|]. apply evtF_done.
  rewrite <- LENZ.
  eapply (mp_rd_read fd P1v (mkRd nb (rd_cap st * 2) (rd_content st)) s2) with (DATA := DATA) (sj := sj)
    (errv := errv1); cbn [rd_buf rd_cap rd_content];
    first [exact FD| exact HP1| exact HC| exact FR3| exact BA3| exact ERR3| exact FRM| exact SJ3| lia| idtac].
  split; [exact HEAP3|]. split; [rewrite FAE3, FAE; exact FA0|]. split; [rewrite SOE3, SOE; exact SO0|].
  split; [exact NB3|].
  assert (CAP2 : rd_cap st * 2 <= 67108864).
  { rewrite CAPK in LTM |- *. change 67108864 with (2 ^ 26) in LTM |- *. apply Z.pow_lt_mono_r_iff in LTM; [| lia| lia].
    replace (2 ^ k * 2) with (2 ^ (k + 1)) by (rewrite Z.pow_add_r by lia; lia). apply Z.pow_le_mono_r; lia. }
  unfold MAX_INPUT. split; [split; [lia| exists (k + 1); split; [lia| rewrite CAPK, Z.pow_add_r by lia; lia]]|].
  split; [lia| exact BR'].
Qed.

(** The loop's body from its invariant. *)
Lemma mp_rd_body : forall (fd P1v : Z) (st : rd_st) (s : PState) ms,
  3 <= fd < 2^32 -> nth_error (argv_ptrs RL_top argv envp RL_execfn) 1 = Some (Z_to_bv 64 P1v) ->
  mp_RDINV fd P1v st s ms ->
  implM segs (read_loop_body Prog.io raw_malloc raw_free (driver_c.driver.PREAD_STAGE SY) fd (map bv_unsigned arg1) st)
    s (mp_POSTBODY fd P1v) ms.
Proof.
  intros fd P1v st s ms FD HP1 RI.
  destruct RI as (x1 & t0 & t1 & t2 & x9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & mm & A
    & DATA & junk & errv & sj & pc & -> & PCX & HC & BU & SJ & FR & BA & ERR & FRM).
  spf.
  assert (LENZ : zlength (rd_content st) = Z.of_nat (length DATA))
    by (rewrite HC; unfold zlength; rewrite length_map; reflexivity).
  pose proof BU as (_ & _ & _ & _ & [CAPR _] & LENR & _). unfold MAX_INPUT in CAPR.
  unfold read_loop_body. cbv zeta.
  destruct PCX as [[-> ->]|[-> HNIL]].
  - apply tg_implM_evtF.
    eapply (mwA P12w.mw_head); [lia| lia| intros EQ; apply evtF_done| intros NE; apply evtF_done].
    + replace (zlength (rd_content st) =? rd_cap st) with true by (symmetry; apply Z.eqb_eq; lia).
      cbv beta iota.
      exact (mp_rd_grow fd P1v st s x1 t0 t1 t2 (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc mm A DATA junk
        sj errv FD HP1 HC BU SJ ltac:(lia) FR BA ERR FRM).
    + replace (zlength (rd_content st) =? rd_cap st) with false by (symmetry; apply Z.eqb_neq; lia).
      apply implM_retb. cbv beta iota.
      exact (mp_rd_nogrow fd P1v st s x1 t0 t1 t2 (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc mm A DATA junk
        sj errv FD HP1 HC BU SJ ltac:(lia) FR BA ERR FRM).
  - apply tg_implM_evtF.
    eapply (mwA P12w.mw_head0); [lia|]. apply evtF_done.
    assert (LZ : zlength (rd_content st) = 0) by (rewrite HNIL; reflexivity).
    replace (zlength (rd_content st) =? rd_cap st) with false by (symmetry; apply Z.eqb_neq; lia).
    apply implM_retb. cbv beta iota.
    assert (D0 : DATA = []) by (destruct DATA; [reflexivity| rewrite HNIL in HC; discriminate]). subst DATA.
    exact (mp_rd_nogrow fd P1v st s x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc mm A [] junk sj errv FD HP1
      HC BU SJ ltac:(rewrite <- LENZ, LZ; lia) FR BA ERR FRM).
Qed.

Definition mp_POSTLOOP (fd P1v : Z) (r : rd_result) (s : PState) (ms : machine_state) : Prop :=
  match r with
  | RdExit => pat_exit 2 s ms
  | RdDone b c => mp_RDBRK fd P1v b c s ms
  end.

(** The read loop. *)
Lemma mp_rd_loop : forall (fuel : nat) (fd P1v : Z) (st : rd_st) (s : PState) ms,
  3 <= fd < 2^32 -> nth_error (argv_ptrs RL_top argv envp RL_execfn) 1 = Some (Z_to_bv 64 P1v) ->
  mp_RDINV fd P1v st s ms ->
  implM segs (mloop fuel (read_loop_body Prog.io raw_malloc raw_free (driver_c.driver.PREAD_STAGE SY) fd
                            (map bv_unsigned arg1)) st) s (mp_POSTLOOP fd P1v) ms.
Proof.
  induction fuel as [|fuel IH]; intros fd P1v st s ms FD HP1 RI.
  - cbn [mloop]. apply implM_unr.
  - apply implM_loop_S. eapply implM_mono; [apply mp_rd_body; [exact FD| exact HP1| exact RI]|].
    intros [st'|[|b c]] s' ms' PO; cbn [mp_POSTBODY mp_POSTLOOP] in PO |- *.
    + apply IH; [exact FD| exact HP1| exact PO].
    + apply evt_done. exact PO.
    + apply evt_done. exact PO.
Qed.

(** After close's return to [ZA + 252]: the buffer and its content. *)
Definition mp_RDONE (bufp : bptr) (content : list Z) (s : PState) (ms : machine_state) : Prop :=
  exists (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x23 : word) (F : bvmap 5 word) (fc : bv 32) (mm : mem)
         (A cap P1v fd : Z) (DATA junk : list byte) (errv : word),
    ms = GST (ret_pc (Z_to_bv 64 (ZA + 252))) x1 t0 t1 t2 (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 P1v)
             (Z_to_bv 64 (zlength content)) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 PSTAGE) x23 t3 t4 t5 t6 F fc mm
    /\ content = map bv_unsigned DATA
    /\ mp_BUF mm s bufp A cap DATA junk
    /\ FRAME mm /\ BASE mm /\ rw_cells segs mm RERRNO [C4 errv] /\ frm0 fc.

Definition mp_POSTB (r : rd_result) (s : PState) (ms : machine_state) : Prop :=
  match r with
  | RdExit => pat_exit 2 s ms
  | RdDone b c => mp_RDONE b c s ms
  end.

(** From [ZA + 48]: argv[1] opened, the buffer's malloc, the read loop and close. *)
Lemma mp_read_all : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc : bv 32) (mm : mem),
  FRAME mm -> BASE mm -> RHEAP (ps_init (reservedZ segs) ATOP) [] mm -> rw_cells segs mm RERRNO [C4 (Z_to_bv 64 0)] ->
  frm0 fc -> STG mm ->
  implM segs (read_all Prog.io raw_malloc raw_free (driver_c.driver.PREAD_STAGE SY) (map bv_unsigned arg1))
    (ps_init (reservedZ segs) ATOP) mp_POSTB
    (GST (Z_to_bv 64 (ZA + 48)) (Z_to_bv 64 ZB) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 2) (Z_to_bv 64 (usp0 + 8))
         (Z_to_bv 64 (envp_addr sp0 argv)) a3 a4 a5 a6 a7 (Z_to_bv 64 ZA) (Z_to_bv 64 (envp_addr sp0 argv)) S4 S5 S6 S7
         t3 t4 t5 t6 bvmap_empty fc mm).
Proof.
  intros until mm. intros FR BA HP0 ERR FRM SG. rewrite KSTG in SG. destruct SG as [sj SJ].
  spf. pose proof PSTAGE_LEN_Z as PSTAGER. pose proof (mp_IMGB_top sp0 argv envp uid hw draw VSP) as IL.
  pose proof BA as (ST & MI & RS & AUX & IMG & SE & SOF & TR). unfold mp_MFRAME in FR.
  pose proof VSP as (_ & _ & _ & ROK).
  pose proof VARGV as (_ & _ & ARGLEN & NONUL & NOSL).
  destruct (mp_argv_cstring segs ipc phdrs sp0 argv envp uid hw draw ROK mm IMG 1 arg1
    ltac:(rewrite EARGV; reflexivity)) as (P1v & slack1 & HP1 & P1LO & P1HI & STR1 & SLK1).
  pose proof (mp_str_base_lo sp0 argv envp ROK) as SBL. unfold argc, envc in SBL.
  pose proof (mp_argv_ptrs segs ipc phdrs sp0 argv envp uid hw draw ROK mm IMG) as ARGVP.
  assert (A1NN : ~ In (Z_to_bv 8 0) arg1)
    by (rewrite EARGV in NONUL; inversion NONUL as [|? ? ? X]; inversion X; assumption).
  assert (A1LEN : Z.of_nat (length arg1) <= 131071)
    by (rewrite EARGV in ARGLEN; inversion ARGLEN as [|? ? ? X]; inversion X; assumption).
  assert (A1NOSL : path_has_slash arg1 = false)
    by (rewrite EARGV in NOSL; cbn [tl] in NOSL; inversion NOSL as [|? ? [X _]]; exact X).
  assert (STR1' : bytes_at segs mm P1v (arg1 ++ [Z_to_bv 8 0])).
  { change (arg1 ++ Z_to_bv 8 0 :: slack1) with (arg1 ++ ([Z_to_bv 8 0] ++ slack1)) in STR1.
    rewrite app_assoc in STR1. apply bytes_at_app in STR1. destruct STR1 as [S1 _]. exact S1. }
  pose proof (KSSP _ _ _ HP0) as [G1 G2].
  pose proof (u64ro_read segs mm (usp0 + 8) (argv_ptrs RL_top argv envp RL_execfn ++ [Z_to_bv 64 0]) 1 (Z_to_bv 64 P1v)
    (Z_to_bv 64 (usp0 + 8 + 8)) ARGVP
    ltac:(rewrite nth_error_app1 by (rewrite argv_ptrs_length, EARGV; cbn; lia); exact HP1)
    ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  unfold read_all.
  apply tg_implM_evtF.
  eapply (mwA P12w.mw_open); [exact RD| apply rng_allF; lia|]. clear RD. apply evtF_done.
  replace (map (Z_to_bv 8) (map bv_unsigned arg1)) with arg1 by (symmetry; apply zbytes_map_unsigned').
  eapply implM_bind.
  { apply KENODE.
    eapply KOP with (lo := LO) (errv := Z_to_bv 64 0) (canary := CAN);
      rewrite ?(tg_errno SY); rewrite ?unsigned_lit by lia;
      first [reflexivity| exact ST| exact STR1'| exact ERR| exact G1| exact G2| exact MI| exact A1NN| exact A1NOSL
            | lia]. }
  cbv beta. intros r s' ms' [PO ->]. rewrite KOPP in PO. cbv beta in PO.
  destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & MUc & WMc & MI1 & ST1
    & ERR1 & STR1x & G1' & G2' & FDR).
  rewrite ?(tg_errno SY) in MUc. rewrite ?(tg_errno SY) in ERR1.
  rewrite ?unsigned_lit in MUc by lia. rewrite ?unsigned_lit in ST1 by lia.
  assert (WOKW : Forall (mp_WOK sp0) [(usp0 + -128 - 112, usp0 + -128); (RERRNO, RERRNO + 4)]).
  { constructor; [unfold mp_WOK; left; cbn [fst snd]; lia|].
    constructor; [unfold mp_WOK; right; left; cbn [fst snd]; lia| constructor]. }
  assert (HP1' : RHEAP (ps_init (reservedZ segs) ATOP) [] m1).
  { eapply (mp_RHEAP_munchW sp0 argv envp VSP); [exact WOKW| exact MUc| exact WMc| | exact HP0].
    intros iv [<-|[<-|[]]]; cbn [fst snd]; intros; exfalso; lia. }
  assert (BA1 : BASE m1)
    by (eapply (mp_BASE_munch sp0 argv envp uid hw draw TID VSP); [exact BA| exact WOKW| exact MUc| exact WMc
        | exact MI1| exact ST1]).
  clear BA WOKW HP0 ST MI RS AUX IMG SE SOF TR ERR G1 G2 G1' G2' STR1x.
  transport_after_call segs mm m1 MUc WMc. clear MUc WMc.
  pose proof BA1 as (ST & MI & RS & AUX & IMG & SE & SOF & TR).
  destruct r as [e|fd]; rewrite KOPR; cbv beta iota.
  - (* open failed: the diagnostic, then exit *)
    pose proof RS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G28 & GD0).
    replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 18446744073709551615) by (apply Z_to_bv_eqm; reflexivity).
    apply tg_implM_evtF. eapply (mwA P12w.mw_open_err); [lia| exact G28| exact GD0|]. apply evtF_done.
    cbn [io_diag Prog.io io_S].
    eapply (mp_fprintf_exit (DCannotOpen (map bv_unsigned arg1)));
      [exact (proj1 (mp_da1 P1v m1 HP1 BA1))| exact BA1| exact HP1'| reflexivity| exact FRM|
       intros ms'' AE; apply implM_ret; apply evt_done; exact AE].
  - apply tg_implM_evtF. eapply (mwA P12w.mw_open_ok); [lia|]. apply evtF_done.
    eapply implM_bind.
    { eapply MALLOC with (lo := LO) (B := usp0) (errv := open_errno (SVal fd) (Z_to_bv 64 0));
        rewrite ?(tg_errno SY); rewrite ?unsigned_lit by lia;
        first [reflexivity| exact HP1'| exact AUX| exact ST| exact ERR1| exact MI
              | unfold malloc_c.rmalloc.RMALLOC_STACK; lia| lia]. }
    cbv beta. intros r s1 ms1 PO.
    destruct PO as (v0 & v1 & v2 & ra0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m2 & errv2 & -> & MI2
      & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR).
    rewrite ?(tg_errno SY) in ERR2. rewrite ?unsigned_lit in ST2 by lia. rewrite ?unsigned_lit in HPR by lia.
    assert (BA2 : BASE m2)
      by (eapply (mp_BASE_heap_pres sp0 argv envp uid hw draw TID); [exact BA1| exact HPR| exact MI2| exact ST2
          | exact AUX2]).
    assert (FR2 : FRAME m2) by (unfold mp_MFRAME; eapply pres_rw; [exact HPR| exact FR| left; cbn; lia]).
    assert (SJ2 : rw_cells segs m2 PSTAGE [CB PSTAGE_LEN sj]).
    { eapply pres_rw; [exact HPR| exact SJ|]. eapply tg_client; cbn [cells_size csize Nat.add]; lia. }
    clear FR ST MI RS AUX IMG SE SOF TR ERR1 SJ.
    pose proof BA2 as (ST & MI & RS & AUX & IMG & SE & SOF & TR).
    destruct r as [buf|].
    2:{ (* malloc's null: the "out of memory" message, then exit *)
        destruct RR as [-> HEAP2].
        pose proof RS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G28 & GD0).
        cbv beta iota.
        apply tg_implM_evtF. eapply (mwA P12w.mw_m1_null); [exact G28| exact GD0|]. apply evtF_done.
        cbn [io_diag Prog.io io_S].
        eapply mp_fwrite_exit; [exact BA2| exact HEAP2| rewrite SOE; reflexivity|
          intros ms'' AE; apply implM_ret; apply evt_done; exact AE]. }
    destruct RR as (A & junk & -> & BR & HEAP2 & BLK & _).
    pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5).
    cbv beta iota.
    apply tg_implM_evtF. eapply (mwA P12w.mw_m1_ok); [lia|]. intros x10. apply evtF_done.
    eapply implM_bind.
    { apply (mp_rd_loop READ_FUEL fd P1v); [lia| exact HP1|].
      unfold mp_RDINV. cbn [rd_content rd_cap rd_buf].
      do 17 eexists. exists bvmap_empty, fc, m2, A, [], junk, errv2, sj, (ZA + 104).
      split; [cbv delta [mkR]; reflexivity|]. split; [right; split; reflexivity|]. split; [reflexivity|].
      split; [| split; [exact SJ2| split; [exact FR2| split; [exact BA2| split; [exact ERR2| exact FRM]]]]].
      split; [exact HEAP2|]. split; [rewrite FAE; reflexivity|]. split; [rewrite SOE; reflexivity|].
      split.
      { apply (proj2 (Startup_kit.rw_cells_app _ _ _ [CB 0%nat []] _)). split; [apply mp_cb0; lia|].
        cbn [cells_size csize Nat.add]. rewrite Z.add_0_r. exact BLK. }
      unfold MAX_INPUT. split; [split; [lia| exists 16; split; [lia| reflexivity]]|].
      split; [cbn [length Z.of_nat]; lia| exact BR]. }
    cbv beta. intros res s2 ms2 PO.
    destruct res as [|b c]; cbn [mp_POSTLOOP] in PO; cbv beta iota.
    { apply implM_ret. apply evt_done. exact PO. }
    destruct PO as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F2 & fc2 & m3 & A3 & cap3
      & DATA3 & junk3 & errv3 & -> & HC3 & BU3 & FR3 & BA3 & ERR3 & FRM3).
    pose proof BA3 as (ST3 & MI3 & RS3 & AUX3 & IMG3 & SE3 & SOF3 & TR3).
    pose proof BU3 as (P3 & FA3 & SO3 & BLK3 & CAP3 & LEN3 & BRR3).
    pose proof BRR3 as (BQ1 & BQ2 & BQ3 & BQ4 & BQ5).
    unfold mp_MFRAME in FR3.
    eapply implM_bind.
    { apply KENODE.
      eapply KCL with (lo := LO) (errv := errv3); rewrite ?(tg_errno SY); rewrite ?unsigned_lit by lia;
        first [reflexivity| exact ST3| exact ERR3| exact MI3| lia]. }
    cbv beta. intros r3 s3 ms3 [PO ->]. rewrite KCLP in PO. cbv beta in PO.
    destruct PO as (y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m4 & -> & MUc & WMc & MI4
      & ST4 & ERR4).
    rewrite ?(tg_errno SY) in MUc. rewrite ?(tg_errno SY) in ERR4.
    rewrite ?unsigned_lit in MUc by lia. rewrite ?unsigned_lit in ST4 by lia.
    assert (WOKW : Forall (mp_WOK sp0) [(usp0 + -128 - 32, usp0 + -128); (RERRNO, RERRNO + 4)]).
    { constructor; [unfold mp_WOK; left; cbn [fst snd]; lia|].
      constructor; [unfold mp_WOK; right; left; cbn [fst snd]; lia| constructor]. }
    assert (P4 : RHEAP s2 [(b, A3, cap3)] m4).
    { eapply (mp_RHEAP_munchW sp0 argv envp VSP); [exact WOKW| exact MUc| exact WMc| | exact P3].
      intros iv [<-|[<-|[]]]; cbn [fst snd]; intros; exfalso; lia. }
    assert (BA4 : BASE m4)
      by (eapply (mp_BASE_munch sp0 argv envp uid hw draw TID VSP); [exact BA3| exact WOKW| exact MUc| exact WMc
          | exact MI4| exact ST4]).
    clear BA3 WOKW ST3 MI3 RS3 AUX3 IMG3 SE3 SOF3 TR3 ERR3 P3 BU3.
    transport_after_call segs m3 m4 MUc WMc. clear MUc WMc.
    apply implM_ret. apply evt_done. cbn [mp_POSTB]. unfold mp_RDONE.
    do 17 eexists. exists F2, fc2, m4, A3, cap3, P1v, fd, DATA3, junk3, (close_errno r3 errv3).
    split; [cbv delta [mkR]; reflexivity|]. split; [exact HC3|].
    split; [| split; [unfold mp_MFRAME; exact FR3| split; [exact BA4| split; [exact ERR4| exact FRM3]]]].
    split; [exact P4|]. split; [exact FA3|]. split; [exact SO3|]. split; [exact BLK3|]. split; [exact CAP3|].
    split; [exact LEN3| exact BRR3].
Qed.

Lemma mp_main_model_eq :
  CRSimAnd7More.DriverC.main_model Prog.io raw_malloc raw_free (driver_c.driver.PREAD_STAGE SY) Prog.alloc_init
    CRSimAnd7More.ProgC.runC
  Prog.alloc_count (argv_Z argv)
  = RSimAnd8More.CMonad.cmbind (RSimAnd8More.CMonad.clift (read_all Prog.io raw_malloc raw_free
    (driver_c.driver.PREAD_STAGE SY) (map bv_unsigned
    arg1)))
     (fun ra => match ra with RdExit => RSimAnd8More.CMonad.cmret 2 | RdDone buf content => mp_main_rest buf content
       end).
Proof. unfold CRSimAnd7More.DriverC.main_model, argv_Z. rewrite EARGV. reflexivity. Qed.

(** A header diagnostic by fwrite at its call (returning to [ZA + 500]), free of the buffer, then main's return and exit
    with status 2. *)
Lemma mp_diagC_exit : forall (d : diag_msg) (msg : list Z) (PA : Z) (s : PState) (bufp : bptr) (A cap : Z)
    t0 t1 t2 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (mm : mem)
    (errv : word),
  s_diag (St:=PState) d = stderr_fwrite msg -> ro_bytes_b segs PA (zbytes msg) = true -> zlength msg = 31 ->
  Forall (fun c => 0 <= c < 256) msg -> 0 <= PA -> PA + 31 <= k2 ->
  RHEAP s [(bufp, A, cap)] mm -> ps_so s = stdout_init -> FRAME mm -> BASE mm -> rw_cells segs mm RERRNO [C4 errv] ->
  implM segs (s_diag d ;;; raw_free bufp ;;; mret 2) s (fun code s' ms' => pat_exit code s' ms')
    (GST (Z_to_bv 64 (HeapS.s_fwrite_unlocked SY)) (Z_to_bv 64 (ZA + 500)) t0 t1 t2 (Z_to_bv 64 A) (Z_to_bv 64 PA)
         (Z_to_bv 64 31) (Z_to_bv 64 1) (Z_to_bv 64 RSTDERR) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc
         mm).
Proof.
  intros until errv. intros ED RO ML RNGM LOA HIA P0 SO FR BA ERR. spf.
  assert (ML' : Z.of_nat (length msg) = 31) by exact ML.
  unfold mp_MFRAME in FR.
  pose proof BA as (ST & MI & RS & AUX & IMG & SE & SOF & TR).
  pose proof (KBR _ _ _ (bufp, A, cap) P0 ltac:(left; reflexivity)) as BR. cbn [blk_addr blk_size fst snd] in BR.
  pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5).
  rewrite ED.
  eapply implM_bind.
  { eapply FWR with (lo := LO) (canary := CAN) (s := msg);
      [exact TOW| apply mp_stderr_file0_wfile0; exact SE
      | rewrite unsigned_lit by lia; apply ro_bytes_at; [exact MI| lia| rewrite zbytes_length; lia
        | apply (ro_bytes_b_sound segs); exact RO]
      | exact RNGM
      | rewrite ML; lia| rewrite ML; reflexivity| reflexivity| reflexivity
      | rewrite unsigned_lit by lia; exact ST
      | rewrite unsigned_lit by lia; lia| lia
      | rewrite unsigned_lit by lia; lia
      | rewrite !unsigned_lit by lia; rewrite ML; lia
      | rewrite !unsigned_lit by lia; rewrite ML; lia
      | rewrite !unsigned_lit by lia; rewrite ML; lia
      | apply (KSSP _ _ _ P0)| exact MI]. }
  cbv beta. intros [] st' ms' PO. rewrite KFWP in PO.
  destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MUc & WMc & MI2
    & ST2 & SEW & SSP2 & ->).
  rewrite !unsigned_lit in MUc, ST2 by lia.
  pose proof (magree_of_munch segs _ _ _ MUc WMc) as AG.
  apply (rw_cells_magree segs _ _ _ _ _ AG) in FR; [| intros a Ha; cbn in Ha |- *; lia].
  apply (rw_cells_magree segs _ _ _ _ _ AG) in ERR; [| intros a Ha; cbn in Ha |- *; lia].
  assert (RS2 : mp_RSTAT TID m2)
    by (eapply (mp_rstat_agree TID _ _ _ AG); [intros a Ha; cbn; unfold mp_rstat_addr in Ha; lia| exact RS]).
  assert (SOF2 : stdout_file m2 stdout_init)
    by (eapply (tg_stdout_agree _ _ _ _ _ _ AG); [intros a Ha; cbn; lia| exact SOF]).
  assert (AUX2 : rauxv_ok m2 usp0).
  { eapply KAUX; [exact AUX| exact MUc| exact WMc|].
    constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
  assert (P2 : RHEAP s [(bufp, A, cap)] m2).
  { eapply KFR; [exact P0| exact MUc| exact WMc|].
    constructor; [apply KWA; cbn [fst]; lia|]. constructor; [| constructor]. apply KWS. cbn [fst snd]. lia. }
  assert (TR2 : atx_cells0 m2)
    by (eapply (mp_atx0_agree _ _ _ AG); [intros a Ha; cbn; lia| exact (proj2 (proj2 TR))]).
  clear MUc WMc AG BA ST MI RS AUX IMG SE SOF TR P0.
  apply tg_implM_evtF. apply (mwA P12w.mw_dfree). apply evtF_done.
  eapply implM_bind.
  { eapply FREE with (lo := LO) (B := usp0) (p := bufp) (A := A) (n := cap) (errv := errv);
      rewrite ?(tg_errno SY); rewrite ?unsigned_lit by lia;
      first [reflexivity| exact P2| left; reflexivity| exact AUX2| exact ST2| exact ERR| exact MI2| lia]. }
  cbv beta. intros [] s2 ms2 PO.
  destruct PO as (w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MI3 & ST3 & ERR3
    & AUX3 & HPR3 & FAE3 & SOE3 & HEAP3).
  rewrite ?unsigned_lit in ST3 by lia. rewrite ?unsigned_lit in HPR3 by lia.
  pose proof (KND _ _ _ P2) as ND.
  rewrite (KLR (bufp, A, cap) [] ND) in HPR3, HEAP3.
  apply implM_ret. apply (evtF_evt segs allF). apply (mwA P12w.mw_rp); [lia| reflexivity|].
  eapply (mp_main_return sp0 argv envp TID VSP 2 s2 []).
  - unfold mp_MFRAME. eapply pres_rw; [exact HPR3| exact FR| left; cbn; lia].
  - exact ST3.
  - eapply mp_rstat_heap_pres; [exact HPR3| exact RS2].
  - exact HEAP3.
  - rewrite SOE3, SO. eapply (tg_stdout_pres segs SY k2 k5 mp_ordt ALN); [exact HPR3| exact SOF2].
  - apply KW0F. eapply mp_wfile0_heap_pres; [exact HPR3| exact SEW].
  - exact MI3.
  - left. eapply mp_atx0_heap_pres; [exact HPR3| exact TR2].
  - exact HT.
Qed.

(** The header's facts. *)
Definition mp_HDR (A cap : Z) (DATA : list byte) (cw L cfg sc : Z) : Prop :=
  6 + L <= Z.of_nat (length DATA) /\ Z.of_nat (length DATA) <= cap /\ cap <= MAX_INPUT
  /\ malloc_c_data.rmalloc_2.rblock_range k5 A cap
  /\ 0 <= cw < 65536 /\ L = Z.land cw 32767 /\ 0 <= L < 32768 /\ L <= cw /\ cw = le16 (map bv_unsigned DATA)
  /\ cfg = (if 0 <? L then znth (map bv_unsigned DATA) 2 else 0) /\ 0 <= cfg < 256
  /\ -128 <= sc < 128 /\ (Z.testbit cw 15 = (sc <? 0)).

(* Main's state with its frame at [usp0 - 128], s0 given. *)
Local Notation GSTs pcw x1 t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
  (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
           x23 S8 S9 S10 S11 t3 t4 t5 t6)
      F pcw fc None mm (seg_rom segs)).

(** At alloc_init's return [ZA + 352]. *)
Definition mp_RUN0 (bufp : bptr) (A cap : Z) (DATA : list byte) (cw L cfg sc : Z) (s : PState) (ms : machine_state)
    : Prop :=
  exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x23 : word) (F : bvmap 5 word) (fc : bv 32) (mm : mem)
         (junk : list byte) (errv : word),
    ms = GSTs (ret_pc (Z_to_bv 64 (ZA + 352))) (Z_to_bv 64 (ZA + 352)) t0 t1 t2 (Z_to_bv 64 (A + 2)) (Z_to_bv 64 A)
           a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 L) (Z_to_bv 64 (A + 6 + L))
           (Z_to_bv 64 (Z.of_nat (length DATA) - 6 - L)) (Z_to_bv 64 sc) (Z_to_bv 64 PSTAGE) x23 t3 t4 t5 t6 F fc mm
    /\ mp_HDR A cap DATA cw L cfg sc
    /\ RHEAP s [(bufp, A, cap)] mm /\ ps_so s = stdout_init
    /\ rw_cells segs mm A [CB (length DATA) DATA; CB (Z.to_nat (cap - Z.of_nat (length DATA))) junk]
    /\ FRAME mm /\ BASE mm /\ rw_cells segs mm RERRNO [C4 errv] /\ frm0 fc.

(** From close's return: the header's checks and alloc_init. *)
Lemma mp_phaseC : forall bufp content s ms,
  mp_RDONE bufp content s ms ->
  (forall DATA A cap cw L cfg sc s1 ms1, content = map bv_unsigned DATA -> mp_RUN0 bufp A cap DATA cw L cfg sc s1 ms1 ->
 RSimAnd8More.CMonad.implMC segs (mp_main_tail bufp cw cfg (skipn (Z.to_nat (6 + L)) content)) s1
       (fun code s' ms' => pat_exit code s' ms') ms1) ->
  RSimAnd8More.CMonad.implMC segs (mp_main_rest bufp content) s (fun code s' ms' => pat_exit code s' ms') ms.
Proof.
  intros bufp content s ms RD K.
  destruct RD as (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & x23 & F & fc & mm & A
    & cap & P1v & fd & DATA & junk & errv & -> & HC & BU & FR & BA & ERR & FRM).
  spf. pose proof mp_kro as (KR1 & KR2 & KR3).
  pose proof BA as (ST & MI & RS & AUX & IMG & SE & SOF & TR).
  pose proof RS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G28 & GD0).
  pose proof BU as (P0 & FA0 & SO0 & BLK & [CAPR CAPK] & LENR & BR). unfold MAX_INPUT in CAPR.
  pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5).
  assert (LENZ : zlength content = Z.of_nat (length DATA))
    by (rewrite HC; unfold zlength; rewrite length_map; reflexivity).
  pose proof BLK as BLKB. apply (proj1 (Startup_kit.rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in BLKB.
  destruct BLKB as [BLKB _].
  apply rw_cells_bytes_at in BLKB. cbn [cells_bytes cbytes app] in BLKB. rewrite app_nil_r in BLKB.
  unfold mp_main_rest. cbv zeta. rewrite LENZ. unfold HDR_MIN.
  apply tg_implMC_evtF.
  eapply (mwA P12w.mw_len6); [lia| exact G28| exact GD0| |].
  { (* shorter than the header: the diagnostic, free, exit *)
    intros SH. apply evtF_done.
    replace (Z.of_nat (length DATA) <? 6) with true by (symmetry; apply Z.ltb_lt; lia).
    apply RSimAnd8More.CMonad.implMC_lift. cbn [io_diag Prog.io io_S].
    eapply (mp_diagC_exit DShortHdr s_short d_452);
      [reflexivity| exact KR2| reflexivity
      | unfold s_short; apply Forall_app; split; [apply mp_str_range| constructor; [lia| constructor]]
      | lia| lia| exact P0| exact SO0| exact FR| exact BA| exact ERR]. }
  intros LG. apply evtF_done.
  replace (Z.of_nat (length DATA) <? 6) with false by (symmetry; apply Z.ltb_ge; lia). cbv beta iota.
  destruct (list6 DATA ltac:(lia)) as (d0 & d1 & d2 & d3 & d4 & d5 & rest & ED). subst DATA. subst content.
  pose proof (byte_range d0) as Rd0. pose proof (byte_range d1) as Rd1. pose proof (byte_range d2) as Rd2.
  rewrite le16_cons.
  remember (bv_unsigned d0 + bv_unsigned d1 * 256) as cw eqn:Ecw.
  assert (RL : 0 <= Z.land cw 32767 <= cw) by (rewrite land15_mod; Z.div_mod_to_equations; lia).
  remember (Z.land cw 32767) as L eqn:EL.
  pose proof (u8ro_read segs mm _ _ 0 d0 (Z_to_bv 64 A) BLKB eq_refl ltac:(lia) ltac:(unfold wa; f_equal; lia)) as R0.
  pose proof (u8ro_read segs mm _ _ 1 d1 (Z_to_bv 64 (A + 1)) BLKB eq_refl ltac:(lia) ltac:(unfold wa; f_equal; lia))
    as R1.
  apply tg_implMC_evtF.
  eapply (mwA P12w.mw_cfg) with (L := L);
    [lia| lia| lia| rewrite EL, Ecw; reflexivity| exact R0| exact R1| apply rng_allF; lia| exact G28| exact GD0| |].
  { (* the config overruns the input: the diagnostic, free, exit *)
    intros OV. apply evtF_done.
    replace (Z.of_nat (length (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)) <? 6 + L) with true
      by (symmetry; apply Z.ltb_lt; lia).
    apply RSimAnd8More.CMonad.implMC_lift. cbn [io_diag Prog.io io_S].
    eapply (mp_diagC_exit DCfgOverrun s_over d_480);
      [reflexivity| exact KR3| reflexivity
      | unfold s_over; apply Forall_app; split; [apply mp_str_range| constructor; [lia| constructor]]
      | lia| lia| exact P0| exact SO0| exact FR| exact BA| exact ERR]. }
  intros NOV x10 x11. apply evtF_done.
  replace (Z.of_nat (length (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)) <? 6 + L) with false
    by (symmetry; apply Z.ltb_ge; lia).
  cbv beta iota.
  destruct (skipn4 (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest) (Z.to_nat (2 + L)) ltac:(lia))
    as (q0 & q1 & q2 & q3 & rest' & EQ4).
  assert (QB : bytes_at segs mm (A + 2 + L) (q0 :: q1 :: q2 :: q3 :: rest')).
  { rewrite <- EQ4. rewrite <- (firstn_skipn (Z.to_nat (2 + L)) (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)) in BLKB.
    apply bytes_at_app in BLKB. destruct BLKB as [_ X]. rewrite length_firstn in X.
    replace (A + Z.of_nat (Nat.min (Z.to_nat (2 + L)) (length (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest))))
      with (A + 2 + L) in X by lia.
    exact X. }
  pose proof (u8ro_read segs mm _ _ 0 q0 (Z_to_bv 64 (A + 2 + L)) QB eq_refl ltac:(lia)
    ltac:(unfold wa; f_equal; lia)) as Q0.
  pose proof (u8ro_read segs mm _ _ 1 q1 (Z_to_bv 64 (A + 2 + L + 1)) QB eq_refl ltac:(lia)
    ltac:(unfold wa; f_equal; lia)) as Q1.
  pose proof (u8ro_read segs mm _ _ 2 q2 (Z_to_bv 64 (A + 2 + L + 2)) QB eq_refl ltac:(lia)
    ltac:(unfold wa; f_equal; lia)) as Q2.
  pose proof (u8ro_read segs mm _ _ 3 q3 (Z_to_bv 64 (A + 2 + L + 3)) QB eq_refl ltac:(lia)
    ltac:(unfold wa; f_equal; lia)) as Q3.
  apply tg_implMC_evtF.
  eapply (mwA P12w.mw_bm); [lia| lia| lia| lia| exact Q0| exact Q1| exact Q2| exact Q3| apply rng_allF; lia|].
  intros y10 y11 y12 y13 y14 p n EP EN. apply evtF_done. subst p n.
  eapply RSimAnd8More.CMonad.implMC_bind. { apply RSimAnd8More.CMonad.implMC_lift. apply KAI. }
  cbv beta. intros [] s' ms' [-> ->].
  eapply (K (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest) A cap cw L _ (p12_sx8 (bv_unsigned d1))); [reflexivity|].
  unfold mp_RUN0. do 21 eexists. split; [cbv delta [mkR]; reflexivity|].
  split.
  { unfold mp_HDR. rewrite le16_cons, znth2_cons. unfold MAX_INPUT.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact BR|]. split; [lia|]. split; [exact EL|].
    split; [rewrite EL, land15_mod; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [exact Ecw|].
    split; [reflexivity|].
    split; [destruct (0 <? L); lia|].
    split; [unfold p12_sx8; destruct (Z.ltb_spec (bv_unsigned d1) 128); lia|].
    rewrite Ecw, (testbit15 _ _ Rd0 Rd1). unfold p12_sx8.
    destruct (Z.ltb_spec (bv_unsigned d1) 128);
      [rewrite (proj2 (Z.leb_gt _ _)) by lia; symmetry; apply Z.ltb_ge; lia
      | rewrite (proj2 (Z.leb_le _ _)) by lia; symmetry; apply Z.ltb_lt; lia]. }
  split; [exact P0|]. split; [exact SO0|].
  split; [exact BLK|]. split; [exact FR|]. split; [exact BA|]. split; [exact ERR| exact FRM].
Qed.

(** Main's facts after target_run. *)
Definition mp_BASE2 (mm : mem) : Prop :=
  stk segs mm LO (usp0 + -128) /\ mem_inv segs mm /\ mp_RSTAT TID mm /\ rauxv_ok mm usp0 /\ stderr_file0 mm
  /\ atx_cellsR mm.

(** free's call for the buffer (returning to [ZA + 508]) with the status in s0, then main's return and exit. *)
Lemma mp_free_return : forall (code : Z) (s : PState) (bufp : bptr) (A cap : Z)
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (mm : mem)
    (errv : word),
  RHEAP s [(bufp, A, cap)] mm -> FRAME mm -> mp_BASE2 mm -> stdout_file mm (ps_so s) ->
  rw_cells segs mm RERRNO [C4 errv] ->
  RSimAnd8More.CMonad.implMC segs (RSimAnd8More.CMonad.cmbind (RSimAnd8More.CMonad.clift (raw_free bufp)) (fun _ =>
    RSimAnd8More.CMonad.cmret code)) s (fun code s' ms' =>
    pat_exit code s' ms')
    (GSTs (Z_to_bv 64 (HeapS.s_free SY)) (Z_to_bv 64 (ZA + 508)) t0 t1 t2 (Z_to_bv 64 code) (Z_to_bv 64 A)
          (Z_to_bv 64 A) a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm).
Proof.
  intros until errv. intros P0 FR (ST & MI & RS & AUX & SE & ATX) SOF ERR. spf.
  unfold mp_MFRAME in FR.
  pose proof (KBR _ _ _ (bufp, A, cap) P0 ltac:(left; reflexivity)) as BR. cbn [blk_addr blk_size fst snd] in BR.
  pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5).
  eapply RSimAnd8More.CMonad.implMC_bind.
  { apply RSimAnd8More.CMonad.implMC_lift. eapply FREE with (lo := LO) (B := usp0) (p := bufp) (A := A) (n := cap) (errv
    := errv);
      rewrite ?(tg_errno SY); rewrite ?unsigned_lit by lia;
      first [reflexivity| exact P0| left; reflexivity| exact AUX| exact ST| exact ERR| exact MI| lia]. }
  cbv beta. intros [] s2 ms2 PO.
  destruct PO as (w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MI3 & ST3 & ERR3
    & AUX3 & HPR3 & FAE3 & SOE3 & HEAP3).
  rewrite ?unsigned_lit in ST3 by lia. rewrite ?unsigned_lit in HPR3 by lia.
  pose proof (KND _ _ _ P0) as ND.
  rewrite (KLR (bufp, A, cap) [] ND) in HPR3, HEAP3.
  apply RSimAnd8More.CMonad.implMC_ret. apply (evtF_evt segs allF). apply (mwA P12w.mw_rp); [lia| reflexivity|].
  eapply (mp_main_return sp0 argv envp TID VSP code s2 []).
  - unfold mp_MFRAME. eapply pres_rw; [exact HPR3| exact FR| left; cbn; lia].
  - exact ST3.
  - eapply mp_rstat_heap_pres; [exact HPR3| exact RS].
  - exact HEAP3.
  - rewrite SOE3. eapply (tg_stdout_pres segs SY k2 k5 mp_ordt ALN); [exact HPR3| exact SOF].
  - apply KW0F, mp_stderr_file0_wfile0. eapply (tg_stderr_pres segs SY k2 k5 mp_ordt ALN); [exact HPR3| exact SE].
  - exact MI3.
  - right. eapply mp_atxR_heap_pres; [exact HPR3| exact ATX].
  - exact HT.
Qed.

(** From alloc_init's return: target_run, the status (alloc_count's count when bit 15 of the header word [cw] is set),
    free of the buffer, main's return and exit. *)
Lemma mp_phaseD : forall bufp A cap DATA cw L cfg sc s ms,
  mp_RUN0 bufp A cap DATA cw L cfg sc s ms ->
 RSimAnd8More.CMonad.implMC segs (mp_main_tail bufp cw cfg (skipn (Z.to_nat (6 + L)) (map bv_unsigned DATA))) s
    (fun code s' ms' => pat_exit code s' ms') ms.
Proof.
  intros bufp A cap DATA cw L cfg sc s ms R0.
  destruct R0 as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & x23 & F & fc & mm
    & junk & errv & -> & HD & P0 & SO0 & BLK & FR & BA & ERR & FRM).
  spf.
  pose proof BA as (ST & MI & RS & AUX & IMG & SE & SOF & TR).
  destruct HD as (LEN6 & LENC & CAPM & BR & CW & EL & LR & LCW & ECW & ECFG & CFGR & SCR & TB).
  unfold MAX_INPUT in CAPM.
  pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5).
  pose proof BLK as BLKB. apply (proj1 (Startup_kit.rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in BLKB.
  destruct BLKB as [BLKB _].
  apply rw_cells_bytes_at in BLKB. cbn [cells_bytes cbytes app] in BLKB. rewrite app_nil_r in BLKB.
  unfold mp_main_tail. rewrite ECFG.
  apply tg_implMC_evtF. apply (mwA P12w.mw_run). apply evtF_done.
  eapply RSimAnd8More.CMonad.implMC_bind.
  { eapply TRUN with (lo := LO) (AB := usp0) (LB := [(bufp, A, cap)]) (p := bufp) (A := A) (cap := cap) (L := L)
      (errv := errv).
    all: rewrite ?(tg_errno SY).
    all: rewrite ?unsigned_lit by lia.
    - exact P0.
    - left; reflexivity.
    - rewrite zbytes_map_unsigned; exact BLKB.
    - apply map_unsigned_range.
    - unfold zlength; rewrite length_map; lia.
    - lia.
    - lia.
    - unfold zlength; rewrite length_map; lia.
    - exact TR.
    - exact SE.
    - exact AUX.
    - lia.
    - lia.
    - exact ST.
    - lia.
    - unfold driver_c.driver.PTARGET_RUN_STACK, driver_c_generalAnd3More.driver_c_general.driver.HARNESS_STACK; lia.
    - exact ERR.
    - exact MI.
    - exact FRM.
    - rewrite SO0; exact SOF.
    - reflexivity.
    - replace (usp0 + -128) with (usp0 + (-8) * 16) by lia; rewrite Z_mod_plus_full; exact SF2.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - unfold zlength; rewrite length_map; reflexivity. }
  cbv beta. intros r s1 ms1 PO.
  destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & m1 & errv1
    & -> & RR & MI1 & FRM1 & ST1 & ERR1 & AUX1 & DP & P1 & SOF1 & ATXR).
  rewrite ?unsigned_lit in ST1 by lia. rewrite ?unsigned_lit in DP by lia. rewrite (tg_errno SY) in ERR1.
  pose proof (mp_pdrv_agree _ _ _ _ DP) as AG.
  unfold mp_MFRAME in FR. apply (rw_cells_magree segs _ _ _ _ _ AG) in FR.
  2:{ intros a Ha. cbn in Ha. split; [left; lia|].
      unfold driver_c.driver.pstdout_ivs, driver_c.driver.PINIT_FLAG, driver_c.driver.PATX. cbn. lia. }
  assert (RS1 : mp_RSTAT TID m1) by (eapply mp_rstat_drv_pres; [exact DP| exact RS]).
  assert (SE1 : stderr_file0 m1).
  { eapply (tg_stderr_agree _ _ _ _ _ AG); [| exact SE]. intros a Ha. split.
    - right; left. unf_static. lia.
    - unfold driver_c.driver.pstdout_ivs, driver_c.driver.PINIT_FLAG, driver_c.driver.PATX. cbn. lia. }
  assert (BA2 : mp_BASE2 m1).
  { split; [exact ST1|]. split; [exact MI1|]. split; [exact RS1|]. split; [exact AUX1|].
    split; [exact SE1| exact ATXR]. }
  clear AG DP.
  rewrite TB.
  apply tg_implMC_evtF. eapply (mwA P12w.mw_runret); [lia| intros SPOS| intros SNEG].
  - (* 0 or more: target_run's status *)
    apply evtF_done.
    replace (sc <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    apply tg_liftret.
    eapply mp_free_return; [exact P1| exact FR| exact BA2| exact SOF1| exact ERR1].
  - (* negative: alloc_count's count *)
    apply evtF_done.
    replace (sc <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
    eapply tg_liftbindret; [apply KAC|].
    cbv beta. intros n s2 ms2 (-> & -> & ->).
    apply tg_implMC_evtF. eapply (mwA P12w.mw_count) with (n := 0); [lia|].
    intros x11. apply evtF_done.
    unfold COUNT_MAX. change (if 0 <? 251 then 0 else 251) with 0.
    eapply mp_free_return; [exact P1| exact FR| exact BA2| exact SOF1| exact ERR1].
Qed.

End B.

(** Main from [ZA + 48] with two arguments. *)
Lemma mp_from_P1 : forall (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw)
    (arg0 arg1 : list byte) (TID : Z) (ms : machine_state),
  driver_c.driver.dvalid_sp sp0 argv envp -> valid_argv argv -> argv = [arg0; arg1] -> 0 < TID < 4194304 ->
  mp_P1 sp0 argv envp uid hw draw TID ms ->
  RSimAnd8More.CMonad.implMC segs (RSimAnd8More.CMonad.cmbind (RSimAnd8More.CMonad.clift (read_all Prog.io raw_malloc
    raw_free (driver_c.driver.PREAD_STAGE SY)
    (map bv_unsigned arg1)))
              (fun ra => match ra with RdExit => RSimAnd8More.CMonad.cmret 2 | RdDone buf content => mp_main_rest buf
                content end))
    (ps_init (reservedZ segs) ATOP) (fun code s' ms' => pat_exit code s' ms') ms.
Proof.
  intros sp0 argv envp uid hw draw arg0 arg1 TID ms VSP VARGV EARGV HT HP1.
  destruct HP1 as (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6
    & fc & mm & j8 & -> & FR & BA & HP & ERR & FRM & SJ).
  eapply RSimAnd8More.CMonad.implMC_bind.
  { apply RSimAnd8More.CMonad.implMC_lift. eapply (mp_read_all sp0 argv envp uid hw draw arg0 arg1 TID j8 s4 s5 s6 s7 s8
    s9 s10 s11
    VSP VARGV EARGV HT);
      [exact FR| exact BA| exact HP| exact ERR| exact FRM| exact SJ]. }
  cbv beta. intros ra s' ms' PB. destruct ra as [|buf content]; cbn [mp_POSTB] in PB.
  - apply RSimAnd8More.CMonad.implMC_ret. apply evt_done. exact PB.
  - eapply (mp_phaseC sp0 argv envp uid hw draw TID j8 s4 s5 s6 s7 s8 s9 s10 s11 VSP HT); [exact PB|].
    intros DATA A cap cw L cfg sc s1 ms1 HC R0. rewrite HC.
    exact (mp_phaseD sp0 argv envp uid hw draw TID j8 s4 s5 s6 s7 s8 s9 s10 s11 VSP HT buf A cap DATA cw L cfg sc s1
      ms1 R0).
Qed.

(** The closing theorem: main's statement in the driver contract ([pmain_stmt] of Prog/driver_c.v). *)
Theorem mp_cw : driver_c.driver.pmain_stmt segs SY k2 k5 k7 ipc phdrs.
Proof.
  intros sp0 argv envp uid hw draw ms VSP VARGV VENVP HSEC AM.
  destruct (Z.eq_dec (Z.of_nat (length argv)) 2) as [E2|NE2];
    [| exact (mp_usage sp0 argv envp uid hw draw VSP HSEC VARGV ms AM NE2)].
  destruct argv as [|arg0 [|arg1 [|x l]]] eqn:EARGV; cbn in E2; try lia. rewrite <- EARGV in *.
  rewrite (mp_main_model_eq argv arg0 arg1 EARGV).
  apply tg_implMC_evtF.
  eapply (mp_to_P1 sp0 argv envp uid hw draw VSP HSEC arg0 arg1); [exact EARGV| exact AM|].
  intros TID ms' HT HP1. apply evtF_done.
  exact (mp_from_P1 sp0 argv envp uid hw draw arg0 arg1 TID ms' VSP VARGV EARGV HT HP1).
Qed.

End MP.
End MainT.
