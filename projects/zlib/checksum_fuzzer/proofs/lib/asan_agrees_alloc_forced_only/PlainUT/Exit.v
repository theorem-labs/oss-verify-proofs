(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Exit.v (lines 1-183), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 1 section
   lemma; pexit_prefix_spec proved by zshared/P5w.v's pexit_top (exit's code read by code_okb checks) in place of its
   own walk; address numerals written as their Symbols.v names (parse-only abbreviations, so each term is today's). *)
(* Modified by Theorem Labs, 2026-12: 16 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is removed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Arr Bytes ITree Nodes Decode SysStep RegsEquiv.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require StrFun SharedWalkLemmas
  Startup_kit Amo_tac.
Import StrFun SharedWalkLemmas.STRW_tac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.Startup_kit Amo_tac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Driver.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require Import F_syscalls Startup_A StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0 Require Import PImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require Import F_atexit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt P5w.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Prog Require HeapS.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require Rec_Ubsan.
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
Local Ltac zs_idioms ::= SFModel.zs_idioms_sf.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= StepF.step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= StepF.zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Import ITree.Exc.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Notation rsegs := PImg.psegs.

Lemma p_Exit_spec : forall (code : Z) (Q : Empty_set -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 code ->
  impl rsegs (at_node rsegs) (enode (NExit code) dec_exit) (epost Q)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 Symbols.Ubsan.s__Exit) fc None m (seg_rom rsegs)).
Proof.
  intros until m. intros MI ->.
  pose proof (wmono_refl rsegs m) as WM.
  apply impl_enode. do 2 lstep. step_ecall.
  split; [ at_node_red; split; [right; reflexivity | reflexivity] | intros rsp a H; cbn in H; discriminate H].
Qed.

Lemma p_Exit_specM : forall {St : Type} (s : St) (code : Z) (Q : Empty_set -> St -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 code ->
  implM rsegs (msys (NExit code) dec_exit) s Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 Symbols.Ubsan.s__Exit) fc None m (seg_rom rsegs)).
Proof.
  intros until m. intros MI ->.
  pose proof (wmono_refl rsegs m) as WM.
  apply implM_sys. do 2 lstep. step_ecall.
  split; [ at_node_red; split; [right; reflexivity | reflexivity] | intros rsp a H; cbn in H; discriminate H].
Qed.


Definition pexit_prefix_post (sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo code t : Z) (td0 td1 td2 td3 ra : word) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (Z_to_bv 64 0x15e74) (Z_to_bv 64 (bv_unsigned sp + -16)) gp (Z_to_bv 64 RTP) t0 t1 t2 (Z_to_bv 64 code) s1
                 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 Symbols.Ubsan.s___stdio_exit) fc None m' (seg_rom rsegs)
    /\ munch
      [(bv_unsigned sp - 64, bv_unsigned sp); (Symbols.Ubsan.s_exit_exit_lock, Symbols.Ubsan.s___stack_chk_guard);
      (Symbols.Ubsan.s___do_fini___finalized, 0x1fc79); (PATX, PATX + PATX_N)]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp + -16)
    /\ rw_cells rsegs m' (bv_unsigned sp + -16) [C8 s0; C8 ra]
    /\ rw_cells rsegs m' RTD [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)]
    /\ rw_cells rsegs m' Symbols.Ubsan.s_exit_exit_lock [C4 (Z_to_bv 64 t)]
    /\ rw_cells rsegs m' Symbols.Ubsan.s___do_fini___finalized [C1 (Z_to_bv 8 1)].

Lemma pexit_prefix_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (code t : Z) (td0 td1 td2 td3 : word) (cdt thr sec : byte) (tm1 : word),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m RTD [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)] ->
  rw_cells rsegs m Symbols.Ubsan.s_exit_exit_lock [C4 z64] ->
  rw_cells rsegs m 0x1ea10 [C8 (Z_to_bv 64 Symbols.Ubsan.s_stderr); C8 (Z_to_bv 64 Symbols.Ubsan.s___fini)] ->
  rw_cells rsegs m Symbols.Ubsan.s___fini [C8 (Z_to_bv 64 Symbols.Ubsan.s___do_fini)] ->
  rw_cells rsegs m Symbols.Ubsan.s___do_fini___finalized [C1 (Z_to_bv 8 0)] ->
  rw_cells rsegs m 0x1e9b8 [C8 (Z_to_bv 64 Symbols.Ubsan.s___cxa_finalize); C8 z64] ->
  rw_cells rsegs m Symbols.Ubsan.s___dso_handle [C8 (Z_to_bv 64 Symbols.Ubsan.s___dso_handle)] ->
  rw_cells rsegs m PLIBC [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
  (atx_cells0 m \/ atx_cellsR m) ->
  mem_inv rsegs m ->
  tp = Z_to_bv 64 RTP -> a0 = Z_to_bv 64 code ->
  (0 < t < 4194304)%Z -> (lo <= bv_unsigned sp - 64)%Z -> (Symbols.Ubsan.Seg.top <= lo)%Z ->
  evt rsegs (pexit_prefix_post sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo code t td0 td1 td2 td3 ra m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 Symbols.Ubsan.s_exit) fc None m (seg_rom rsegs)).
Proof.
  exact (P5w.pexit_top rsegs Symbols.Ubsan.s_exit Symbols.Ubsan.s____environ Symbols.Ubsan.s_exit_exit_lock
    Symbols.Ubsan.s___stack_chk_guard Symbols.Ubsan.s___funcs_on_exit Symbols.Ubsan.s___libc_exit_fini
    Symbols.Ubsan.s___stdio_exit Symbols.Ubsan.s__Exit Symbols.Ubsan.s___libc Symbols.Ubsan.s_finished_atexit
    Symbols.Ubsan.s_oft_in_callback (Symbols.Ubsan.Sec.s_got + 0x88) Symbols.Ubsan.s_stderr Symbols.Ubsan.s___fini
    Symbols.Ubsan.s___do_fini Symbols.Ubsan.s___do_fini___finalized Symbols.Ubsan.s_read_stage
    (Symbols.Ubsan.Sec.s_got + 0x30) Symbols.Ubsan.s___cxa_finalize Symbols.Ubsan.s___dso_handle Symbols.Ubsan.Seg.top
    (Symbols.Ubsan.Sec.s_got + 0x90) Symbols.Ubsan.s__fini (Symbols.Ubsan.Sec.s_got + 0x38)
    Symbols.Ubsan.s___EH_FRAME_LIST_END__ PATX_N atx_addr atx_cells0 atx_cellsR funcs_on_exit_post eq_refl
    atx_cells0_munch atx_cellsR_munch eq_refl funcs_on_exit_spec (HeapS.HeapS.s___fini_eq_s_stderr Rec_Ubsan.rec)
    ltac:(apply CodeAt.code_okb_sound; vm_compute; reflexivity)
    ltac:(apply CodeAt.code_okb_sound; vm_compute; reflexivity)
    ltac:(apply CodeAt.code_okb_sound; vm_compute; reflexivity)
    ltac:(apply CodeAt.code_okb_sound; vm_compute; reflexivity)
    ltac:(apply CodeAt.code_okb_sound; vm_compute; reflexivity)
    ltac:(vm_compute; reflexivity)).
Qed.

Section ExitProof.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis stdio_exit_spec : stdio_exit_spec_stmt get_so set_so.

  Lemma exit_spec : forall (s : St) (Q : Empty_set -> St -> machine_state -> Prop)
      ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (code t : Z) (td0 td1 td2 td3 guard : word)
      (cdt thr sec : byte) (tm1 : word),
    stk rsegs m lo (bv_unsigned sp) ->
    rw_cells rsegs m RTD [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)] ->
    rw_cells rsegs m Symbols.Ubsan.s_exit_exit_lock [C4 z64] ->
    rw_cells rsegs m 0x1ea10 [C8 (Z_to_bv 64 Symbols.Ubsan.s_stderr); C8 (Z_to_bv 64 Symbols.Ubsan.s___fini)] ->
    rw_cells rsegs m Symbols.Ubsan.s___fini [C8 (Z_to_bv 64 Symbols.Ubsan.s___do_fini)] ->
    rw_cells rsegs m Symbols.Ubsan.s___do_fini___finalized [C1 (Z_to_bv 8 0)] ->
    rw_cells rsegs m 0x1e9b8 [C8 (Z_to_bv 64 Symbols.Ubsan.s___cxa_finalize); C8 z64] ->
    rw_cells rsegs m Symbols.Ubsan.s___dso_handle [C8 (Z_to_bv 64 Symbols.Ubsan.s___dso_handle)] ->
    rw_cells rsegs m Symbols.Ubsan.s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    (atx_cells0 m \/ atx_cellsR m) ->
    rw_cells rsegs m Symbols.Ubsan.Sec.s_bss_p30810 [C8 z64] -> rw_cells rsegs m Symbols.Ubsan.s___stdin_used [C8 z64]
      ->
    rw_cells rsegs m Symbols.Ubsan.s___stdout_used [C8 (Z_to_bv 64 RSTDOUT)]
      -> rw_cells rsegs m Symbols.Ubsan.s___stderr_used [C8 (Z_to_bv 64 RSTDERR)] ->
    stdout_file m (get_so s) -> stderr_file m ->
    rw_cells rsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] -> rw_cells rsegs m ssp_guard [C8 guard] ->
    mem_inv rsegs m ->
    tp = Z_to_bv 64 RTP -> a0 = Z_to_bv 64 code ->
    (0 < t < 4194304)%Z -> (lo <= bv_unsigned sp - 176)%Z -> (Symbols.Ubsan.Seg.top <= lo)%Z ->
    (bv_unsigned sp < 2^47)%Z ->
    implM rsegs (Driver.exit_model (io_S get_so set_so) code) s Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 Symbols.Ubsan.s_exit) fc None m (seg_rom rsegs)).
  Proof using St get_so set_so stdio_exit_spec. ltac2:(PinC.pin_clear [@St; @get_so; @set_so; @stdio_exit_spec]).
    intros until tm1. intros ST TDa EXL GF FA FIN GCX DSO LCH ATX OFL SIN SOU SEU SOF SEF GG GU MI -> -> Ht LO LOLO SP47.
    unfold got_ssp, ssp_guard in GG, GU.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    destruct SOF as (flg & mode & tail & bufb & SOF1 & SOF2 & SOF3 & SOF4 & SOF5 & SOF6).
    destruct SEF as (flg' & mode' & ee & wend' & tail' & SEF1).
    unfold file_cells in SOF1, SEF1.
    unfold Driver.exit_model.
    eapply (implM_bind rsegs _ _ s
              (fun _ _ ms' => exists sp' gp' tp' x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m',
                 ms' = MS (mkR (Z_to_bv 64 0x15e74) sp' gp' tp' x5 x6 x7 (Z_to_bv 64 code) x9 x10 x11 x12 x13 x14 x15 x16 x17
                               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                          F (Z_to_bv 64 0x15e74) fc None m' (seg_rom rsegs))).
    -
      change (io_exit (io_S get_so set_so)) with (stdout_exit_flush get_so set_so).
      assert (EPATX : PATX = ltac:(let v := eval cbv in PATX in exact v)) by reflexivity.
      assert (EPATXN : PATX_N = ltac:(let v := eval cbv in PATX_N in exact v)) by reflexivity.
      unfold implM. iprefix.
      call pexit_prefix_spec; [exact ST | exact TDa | exact EXL | exact GF | exact FA | exact FIN | exact GCX | exact DSO | exact LCH | exact ATX | exact MI
                              | reflexivity | reflexivity | lia | lia | lia | ].
      name_sp sp (-16)%Z.
      pose proof stdio_exit_spec as SE. unfold stdio_exit_spec_stmt, implM, got_ssp, ssp_guard, GLOBALS_TOP in SE.
      apply evt_done. eapply impl_epost_mono; [eapply SE|].
      all: lazymatch goal with
           | |- forall _, _ =>
               intros [[] s'] ms' PO; cbn [fst snd] in PO; unfold stdio_exit_post in PO;
               destruct_exs PO; destruct PO as (E & PO); subst ms'; cbn [fst snd];
               replace (ret_pc (Z_to_bv 64 0x15e74)) with (Z_to_bv 64 0x15e74) by (symmetry; apply ret_pc_even; [lia|reflexivity]);
               repeat eexists; cbv delta [mkR]; reflexivity
           | |- stdout_file _ _ => exists flg, mode, tail, bufb; exact (conj SOF1 (conj SOF2 (conj SOF3 (conj SOF4 (conj SOF5 SOF6)))))
           | |- stderr_file _ => exists flg', mode', ee, wend', tail'; exact SEF1
           | |- _ => unname_sp; first [ hyp_by_addr | reflexivity | lia ]
           end.
    -
      clear SOF1 SOF2 SOF3 SOF4 SOF5 SOF6 SEF1.
      intros [] s' ms' PO. destruct_exs PO. subst ms'.
      apply implM_sys. do 4 lstep. step_ecall.
      split; [ at_node_red; split; [right; reflexivity | reflexivity] | intros rsp a H; cbn in H; discriminate H].
  Qed.
End ExitProof.
