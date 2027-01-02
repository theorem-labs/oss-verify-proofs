(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/UwB_pre.v, SHA-256
   3cbbab07e9a61701712465924d932ae31a3a4be838090783b9dba1180b2edba5; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: one tactic that nothing uses left out; loads and names of other files brought up
   to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/UwB_pre.v, SHA-256
   c9ca52860f2d886b9258554f5af79173d6a405dff63019db928971baf8508e38; with the module paths and addresses of this target.
   *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More.
Import Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Tac
  InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  Stdio_kitAndRtCells.
Import BImg Stdio_kitAndRtCells.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface.
Import C8_Iface.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABase.

Import C8_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.
Import KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require Import U2AShadow U2AKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require Import
  U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require
  U2ABlobAndU2AStore
  U2AArrAnd3More.
Import U2ABlobAndU2AStore.U2ABlob U2AArrAnd3More.UwAKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  U2GlueAndU2Client U2BCall U2IfaceAnd2More U2BKit_p04 UwB_copy.
Import U2BObj U2GlueAndU2Client.U2BClient U2BCall U2IfaceAnd2More.U2BIface U2IfaceAnd2More.U2BIfaceS U2BKit_p04
  UwB_copy.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require UwA_copy_general.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_FastStepsAndStepDiet MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.

Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.
Local Ltac znorm ::= UwA_copy_general.UwA_copy.znorm_of_UwA_copy.

Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32).
  Variables (Fu Zs S lo : Z) (RNG : footprint).
  Notation SP := (bv_unsigned sp).
  Hypothesis LOS : lo <= SP - (112 + 4096).
  Hypothesis LOC : ATOP + 4096 <= lo.
  Hypothesis SP16 : SP mod 16 = 0.
  Hypothesis SPT : SP + 16 < KEND.
  Hypothesis ZSE : Zs = Fu + 32.
  Hypothesis FU256 : Fu mod 256 = 0.
  Hypothesis FUB : ablk Fu (Fu + 256).
  Hypothesis SB : ablk S (S + 7176).
  Hypothesis S16 : S mod 16 = 0.
  Hypothesis RSTK : rng RNG lo (SP - lo).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RZ : rng RNG Zs 112.
  Hypothesis RSZ : rng RNG (Z.shiftr Zs 3 + 2147450880) 14.
  Hypothesis RS : rng RNG S 7176.
  Hypothesis RSS : rng RNG (Z.shiftr S 3 + 2147450880) 897.

  Notation FRc j8 := (CB 8 j8 :: uw_FR ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

  Section Entry.
  Variables (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : amem) (cout copy mode : Z).
  Variables (next_in avail_in total_in next_out avail_out total_out msg opaque data_type adler reserved p1 p2 p3 : word).
  Variables (last wrap havedict flags dmax check total head hold bits
             length offset extra lencode distcode lenbits distbits ncode nlen ndist have next : word).
  Hypothesis ST : stk bsegs m lo SP.
  Hypothesis MI : mem_inv bsegs m.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis STRM : rw_cells bsegs m Zs (strm_cells next_in avail_in total_in next_out avail_out total_out msg (Z_to_bv 64 S)
                                    (Z_to_bv 64 A_ZCALLOC) (Z_to_bv 64 A_ZCFREE) opaque data_type adler reserved p1 p2 p3).
  Hypothesis SHZ : shadow_bytes m (Z.shiftr Zs 3 + 2147450880) (Z.shiftr Zs 3 + 2147450880 + 14) (fun _ => 0).
  Hypothesis SHS : shadow_bytes m (Z.shiftr S 3 + 2147450880) (Z.shiftr S 3 + 2147450880 + 897) (fun _ => 0).

  Local Ltac uw_setup :=
    unfold A_UPDATEWINDOW, A_ZCALLOC, A_ZCFREE, AMALLOC_SYM, strm_cells, istate_cells, uw_FR in *;
    pose proof (bv_unsigned_in_range 64 sp) as RSP; unfold bv_modulus in RSP; cbn in RSP; unfold KEND in SPT;
    atop_facts; pose proof (ablk_lin _ _ FUB) as (FB1 & FB2 & FB3 & FB4); unfold AIMG_HI in FB1;
    pose proof (ablk_lin _ _ SB) as (SB1 & SB2 & SB3 & SB4); unfold AIMG_HI in SB1;
    assert (Z8 : Zs mod 8 = 0) by (subst Zs; Z.div_mod_to_equations; lia);
    assert (S8 : S mod 8 = 0) by (Z.div_mod_to_equations; lia).

  Lemma uw_preO : forall (Wd wn wh : Z), 0 < Wd < 2^64 ->
    rw_cells bsegs m S (istate_cells (Z_to_bv 64 Zs) (Z_to_bv 64 mode) last wrap havedict flags dmax check total head (Z_to_bv 64 15)
                                     (Z_to_bv 64 32768) (Z_to_bv 64 wh) (Z_to_bv 64 wn)
                                     (Z_to_bv 64 Wd) hold bits length offset extra lencode distcode lenbits distbits ncode nlen ndist have next) ->
    evtF bsegs RNG (fun ms' => exists m' (j8 : list byte),
        ms' = MS (mkR ra (Z_to_bv 64 (SP + -112)) gp tp t0 t1 t2 (Z_to_bv 64 (S + 72)) (Z_to_bv 64 (6341952 + cout))
                     (Z_to_bv 64 32768) (Z_to_bv 64 Wd) (Z_to_bv 64 0) a3 a4 a5 a6 a7
                     (Z_to_bv 64 (S + 88)) (Z_to_bv 64 copy) s4 (Z_to_bv 64 2147450880) (Z_to_bv 64 S)
                     (Z_to_bv 64 (Z.shiftr (S + 88) 3 + 2147450880)) (Z_to_bv 64 (Z.shiftr (S + 72) 3 + 2147450880)) s9 s10 s11 t3 t4 t5 t6)
                 FR (Z_to_bv 64 0x94a9c) fc None m' (seg_rom bsegs)
        /\ munch [(SP - 112, SP)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (SP + -112)
        /\ rw_cells bsegs m' (SP + -112) (FRc j8))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Zs) (Z_to_bv 64 (6341952 + cout)) (Z_to_bv 64 copy) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 A_UPDATEWINDOW) fc None m (seg_rom bsegs)).
  Proof using All.
    intros Wd wn wh WDR SSC. uw_setup.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose (W := [(SP - 112, SP)]).
    assert (DJZ : disjoint_from W (Z.shiftr Zs 3 + 2147450880) (Z.shiftr Zs 3 + 2147450880 + 14 - (Z.shiftr Zs 3 + 2147450880))).
    { subst W. cbn [disjoint_from]. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold ablk, AIMG_HI, KLS in FUB, SB. Z.div_mod_to_equations. lia. }
    assert (DJS : disjoint_from W (Z.shiftr S 3 + 2147450880) (Z.shiftr S 3 + 2147450880 + 897 - (Z.shiftr S 3 + 2147450880))).
    { subst W. cbn [disjoint_from]. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold ablk, AIMG_HI, KLS in FUB, SB. Z.div_mod_to_equations. lia. }
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl bsegs m) as WM. subst W.
    zstep.
    carve_frame 112%nat ST.
    zrung [0x94a9c].
    apply evtF_done. eexists _, _. split; [reflexivity|].
    replace (SP - 112) with (SP + -112) by lia.
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ST| exact FR0].
  Qed.

  Lemma uw_preN : forall (wsize whave wnext : word),
    rw_cells bsegs m S (istate_cells (Z_to_bv 64 Zs) (Z_to_bv 64 mode) last wrap havedict flags dmax check total head (Z_to_bv 64 15)
                                     wsize whave wnext
                                     (Z_to_bv 64 0) hold bits length offset extra lencode distcode lenbits distbits ncode nlen ndist have next) ->
    evtF bsegs RNG (fun ms' => exists m' (j8 : list byte) (a4' : word),
        ms' = MS (mkR (Z_to_bv 64 0x94a0c) (Z_to_bv 64 (SP + -112)) gp tp t0 t1 t2 (Z_to_bv 64 1) (Z_to_bv 64 (6341952 + cout))
                     (Z_to_bv 64 32768) (Z_to_bv 64 32768) (Z_to_bv 64 1) (Z_to_bv 64 A_ZCALLOC) a4' a5 a6 a7
                     (Z_to_bv 64 (S + 88)) (Z_to_bv 64 copy) s4 (Z_to_bv 64 2147450880) (Z_to_bv 64 S)
                     (Z_to_bv 64 (Z.shiftr (S + 88) 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6)
                 FR (Z_to_bv 64 AMALLOC_SYM) fc None m' (seg_rom bsegs)
        /\ munch [(SP - 112, SP)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (SP + -112)
        /\ rw_cells bsegs m' (SP + -112) (FRc j8))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Zs) (Z_to_bv 64 (6341952 + cout)) (Z_to_bv 64 copy) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 A_UPDATEWINDOW) fc None m (seg_rom bsegs)).
  Proof using All.
    intros wsize whave wnext SSC. uw_setup.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose (W := [(SP - 112, SP)]).
    assert (DJZ : disjoint_from W (Z.shiftr Zs 3 + 2147450880) (Z.shiftr Zs 3 + 2147450880 + 14 - (Z.shiftr Zs 3 + 2147450880))).
    { subst W. cbn [disjoint_from]. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold ablk, AIMG_HI, KLS in FUB, SB. Z.div_mod_to_equations. lia. }
    assert (DJS : disjoint_from W (Z.shiftr S 3 + 2147450880) (Z.shiftr S 3 + 2147450880 + 897 - (Z.shiftr S 3 + 2147450880))).
    { subst W. cbn [disjoint_from]. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold ablk, AIMG_HI, KLS in FUB, SB. Z.div_mod_to_equations. lia. }
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl bsegs m) as WM. subst W.
    zstep.
    carve_frame 112%nat ST.
    zrung [0x94a08].
    zs.
    zs. zs. zs. zs.
    apply evtF_done. eexists _, _, _. split; [reflexivity|].
    replace (SP - 112) with (SP + -112) by lia.
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ST| exact FR0].
  Qed.
  End Entry.

  Lemma uw_midN : forall (u5 u6 u7 b1 b2 b3 b4 b5 b6 b7 u28 u29 u30 u31 v0 v4 v7 v9 v10 v11 : word) m (Wd cout copy mode : Z)
      (last wrap havedict flags dmax check total head wsize whave wnext hold bits
       length offset extra lencode distcode lenbits distbits ncode nlen ndist have next : word),
    0 < Wd < 2^64 ->
    stk bsegs m lo (SP + -112) -> mem_inv bsegs m ->
    rw_cells bsegs m S (istate_cells (Z_to_bv 64 Zs) (Z_to_bv 64 mode) last wrap havedict flags dmax check total head (Z_to_bv 64 15)
                                     (Z_to_bv 64 0) whave wnext
                                     (Z_to_bv 64 0) hold bits length offset extra lencode distcode lenbits distbits ncode nlen ndist have next) ->
    shadow_bytes m (Z.shiftr S 3 + 2147450880) (Z.shiftr S 3 + 2147450880 + 897) (fun _ => 0) ->
    evtF bsegs RNG (fun ms' => exists m' (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
        ms' = MS (mkR (Z_to_bv 64 0x94a0c) (Z_to_bv 64 (SP + -112)) gp tp x5 x6 x7 (Z_to_bv 64 (S + 72)) (Z_to_bv 64 (6341952 + cout))
                     x10 x11 x12 x13 x14 x15 x16 x17
                     (Z_to_bv 64 (S + 88)) (Z_to_bv 64 copy) v4 (Z_to_bv 64 2147450880) (Z_to_bv 64 S)
                     (Z_to_bv 64 (Z.shiftr (S + 88) 3 + 2147450880)) (Z_to_bv 64 (Z.shiftr (S + 72) 3 + 2147450880)) v9 v10 v11 x28 x29 x30 x31)
                 FR (Z_to_bv 64 0x94a9c) fc None m' (seg_rom bsegs)
        /\ munch [(S + 68, S + 96)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (SP + -112)
        /\ rw_cells bsegs m' S (istate_cells (Z_to_bv 64 Zs) (Z_to_bv 64 mode) last wrap havedict flags dmax check total head (Z_to_bv 64 15)
                                     (Z_to_bv 64 32768) (Z_to_bv 64 0) (Z_to_bv 64 0)
                                     (Z_to_bv 64 Wd) hold bits length offset extra lencode distcode lenbits distbits ncode nlen ndist have next))
      (MS (mkR (Z_to_bv 64 0x94a0c) (Z_to_bv 64 (SP + -112)) gp tp u5 u6 u7 v0 (Z_to_bv 64 (6341952 + cout))
               (Z_to_bv 64 Wd) b1 b2 b3 b4 b5 b6 b7
               (Z_to_bv 64 (S + 88)) (Z_to_bv 64 copy) v4 (Z_to_bv 64 2147450880) (Z_to_bv 64 S)
               (Z_to_bv 64 (Z.shiftr (S + 88) 3 + 2147450880)) v7 v9 v10 v11 u28 u29 u30 u31)
          FR (Z_to_bv 64 0x94a0c) fc None m (seg_rom bsegs)).
  Proof using All.
    intros until next. intros WDR ST MI SSC SHS.
    unfold istate_cells in *.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP. unfold KEND in SPT.
    atop_facts. pose proof (ablk_lin _ _ SB) as (SB1 & SB2 & SB3 & SB4). unfold AIMG_HI in SB1.
    assert (S8 : S mod 8 = 0) by (Z.div_mod_to_equations; lia).
    pose (W := [(S + 68, S + 96)]).
    assert (DJS : disjoint_from W (Z.shiftr S 3 + 2147450880) (Z.shiftr S 3 + 2147450880 + 897 - (Z.shiftr S 3 + 2147450880))).
    { subst W. cbn [disjoint_from]. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold ablk, AIMG_HI, KLS in SB. Z.div_mod_to_equations. lia. }
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl bsegs m) as WM. subst W.
    zrung [0x94a9c].
    apply evtF_done. do 16 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption| exact SSC].
  Qed.
End S.
End CANSEC1.
