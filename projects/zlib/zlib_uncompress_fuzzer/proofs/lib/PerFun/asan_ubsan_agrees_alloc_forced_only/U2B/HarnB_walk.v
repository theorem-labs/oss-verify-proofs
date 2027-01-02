(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U1B/HarnB_walk.v, SHA-256
   168b96046f86644858f3bdac953d52939fb570a3d90b2263f3b01c53cb012ac3 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/HarnB_walk.v, SHA-256
   4f1a5c763326aeaab86ac2a60ae2916900b090ee4e122962355c0d455d819a1f; the statements and proofs of the first file, with
   the load lines and settings of the second. *)
(* The harness and uncompress in the ASan+UBSan program, as U2A/HarnA_walk.v for the ASan program: the same frames,
   sizes and slots.  uncompress tests destLen for null and for its alignment before it loads the shadow byte. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More.
Import Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac InitMem
  SysStepAndMonadX.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem
  SysStepAndMonadX.SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  Stdio_kitAndRtCells.
Import BImg Stdio_kitAndRtCells.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.ck Require C8_Iface.
Import C8_Iface.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABase.

Import C8_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABytes.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.zshared Require KitCore_general.
Import KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require Import U2AShadow U2AKit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require Import
  U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require
  U2ABlobAndU2AStore
  U2AArrAnd3More.
Import U2ABlobAndU2AStore.U2ABlob U2AArrAnd3More.UwAKit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  U2GlueAndU2Client U2BCall U2IfaceAnd2More U2cB_pre U2cB_epi U2BKit_p04.
Import U2BObj U2GlueAndU2Client.U2BClient U2BCall U2GlueAndU2Client.U2BGlue U2IfaceAnd2More.U2BIface
  U2IfaceAnd2More.U2BIfaceS U2cB_pre U2cB_epi U2BKit_p04.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw StrFun.
Import STRW_memsetAndRunDraw.RunDraw StrFun.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun Require ZArithSel.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_FastStepsAndStepDiet MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.

Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.

From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].

Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32).
  Variables (D n lo SPA : Z) (RNG : footprint).
  Notation SP := (bv_unsigned sp).
  (* the harness's frame with its alignment, then uncompress's frame, then uncompress2_z's stack *)
  Definition H_STACK : Z := 128 + 48 + UC_STACK.
  Hypothesis LOS : lo <= SP - H_STACK.
  Hypothesis LOC : ATOP + 4096 <= lo.
  Hypothesis SP16 : SP mod 16 = 0.
  Hypothesis SPT : SP + 16 < KEND.
  Hypothesis ESPA : SPA = SP - 96 - SP mod 32.
  Hypothesis RSTK : rng RNG lo (SP - lo).
  Hypothesis RI : rng_aimg RNG.
  Local Ltac acc_hint ::=
    lazymatch goal with
    | |- acc_in _ (Z_to_bv 64 (SPA + _)%Z, _) => solve_acc_with RSTK
    | |- acc_in _ (Z_to_bv 64 SPA, _) => solve_acc_with RSTK
    | |- _ => acc_hint_sh
    end.

  Definition HFRB : list cell := [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

  Lemma hspa_props : SP - 112 <= SPA <= SP - 96 /\ SPA mod 32 = 0 /\ (SP + -96) - (SP + -96) mod 2^5 = SPA.
  Proof. rewrite ESPA. change (2^5) with 32. Z.div_mod_to_equations. lia. Qed.

  Lemma h_pre : forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m,
    stk bsegs m lo SP -> mem_inv bsegs m ->
    rt_got m -> rt_shbase m -> u2_img m -> rt_suar m ->
    evtF bsegs RNG (fun ms' => exists m' (jA : list byte),
        ms' = MS (mkR (Z_to_bv 64 0x8c9a8) (Z_to_bv 64 SPA) gp tp t0 t1 t2 sp (Z_to_bv 64 SPA) (Z_to_bv 64 64) (Z_to_bv 64 891704)
                     (Z_to_bv 64 1) a3 a4 a5 a6 a7
                     s2 (Z_to_bv 64 n) (Z_to_bv 64 D) (Z_to_bv 64 2147450880) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 FR (Z_to_bv 64 ASM0) fc None m' (seg_rom bsegs)
        /\ munch [(SP - 112, SP)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
        /\ rw_cells bsegs m' (SP + -64) HFRB /\ rw_cells bsegs m' SPA [CB 32 jA]
        /\ stk bsegs m' lo SPA /\ stk bsegs m' (SPA + 32) (SP + -64))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 A_HARNESS) fc None m (seg_rom bsegs)).
  Proof using All.
    intros until m. intros ST MI GOT SHB (GSU & GZC) SUA. unfold rt_suar in SUA.
    unfold A_HARNESS, H_STACK, UC_STACK, AGOT_SUAR, ASUAR, ASM0, HFRB in *.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP. unfold KEND in SPT.
    atop_facts.
    pose proof hspa_props as (SPAB & SPA32 & ESPA').
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(SP - 112, SP)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
    zstep.
    carve_frame 64%nat ST. carve_frame 32%nat ST.
    zstep.
    do 8 zstep.
    zstep.
    zstep.
    change 18446744073709551584 with (2^64 - 2^5). rewrite land_align_down by lia. rewrite ESPA'.
    release_frame FR1 ST (SP + -64).
    destruct (stk_split bsegs _ lo (SPA + 32) (SP + -64) ST ltac:(lia)) as [ST1 STG]. clear ST.
    destruct (stk_carve bsegs _ lo (SPA + 32) 32 ST1 ltac:(cbn; lia)) as [STL [jA FRA]]. clear ST1.
    change (Z.of_nat 32) with 32 in STL, FRA. replace (SPA + 32 - 32) with SPA in STL, FRA by lia.
    zrung [0x8c9a4].
    zs.
    apply evtF_done. eexists _, _. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [exact FR0|]. split; [exact FRA|]. split; [exact STL| exact STG].
  Qed.

  Variables (F1 FLG : Z).
  Hypothesis F164 : F1 mod 64 = 0.
  Hypothesis F1B : ablk F1 (F1 + 64).
  Hypothesis RF1 : rng RNG F1 64.
  Hypothesis RSF1 : rng RNG (Z.shiftr F1 3 + 2147450880) 8.

  Definition c1z8 : list cell := Eval cbv in repeat (C1 (Z_to_bv 8 0)) 8.
  Definition HFRA (j24 : list byte) : list cell := [CB 24 j24; C8 (Z_to_bv 64 F1)].
  Definition HFHD : list cell := [C8 (Z_to_bv 64 1102416563); C8 (Z_to_bv 64 93662); C8 (Z_to_bv 64 575816)].
  Definition HFSH : list cell :=
    [C1 (Z_to_bv 8 18446744073709551601); C1 (Z_to_bv 8 18446744073709551601); C1 (Z_to_bv 8 18446744073709551601); C1 (Z_to_bv 8 18446744073709551601);
     C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 18446744073709551603); C1 (Z_to_bv 8 18446744073709551603); C1 (Z_to_bv 8 18446744073709551603)].
  (* uncompress's frame at SPA - 48 when it calls uncompress2_z: sp+0 not written, sourceLen (n), the copy of
     *destLen (262144), then the saved s1 = SPA and s0 = sp, and ra = the return into the harness *)
  Definition WFR (j8 : list byte) : list cell :=
    [CB 8 j8; C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 262144); C8 (Z_to_bv 64 SPA); C8 sp; C8 (Z_to_bv 64 0x8ca50)].
  Definition h_hdrW : list (Z * Z) := [(SPA - 48, SPA + 32); (F1, F1 + 64); (Z.shiftr F1 3 + 2147450880, Z.shiftr F1 3 + 2147450888)].
  Definition hfr_shape : list cshape := [SHB 8; SH8; SHB 16].

  (* from the return of __asan_stack_malloc_0 through the header of the fake frame, the call of uncompress, its
     prologue and its check of destLen's shadow, to the entry of uncompress2_z (A_UNCOMPRESS2) with ra = the return into
     uncompress, a1 = the address of the copy of *destLen (sp + 16), a3 = the address of sourceLen (sp + 8), s0 = destLen
     (F1 + 32), s1 = the address of its shadow byte *)
  Lemma h_hdr : forall (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) m (j0 j1 j2 : word) (junk jA : list byte),
    stk bsegs m lo SPA -> mem_inv bsegs m ->
    rt_got m -> rt_shbase m ->
    rw_cells bsegs m SPA [CB 32 jA] ->
    rw_cells bsegs m F1 [C8 j0; C8 j1; C8 j2; CB (Z.to_nat (64 - 32)) junk; C8 (Z_to_bv 64 FLG)] ->
    rw_cells bsegs m (shad F1) [C8 (Z_to_bv 64 0)] ->
    0 <= n < 2^32 ->
    evtF bsegs RNG (fun ms' => exists m' (y5 y6 y7 y14 : word) (j24 j8 : list byte),
        ms' = MS (mkR (Z_to_bv 64 0x8d054) (Z_to_bv 64 (SPA + -48)) gp tp y5 y6 y7 (Z_to_bv 64 (F1 + 32)) (Z_to_bv 64 (Z.shiftr F1 3 + 2147450880 + 4))
                     (Z_to_bv 64 6341056) (Z_to_bv 64 (SPA + -32)) (Z_to_bv 64 D) (Z_to_bv 64 (SPA + -40)) y14 x15 x16 x17
                     (Z_to_bv 64 F1) (Z_to_bv 64 n) (Z_to_bv 64 D) (Z_to_bv 64 (Z.shiftr F1 3 + 2147450880)) (Z_to_bv 64 F1) s7
                     s8 s9 s10 s11 x28 x29 x30 x31)
                 FR (Z_to_bv 64 A_UNCOMPRESS2) fc None m' (seg_rom bsegs)
        /\ munch h_hdrW m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (SPA + -48)
        /\ rw_cells bsegs m' (SPA + -48) (WFR j8)
        /\ rw_cells bsegs m' SPA (HFRA j24) /\ rw_cells bsegs m' F1 HFHD /\ rw_cells bsegs m' (F1 + 56) [C8 (Z_to_bv 64 FLG)]
        /\ rw_cells bsegs m' (Z.shiftr F1 3 + 2147450880) HFSH
        /\ rw_cells bsegs m' (F1 + 32) [C8 (Z_to_bv 64 262144)])
      (MS (mkR (Z_to_bv 64 0x8c9a8) (Z_to_bv 64 SPA) gp tp x5 x6 x7 sp (Z_to_bv 64 SPA) (Z_to_bv 64 F1) x11 x12 x13 x14 x15 x16 x17
               s2 (Z_to_bv 64 n) (Z_to_bv 64 D) (Z_to_bv 64 2147450880) s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x8c9a8) fc None m (seg_rom bsegs)).
  Proof using All.
    intros until jA. intros ST MI GOT SHB FRA FFR FSH N0.
    unfold H_STACK, UC_STACK, h_hdrW, HFRA, HFHD, HFSH, WFR, A_UNCOMPRESS2 in *.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP. unfold KEND in SPT.
    atop_facts. pose proof hspa_props as (SPAB & SPA32 & ESPA').
    pose proof (ablk_lin _ _ F1B) as (FB1 & FB2 & FB3 & FB4). unfold AIMG_HI in FB1.
    assert (F8 : F1 mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    rw_split FFR 3%nat FHD FREST. rw_split FREST 1%nat FBLOB FFLG.
    rewrite shadE in FSH.
    eapply (rw_cells_recast bsegs _ _ _ c1z8) in FSH; [| cbn; repeat split; exact I| vm_compute; reflexivity| reflexivity].
    unfold c1z8 in FSH.
    assert (BSF : 2147450880 <= Z.shiftr F1 3 + 2147450880 /\ Z.shiftr F1 3 + 2147450880 + 8 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
    band_ind F1B bU.
    pose (W := [(SPA - 48, SPA + 32); (F1, F1 + 64); (Z.shiftr F1 3 + 2147450880, Z.shiftr F1 3 + 2147450888)]).
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl bsegs m) as WM. subst W.
    apply (rw_cells_chop bsegs _ _ _ junk hfr_shape) in FBLOB; [| vm_compute; reflexivity].
    cbn [chop chop1 shape_size hfr_shape] in FBLOB. chop_names FBLOB.
    rw_split FBLOB 1%nat FPAD FR1'. rw_split FR1' 1%nat FDL FTAIL.
    zrung [0x8ca4c].
    zs. (* jal uncompress *)
    zstep. (* add sp,sp,-48 *)
    carve_frame 48%nat ST.
    zrung [0x8d034].
    (* s1 = the address of the shadow byte of destLen = F1 + 32: the cell of HFSH at SHF + 4 *)
    assert (ESD : Z.shiftr (F1 + 32) 3 + 2147450880 = Z.shiftr F1 3 + 2147450880 + 4)
      by (rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
    try rewrite ESD.
    zrung [0x8d050].
    zs. (* jal uncompress2_z *)
    apply evtF_done. do 7 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|].
    split; [exact FRA|]. split; [exact FHD|]. split; [exact FFLG|]. split; [exact FSH|]. exact FDL.
  Qed.

  Hypothesis RFRM : rng RNG (SPA - 48) 80.
  Hypothesis GB : ablk FLG (FLG + 1).
  Hypothesis GF : FLG + 1 <= F1 \/ F1 + 64 <= FLG.
  Hypothesis RG : rng RNG FLG 1.
  Notation SHF := (Z.shiftr F1 3 + 2147450880).

  (* from the return of uncompress2_z into uncompress: the check of destLen's shadow, *destLen = its copy (a store to
     F1 + 32), the frame's restore and the return into the harness; then the harness's epilogue: the fake frame is marked
     as left (its header and its shadow, and the flag byte FLG = 0), the registers come back and the harness returns 0 *)
  Lemma h_epi : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 v3 v4 x28 x29 x30 x31 slv dlv dv : word) m (j24 j8 : list byte),
    stk bsegs m lo (SPA + -48) -> stk bsegs m (SPA + 32) (SP + -64) -> mem_inv bsegs m ->
    rw_cells bsegs m (SPA + -48) [CB 8 j8; C8 slv; C8 dlv; C8 (Z_to_bv 64 SPA); C8 sp; C8 (Z_to_bv 64 0x8ca50)] ->
    rw_cells bsegs m SPA (HFRA j24) ->
    rw_cells bsegs m (SP + -64) HFRB ->
    rw_cells bsegs m F1 HFHD ->
    rw_cells bsegs m (F1 + 32) [C8 dv] ->
    rw_cells bsegs m (F1 + 56) [C8 (Z_to_bv 64 FLG)] ->
    rw_cells bsegs m FLG [C1 (Z_to_bv 8 1)] ->
    rw_cells bsegs m SHF HFSH ->
    evtF bsegs RNG (fun ms' => exists (mp m' : amem) (q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 : word),
        ms' = MS (mkR ra sp gp tp q5 q6 q7 s0 s1 (Z_to_bv 64 0) q11 q12 q13 q14 q15 q16 q17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 q28 q29 q30 q31)
                 FR (ret_pc ra) fc None m' (seg_rom bsegs)
        /\ munch [(SHF, SHF + 8); (F1, F1 + 40)] m mp /\ wmono bsegs m mp /\ mem_inv bsegs mp
        /\ munch [(FLG, FLG + 1)] mp m' /\ wmono bsegs mp m' /\ mem_inv bsegs m'
        /\ stk bsegs m' lo SP /\ rw_cells bsegs m' FLG [C1 (Z_to_bv 8 0)])
      (MS (mkR x1 (Z_to_bv 64 (SPA + -48)) gp tp x5 x6 x7 (Z_to_bv 64 (F1 + 32)) (Z_to_bv 64 (SHF + 4)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 F1) v3 v4 (Z_to_bv 64 SHF) (Z_to_bv 64 F1) s7 s8 s9 s10 s11 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x8d054) fc None m (seg_rom bsegs)).
  Proof using All.
    intros until j8. intros STL STG MI WF FRA FRB FH FDL FFL FLC FSH.
    unfold HFRA, HFRB, HFHD, HFSH, H_STACK, UC_STACK in *.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP. unfold KEND in SPT.
    atop_facts. pose proof (ablk_lin _ _ F1B) as (FB1 & FB2 & FB3 & FB4). unfold AIMG_HI in FB1.
    pose proof (ablk_lin _ _ GB) as (GB1 & GB2 & GB3 & GB4). unfold AIMG_HI in GB1.
    pose proof hspa_props as (SPAB & SPA32 & _).
    assert (LO0 : 0 <= lo) by (destruct STL as [? _]; assumption).
    assert (F8 : F1 mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (BSF : 2147450880 <= SHF /\ SHF + 8 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
    band_ind F1B bU. band_ind GB bG.
    destruct (sepI FLG 1 F1 64 GF ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (cG & CG0 & CG1 & CG2). clear GF.
    pose proof (munch_refl [(SHF, SHF + 8); (F1, F1 + 40)] m) as MU1. pose proof (wmono_refl bsegs m) as WM1.
    zrung [0x8ca8c].
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      lazymatch goal with MIx : mem_inv bsegs mx |- _ => pose proof MIx as MIp; change (mem_inv bsegs mx) with (bxu (mem_inv bsegs mx)) in MIp end end.
    lazymatch type of MU1 with ?T => change T with (bxu T) in MU1 end.
    lazymatch type of WM1 with ?T => change T with (bxu T) in WM1 end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => pose proof (munch_refl [(FLG, FLG + 1)] mx) as MU2; pose proof (wmono_refl bsegs mx) as WM2 end.
    zs.
    zs.
    zs. zs. zs.
    do 8 zs. zs. zs.
    lazymatch goal with H : rw_cells bsegs _ (SPA + -48) _ |- _ => rename H into WF2 end.
    lazymatch goal with H : rw_cells bsegs _ SPA _ |- _ => rename H into FRA2 end.
    lazymatch goal with H : rw_cells bsegs _ (SP + -64) _ |- _ => rename H into FRB2 end.
    lazymatch goal with H : stk bsegs _ lo (SPA + -48) |- _ => rename H into STL2 end.
    lazymatch goal with H : stk bsegs _ (SPA + 32) (SP + -64) |- _ => rename H into STG2 end.
    eapply stk_release in WF2; [| exact STL2| lia]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in WF2.
    replace (SPA + -48 + Z.of_nat 48) with SPA in WF2 by (change (Z.of_nat 48) with 48; lia).
    eapply stk_release in FRA2; [| exact WF2| lia]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FRA2.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      pose proof (stk_merge bsegs mx lo (SPA + 32) (SP + -64) FRA2 STG2 ltac:(lia)) as ST2 end.
    release_frame FRB2 ST2 (bv_unsigned sp).
    apply evtF_done. unfold bxu in MU1, WM1, MIp.
    replace (Z.shiftr F1 3 + 2147450888) with (SHF + 8) by lia.
    eexists _, _. do 14 eexists. split; [reflexivity|]. split; [exact MU1|]. split; [exact WM1|]. split; [exact MIp|].
    split; [exact MU2|]. split; [exact WM2|]. split; [eassumption|]. split; [exact ST2| eassumption].
  Qed.
End S.
End CANSEC1.
