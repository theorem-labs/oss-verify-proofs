(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/HarnA_walk.v, SHA-256
   da8f180fab47a3d5b0b7c15de1650de71e21312ecfe4f13bb4f74eb835e428b5; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* h_pre and the fake-frame header part of h_hdr are this harness's own: frame 96 with ra, s0 .. s7; ASan class-1 fake
   frame of 128 bytes with destLen at F1 + 32 and sourceLen at F1 + 64. At 1.4 the call enters the uncompress2 wrapper,
   which calls uncompress2_z (A_UNCOMPRESS2). The wrapper: frame 64 (ra, s0 .. s3 at sp+56 .. sp+24), s0 = destLen, s1 =
   sourceLen, s2 / s3 = their shadow bytes (both checked), the copies at sp+16 (destLen) and sp+8 (sourceLen); after the
   call it stores both copies back. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More.
Import Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac InitMem
  SysStepAndMonadX.
Import OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac InitMem
  SysStepAndMonadX.SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AImg
  Stdio_kitAndRtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck Require C7_Iface.
Import C7_Iface.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ABase.

Import C7_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ABytes.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require
  AsanStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.zshared Require KitCore_general.
Import KitCore_general.ABase AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit.AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2AObj U2ABlobAndU2AStore U2GlueAndU2Client U2ACall U2IfaceAnd2More U2AArrAnd3More U2cA_pre U2cA_epi.
Import U2AShadow U2AKit OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2ABlobAndU2AStore.U2ABlob U2GlueAndU2Client.U2AClient U2ACall U2GlueAndU2Client.U2AGlue U2IfaceAnd2More.U2AIface
  U2IfaceAnd2More.U2AIfaceS U2AArrAnd3More.UwAKit U2cA_pre U2cA_epi.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw StrFun.
Import STRW_memsetAndRunDraw.RunDraw StrFun.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require LiaTuning ZifyLit.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib Require ZArithSel.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_FastStepsAndStepDiet MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.

Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.

From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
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
  (* 1.4: the uncompress2 wrapper's 64-byte frame lies below the harness's *)
  Definition H_STACK : Z := 128 + 64 + UC_STACK.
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

  Definition HFRB : list cell := [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

  Lemma hspa_props : SP - 112 <= SPA <= SP - 96 /\ SPA mod 32 = 0 /\ (SP + -96) - (SP + -96) mod 2^5 = SPA.
  Proof. rewrite ESPA. change (2^5) with 32. Z.div_mod_to_equations. lia. Qed.
  Lemma h_pre : forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m,
    stk asegs m lo SP -> mem_inv asegs m ->
    rt_got m -> rt_shbase m -> u2_img m -> rt_suar m ->
    evtF asegs RNG (fun ms' => exists m' (jA : list byte),
        ms' = MS (mkR (Z_to_bv 64 0x8cb78) (Z_to_bv 64 SPA) gp tp t0 t1 t2 sp (Z_to_bv 64 SPA) (Z_to_bv 64 96) (Z_to_bv 64 886968)
                     (Z_to_bv 64 1) a3 a4 a5 a6 a7
                     s2 (Z_to_bv 64 n) (Z_to_bv 64 D) (Z_to_bv 64 2147450880) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 FR (Z_to_bv 64 ASM1) fc None m' (seg_rom asegs)
        /\ munch [(SP - 112, SP)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
        /\ rw_cells asegs m' (SP + -72) HFRB /\ rw_cells asegs m' SPA [CB 24 jA]
        /\ stk asegs m' lo SPA /\ stk asegs m' (SPA + 24) (SP + -72))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 A_HARNESS) fc None m (seg_rom asegs)).
  Proof using All.
    intros until m. intros ST MI GOT SHB (GSU & GZC) SUA. unfold rt_suar in SUA.
    unfold A_HARNESS, H_STACK, UC_STACK, AGOT_SUAR, ASUAR, ASM1, HFRB in *.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP. unfold KEND in SPT.
    atop_facts.
    pose proof hspa_props as (SPAB & SPA32 & ESPA').
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(SP - 112, SP)] m) as MU. pose proof (wmono_refl asegs m) as WM.
    zstep. (* add sp,sp,-96 *)
    carve_frame 72%nat ST. carve_frame 24%nat ST.
    zstep. (* sd zero,0(sp) *)
    do 9 zstep. (* sd ra, s0 .. s7 *)
    zstep. (* add s0,sp,96 *)
    zstep. (* and sp,sp,-32 *)
    change 18446744073709551584 with (2^64 - 2^5). rewrite land_align_down by lia. rewrite ESPA'.
    release_frame FR1 ST (SP + -72).
    destruct (stk_split asegs _ lo (SPA + 24) (SP + -72) ST ltac:(lia)) as [ST1 STG]. clear ST.
    destruct (stk_carve asegs _ lo (SPA + 24) 24 ST1 ltac:(cbn; lia)) as [STL [jA FRA]]. clear ST1.
    change (Z.of_nat 24) with 24 in STL, FRA. replace (SPA + 24 - 24) with SPA in STL, FRA by lia.
    zrunb [0x8cb74].
    zs. (* jal __asan_stack_malloc_1 *)
    apply evtF_done. eexists _, _. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [exact FR0|]. split; [exact FRA|]. split; [exact STL| exact STG].
  Qed.

  Variables (F1 FLG : Z).
  Hypothesis F1128 : F1 mod 128 = 0.
  Hypothesis F1B : ablk F1 (F1 + 128).
  Hypothesis RF1 : rng RNG F1 128.
  Hypothesis RSF1 : rng RNG (Z.shiftr F1 3 + 2147450880) 16.

  Definition c1z16 : list cell := Eval cbv in repeat (C1 (Z_to_bv 8 0)) 16.
  Definition HFRA (j16 : list byte) : list cell := [CB 16 j16; C8 (Z_to_bv 64 F1)].
  Definition HFHD : list cell := [C8 (Z_to_bv 64 1102416563); C8 (Z_to_bv 64 77974); C8 (Z_to_bv 64 576276)].
  Definition HFSH : list cell :=
    [C1 (Z_to_bv 8 18446744073709551601); C1 (Z_to_bv 8 18446744073709551601); C1 (Z_to_bv 8 18446744073709551601); C1 (Z_to_bv 8 18446744073709551601);
     C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 18446744073709551602); C1 (Z_to_bv 8 18446744073709551602); C1 (Z_to_bv 8 18446744073709551602);
     C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 18446744073709551603); C1 (Z_to_bv 8 18446744073709551603); C1 (Z_to_bv 8 18446744073709551603);
     C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)].
  (* 1.4: the wrapper's frame at SPA - 64 when it calls uncompress2_z: sp+0 not written, the sourceLen copy (n), the
     destLen copy (262144), then the saved s3 = n, s2 = F1, s1 = SPA, s0 = sp and ra = the return into the harness *)
  Definition WFR (j8 : list byte) : list cell :=
    [CB 8 j8; C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 262144); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 F1); C8 (Z_to_bv 64 SPA); C8 sp;
     C8 (Z_to_bv 64 0x8cc40)].
  Definition h_hdrW : list (Z * Z) := [(SPA - 64, SPA + 24); (F1, F1 + 128); (Z.shiftr F1 3 + 2147450880, Z.shiftr F1 3 + 2147450896)].
  Definition hfr_shape : list cshape := [SHB 8; SH8; SHB 24; SH8; SHB 48].

  (* 1.4: from the stack_malloc_1 return through the fake-frame header, the call of the uncompress2 wrapper, its
     prologue and both shadow checks, to uncompress2_z's entry (A_UNCOMPRESS2) with ra = the return into the wrapper, a1
     = &(destLen copy) (sp + 16), a3 = &(sourceLen copy) (sp + 8), s0 / s1 = destLen / sourceLen (F1 + 32 / F1 + 64), s2
     / s3 = their shadow bytes *)
  Lemma h_hdr : forall (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) m (j0 j1 j2 : word) (junk jA : list byte),
    stk asegs m lo SPA -> mem_inv asegs m ->
    rt_got m -> rt_shbase m ->
    rw_cells asegs m SPA [CB 24 jA] ->
    rw_cells asegs m F1 [C8 j0; C8 j1; C8 j2; CB (Z.to_nat (128 - 32)) junk; C8 (Z_to_bv 64 FLG)] ->
    rw_cells asegs m (shad F1) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ->
    0 <= n < 2^32 ->
    evtF asegs RNG (fun ms' => exists m' (y5 y6 y7 y14 y15 : word) (j16 j8 : list byte),
        ms' = MS (mkR (Z_to_bv 64 0x8d278) (Z_to_bv 64 (SPA + -64)) gp tp y5 y6 y7 (Z_to_bv 64 (F1 + 32)) (Z_to_bv 64 (F1 + 64))
                     (Z_to_bv 64 6336320) (Z_to_bv 64 (SPA + -48)) (Z_to_bv 64 D) (Z_to_bv 64 (SPA + -56)) y14 y15 x16 x17
                     (Z_to_bv 64 (Z.shiftr F1 3 + 2147450880 + 4)) (Z_to_bv 64 (Z.shiftr F1 3 + 2147450880 + 8)) (Z_to_bv 64 D)
                     (Z_to_bv 64 (Z.shiftr F1 3 + 2147450880)) (Z_to_bv 64 F1) (Z_to_bv 64 (-8))
                     s8 s9 s10 s11 x28 x29 x30 x31)
                 FR (Z_to_bv 64 A_UNCOMPRESS2) fc None m' (seg_rom asegs)
        /\ munch h_hdrW m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (SPA + -64)
        /\ rw_cells asegs m' (SPA + -64) (WFR j8)
        /\ rw_cells asegs m' SPA (HFRA j16) /\ rw_cells asegs m' F1 HFHD /\ rw_cells asegs m' (F1 + 120) [C8 (Z_to_bv 64 FLG)]
        /\ rw_cells asegs m' (Z.shiftr F1 3 + 2147450880) HFSH
        /\ rw_cells asegs m' (F1 + 32) [C8 (Z_to_bv 64 262144)] /\ rw_cells asegs m' (F1 + 64) [C8 (Z_to_bv 64 n)])
      (MS (mkR (Z_to_bv 64 0x8cb78) (Z_to_bv 64 SPA) gp tp x5 x6 x7 sp (Z_to_bv 64 SPA) (Z_to_bv 64 F1) x11 x12 x13 x14 x15 x16 x17
               s2 (Z_to_bv 64 n) (Z_to_bv 64 D) (Z_to_bv 64 2147450880) s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x8cb78) fc None m (seg_rom asegs)).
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
    eapply (rw_cells_recast asegs _ _ _ c1z16) in FSH; [| cbn; repeat split; exact I| vm_compute; reflexivity| reflexivity].
    unfold c1z16 in FSH.
    assert (BSF : 2147450880 <= Z.shiftr F1 3 + 2147450880 /\ Z.shiftr F1 3 + 2147450880 + 16 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
    band_ind F1B bU.
    pose (W := [(SPA - 64, SPA + 24); (F1, F1 + 128); (Z.shiftr F1 3 + 2147450880, Z.shiftr F1 3 + 2147450896)]).
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl asegs m) as WM. subst W.
    apply (rw_cells_chop asegs _ _ _ junk hfr_shape) in FBLOB; [| vm_compute; reflexivity].
    cbn [chop chop1 shape_size hfr_shape] in FBLOB. chop_names FBLOB.
    rw_split FBLOB 1%nat FPAD FR1'. rw_split FR1' 1%nat FDL FR2'. rw_split FR2' 1%nat FMID FR3'. rw_split FR3' 1%nat FSL FTAIL.
    zrunb [0x8cc3c].
    zs. (* jal uncompress2 *)
    zstep. (* 1.4: add sp,sp,-64 *)
    carve_frame 64%nat ST.
    (* the destLen shadow byte: s2 = (F1 + 32) >> 3 + shadow base = SHF + 4 *)
    assert (ESD : Z.shiftr (F1 + 32) 3 + 2147450880 = Z.shiftr F1 3 + 2147450880 + 4)
      by (rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
    assert (ESS : Z.shiftr (F1 + 64) 3 + 2147450880 = Z.shiftr F1 3 + 2147450880 + 8)
      by (rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
    zrunb [0x8d244].
    try rewrite ESD.
    zrunb [0x8d25c].
    try rewrite ESS.
    zrunb [0x8d274].
    zs. (* jal uncompress2_z *)
    apply evtF_done. do 8 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|].
    split; [exact FRA|]. split; [exact FHD|]. split; [exact FFLG|]. split; [exact FSH|]. split; [exact FDL| exact FSL].
  Qed.

  Hypothesis RFRM : rng RNG (SPA - 64) 88.
  Hypothesis GB : ablk FLG (FLG + 1).
  Hypothesis GF : FLG + 1 <= F1 \/ F1 + 128 <= FLG.
  Hypothesis RG : rng RNG FLG 1.
  Notation SHF := (Z.shiftr F1 3 + 2147450880).

  (* 1.4: from uncompress2_z's return into the wrapper: the sourceLen shadow check, *sourceLen = its copy, the destLen
     shadow check, *destLen = its copy, the 64-byte frame's restore and ret into the harness, then the harness epilogue
     as before *)
  Lemma h_epi : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 v4 x28 x29 x30 x31 slv dlv dv sv : word) m (j16 j8 : list byte),
    stk asegs m lo (SPA + -64) -> stk asegs m (SPA + 24) (SP + -72) -> mem_inv asegs m ->
    rw_cells asegs m (SPA + -64) [CB 8 j8; C8 slv; C8 dlv; C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 F1); C8 (Z_to_bv 64 SPA); C8 sp;
                                  C8 (Z_to_bv 64 0x8cc40)] ->
    rw_cells asegs m SPA (HFRA j16) ->
    rw_cells asegs m (SP + -72) HFRB ->
    rw_cells asegs m F1 HFHD ->
    rw_cells asegs m (F1 + 32) [C8 dv] ->
    rw_cells asegs m (F1 + 64) [C8 sv] ->
    rw_cells asegs m (F1 + 120) [C8 (Z_to_bv 64 FLG)] ->
    rw_cells asegs m FLG [C1 (Z_to_bv 8 1)] ->
    rw_cells asegs m SHF HFSH ->
    evtF asegs RNG (fun ms' => exists (mp m' : amem) (q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 : word),
        ms' = MS (mkR ra sp gp tp q5 q6 q7 s0 s1 (Z_to_bv 64 0) q11 q12 q13 q14 q15 q16 q17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 q28 q29 q30 q31)
                 FR (ret_pc ra) fc None m' (seg_rom asegs)
        /\ munch [(SHF, SHF + 16); (F1, F1 + 72)] m mp /\ wmono asegs m mp /\ mem_inv asegs mp
        /\ munch [(FLG, FLG + 1)] mp m' /\ wmono asegs mp m' /\ mem_inv asegs m'
        /\ stk asegs m' lo SP /\ rw_cells asegs m' FLG [C1 (Z_to_bv 8 0)])
      (MS (mkR x1 (Z_to_bv 64 (SPA + -64)) gp tp x5 x6 x7 (Z_to_bv 64 (F1 + 32)) (Z_to_bv 64 (F1 + 64)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 (SHF + 4)) (Z_to_bv 64 (SHF + 8)) v4 (Z_to_bv 64 SHF) (Z_to_bv 64 F1) (Z_to_bv 64 (-8))
               s8 s9 s10 s11 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x8d278) fc None m (seg_rom asegs)).
  Proof using All.
    intros until j8. intros STL STG MI WF FRA FRB FH FDL FSL FFL FLC FSH.
    unfold HFRA, HFRB, HFHD, HFSH, H_STACK, UC_STACK in *.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP. unfold KEND in SPT.
    atop_facts. pose proof (ablk_lin _ _ F1B) as (FB1 & FB2 & FB3 & FB4). unfold AIMG_HI in FB1.
    pose proof (ablk_lin _ _ GB) as (GB1 & GB2 & GB3 & GB4). unfold AIMG_HI in GB1.
    pose proof hspa_props as (SPAB & SPA32 & _).
    assert (LO0 : 0 <= lo) by (destruct STL as [? _]; assumption).
    assert (F8 : F1 mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (BSF : 2147450880 <= SHF /\ SHF + 16 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
    band_ind F1B bU. band_ind GB bG.
    destruct (sepI FLG 1 F1 128 GF ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (cG & CG0 & CG1 & CG2). clear GF.
    pose proof (munch_refl [(SHF, SHF + 16); (F1, F1 + 72)] m) as MU1. pose proof (wmono_refl asegs m) as WM1.
    zrunb [0x8cc9c].
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      lazymatch goal with MIx : mem_inv asegs mx |- _ => pose proof MIx as MIp; change (mem_inv asegs mx) with (bxu (mem_inv asegs mx)) in MIp end end.
    lazymatch type of MU1 with ?T => change T with (bxu T) in MU1 end.
    lazymatch type of WM1 with ?T => change T with (bxu T) in WM1 end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => pose proof (munch_refl [(FLG, FLG + 1)] mx) as MU2; pose proof (wmono_refl asegs mx) as WM2 end.
    zs. (* ld a0,120(s2) *)
    zs. (* sb zero,0(a0) *)
    zs. zs. zs. (* j; li a0,0; add sp,s0,-96 *)
    do 9 zs. zs. zs.
    (* the frames: the wrapper's (SPA - 64), the harness's aligned area (SPA), its register save (SP - 72) *)
    lazymatch goal with H : rw_cells asegs _ (SPA + -64) _ |- _ => rename H into WF2 end.
    lazymatch goal with H : rw_cells asegs _ SPA _ |- _ => rename H into FRA2 end.
    lazymatch goal with H : rw_cells asegs _ (SP + -72) _ |- _ => rename H into FRB2 end.
    lazymatch goal with H : stk asegs _ lo (SPA + -64) |- _ => rename H into STL2 end.
    lazymatch goal with H : stk asegs _ (SPA + 24) (SP + -72) |- _ => rename H into STG2 end.
    eapply stk_release in WF2; [| exact STL2| lia]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in WF2.
    replace (SPA + -64 + Z.of_nat 64) with SPA in WF2 by (change (Z.of_nat 64) with 64; lia).
    eapply stk_release in FRA2; [| exact WF2| lia]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FRA2.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      pose proof (stk_merge asegs mx lo (SPA + 24) (SP + -72) FRA2 STG2 ltac:(lia)) as ST2 end.
    release_frame FRB2 ST2 (bv_unsigned sp).
    apply evtF_done. unfold bxu in MU1, WM1, MIp.
    replace (Z.shiftr F1 3 + 2147450896) with (SHF + 16) by lia.
    eexists _, _. do 14 eexists. split; [reflexivity|]. split; [exact MU1|]. split; [exact WM1|]. split; [exact MIp|].
    split; [exact MU2|]. split; [exact WM2|]. split; [eassumption|]. split; [exact ST2| eassumption].
  Qed.
End S.
End CANSEC1.
