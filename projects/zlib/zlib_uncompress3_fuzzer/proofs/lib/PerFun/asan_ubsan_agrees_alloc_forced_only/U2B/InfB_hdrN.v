(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_hdrN.v, SHA-256
   dbaf0a798d935c163cb90b00888b6537a802a27c7e4eeb4189455dc4013816d8; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_hdrN.v, SHA-256
   6c74bd83a4a8320e4fd95475829dd0f958f6fefde073ceb56a6f3fb45cc3754e; with the module paths and addresses of this target.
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
  InitMem
  StoreFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanCtrl.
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
Import BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require Import IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2AArrAnd3More.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require Import
  U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require
  U2ABlobAndU2AStore
  InfAGlue InfPure_entryAnd3More.
Import U2ABlobAndU2AStore.U2ABlob U2ABlobAndU2AStore.U2AStore
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  InfPure_entryAnd3More.InfPure InfPure_entryAnd3More.InfPure_entry.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  U2GlueAndU2Client U2IfaceAnd2More InfBBase InfBKit InfGlueEAnd3More InfB_hdr0.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit InfGlueEAnd3More.InfBIface
  InfB_hdr0.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require Import
  U2BKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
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
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= farr_store_extra m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= farr_call_extra segs W m m' MU WM.

Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variable AI : AMallocIface.
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).

  Lemma inf_hdr1_N : inf_hdr1_stmt AI L RNG stA LB gp tp FR fc POST (fun mo => mo <> TYPE).
  Proof.
    unfold inf_hdr1_stmt. intros until m. intros K PMODE CTX AH AINV EM FRA FK FKSH RF RFS SHZ SHS STK MI.
    pose proof (inf_facts AI L RNG stA LB cx ly m AH CTX) as LIN0.
    destruct LIN0 as (Fu & ZSE & FU256 & HFU & (S1 & S2 & bS & BS0 & BS1 & BS2) & (U1 & U2 & bU & BU0 & BU1 & BU2) & (F1 & F2 & bF & BF0 & BF1 & BF2)
                     & DL1 & DL2 & (bD & BD0 & BD1 & BD2) & (cSU & CSU0 & CSU1 & CSU2) & (cSF & CSF0 & CSF1 & CSF2) & (cUF & CUF0 & CUF1 & CUF2)
                     & (cSD & CSD0 & CSD1 & CSD2) & (cUD & CUD0 & CUD1 & CUD2) & (cFD & CFD0 & CFD1 & CFD2)).
    destruct CTX as (S16 & SB & _ & _ & RZ & RSZ & HF0 & F064 & F0B & RS & RSS & OBE & OSZ & OCI & ROB & ROBS & WDC
                     & D1 & NR & D16 & RD & RSD & LOC & LOS & SPAR & SPA32 & SP16 & SPT & RSTK & RI & RISH & RSFU & TABC1 & TABC2 & LBABLK).
    hide_or WDC.
    pose proof EM as (STRM & SSC & _).
    pose proof AINV as (RN & _ & MO). pose proof (proj1 MO) as REACH.
    destruct cx as [u S D n OB osz Wd cin0 cout0 W0 K0 zc]. destruct ly as [SP SPA Zs F0 lo].
    destruct st as [mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
    icx_cbn. cbn [l_SP l_SPA l_Zs l_F0 l_lo] in *.
    unfold IDefs.RNG in RN. icx_cbn. destruct RN as (RN1 & RN2 & RN3 & RN4 & RN5 & RN6 & RN7 & RN8 & RN9 & _).
    unfold strm_cells, istate_cells, itail_cells, A_ZCALLOC, A_ZCFREE in STRM, SSC. icx_cbn. cbn [l_SP l_SPA l_Zs l_F0 l_lo] in *.
    unfold hdr_W, F0_cells, F0_shadow in K.
    atop_facts. unfold KEND in SPT. subst OB. unfold A_OUTBUF in *.
    assert (Z8 : Zs mod 8 = 0) by (subst Zs; Z.div_mod_to_equations; lia).
    assert (S8 : S mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (RFRM : rng RNG SPA 568) by (eapply rng_sub'; [exact RSTK| lia]).
    assert (MODER : 16180 <= mode <= 16211) by (unfold reach in REACH; cbv [HEAD DICTID MEM] in REACH; lia).
    pose proof (pow2_le_40 bits ltac:(lia)) as P40.
    cbn [chop chop1 shape_size repeat] in FRA. chop_names FRA.
    pose (W := [(F0, F0 + 64); (Z.shiftr F0 3 + 2147450880, Z.shiftr F0 3 + 2147450880 + 8); (lo, SPA + 568); (S + 8, S + 12)]).
    assert (BSF : 2147450880 <= Z.shiftr F0 3 + 2147450880 /\ Z.shiftr F0 3 + 2147450880 + 8 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
    assert (DJZ6 : disjoint_from W (Z.shiftr Zs 3 + 2147450880) (Z.shiftr Zs 3 + 2147450880 + 14 - (Z.shiftr Zs 3 + 2147450880))).
    { subst W. cbn [disjoint_from]. rewrite ?Z.shiftr_div_pow2 by lia. change (2^3) with 8. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (DJS6 : disjoint_from W (Z.shiftr S 3 + 2147450880) (Z.shiftr S 3 + 2147450880 + 897 - (Z.shiftr S 3 + 2147450880))).
    { subst W. cbn [disjoint_from]. rewrite ?Z.shiftr_div_pow2 by lia. change (2^3) with 8. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl bsegs m) as WM. subst W.
    apply shadow8_c1s in FKSH. unfold c1z in FKSH.
    unfold istate_cells in K. icx_cbn. cbn [l_SP l_SPA l_Zs l_F0 l_lo] in K.
    cbv [TYPE] in PMODE. cbn [t_mode] in PMODE.
    zrunb [0x8e5ec].
    eapply K; [| | eassumption| eassumption| exact MU| exact WM| eassumption| eassumption].
    + unfold inf_locals. eassumption.
    + replace (mode_load mode) with mode by (unfold mode_load; destruct (Z.eqb_spec mode TYPE) as [E|E]; [exfalso; cbv [TYPE] in E; lia| reflexivity]).
      eassumption.
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.
End S.
End CANSEC1.
