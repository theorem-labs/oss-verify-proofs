(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2cA_loop.v, SHA-256
   a15f8db3426096b43b2b6d92f1784418eb7185fafa25732ddf77b13dfbffe2e8 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_epi.v, SHA-256
   5bd48e87390f29cbf95620cfbfc76d2f89d246faadcbe8f2070d3bc293f490e7 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_fin.v, SHA-256
   3dc408fa7ddfee618b9675ce58a56c8fa50df3f8e15f35829192aed748813672; 3 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_finAnd2More.v, SHA-256
   852e8c84ebbe4c9f6c67c30de899dacfb5f7525b7529114a308a93fd28c49677; 2 modules of that file joined in this one; loads
   and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/Inf_finAndInf_epi.v, SHA-256
   0b08f4c94ce8bfacf33adb62c422276a7f8546b76feb4789d7c82a0ca6fed952 and
   projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U1A/InfA_fin.v, SHA-256
   ec7e23846a405a9e4b5304c79c19021133c1c0b0b7cafe180290ca692d9005f6; with the module paths and addresses of this target;
   the harness may hold a fake stack frame of class 0 when inflate asks for one, as in the second file. *)
(* 2 modules, each named after the file that it was; other files name them Inf_finAndInf_epi.<module>: InfA_epi,
   InfA_fin. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Logic.FunctionalExtensionality.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More
  MachineStepsAndNumberGoals Tac InitMem StoreFast LiaTuning ZifyLit MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF
  NodesAAndSysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg
  Stdio_kitAndRtCells ABase ABytes AsanStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.ck Require C7_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.zshared Require KitCore_general
  AsanStatementsAndWalkKit_general.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More U2AKit U2AObj U2ABlobAndU2AStore U2GlueAndU2Client U2ACall U2IfaceAnd2More Init_preAndInf_pro
  InfABase InfGlueEAnd3More InfAKit InfAGlue InfPure_entryAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IDefs.

Module InfA_epi.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.

Import C7_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABytes.
Import KitCore_general.ABase AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit.AUri_kit.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2ABlobAndU2AStore.U2ABlob U2GlueAndU2Client.U2AClient U2ACall U2GlueAndU2Client.U2AGlue U2IfaceAnd2More.U2AIface
  Init_preAndInf_pro.InfA_pro.
Import StepFAndExecF.StepF.
Import StrFun STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.

Import Stdlib.Logic.FunctionalExtensionality.

Section CANSEC1. Context {rc : runConstT}.
Lemma inf_byte_of_c1 : forall m s b, rw_cells asegs m s [C1 b] -> 0x67e000 <= s -> m (wa s) = Some b.
Proof.
  intros m s b [[_ (A & B & H)] _] Hs. cbn [cells_bytes cbytes app length] in B, H.
  specialize (H 0%nat ltac:(lia)). cbn in H. rewrite Z.add_0_r in H.
  rewrite <- (mrd_no_image asegs m s (s + 1) s (no_image_asan s (s + 1) Hs)) by lia.
  rewrite H. cbn. reflexivity.
Qed.
Lemma inf_mem_eq_single : forall (mp m' : amem) A b, 0 <= A -> A + 1 <= 2^64 ->
  munch [(A, A + 1)] mp m' -> m' (wa A) = Some b -> m' = write_to_mem mp (wa A) [b].
Proof.
  intros mp m' A b HA HB MU Hb. apply functional_extensionality. intros x.
  rewrite write_to_mem_spec by (cbn; lia). cbn [length]. change (Z.of_nat 1) with 1.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R.
  destruct (Z.eq_dec (bv_unsigned x) A) as [E|NE].
  - replace x with (wa A) by (rewrite <- E; unfold wa; apply Z_to_bv_bv_unsigned). rewrite Hb, wa_unsigned by lia.
    replace (A <=? A) with true by (symmetry; apply Z.leb_le; lia). replace (A <? A + 1) with true by (symmetry; apply Z.ltb_lt; lia).
    cbn. rewrite Z.sub_diag. reflexivity.
  - rewrite MU by (cbn; lia).
    destruct (Z.leb_spec0 A (bv_unsigned x)); destruct (Z.ltb_spec0 (bv_unsigned x) (A + 1)); cbn [andb]; try reflexivity. exfalso; lia.
Qed.

Definition ibx (P : Prop) : Prop := P.

Section S.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32).
  Variables (lo SPA : Z) (RNG : footprint).
  Notation SP := (bv_unsigned sp).
  Hypothesis LOS : lo <= SP - 672.
  Hypothesis LOC : ATOP + 4096 <= lo.
  Hypothesis SP16 : SP mod 16 = 0.
  Hypothesis SPT : SP + 16 < KEND.
  Hypothesis ESPA : SPA = (SP - 640) - (SP - 640) mod 32.
  Hypothesis RSTK : rng RNG lo (SP - lo).
  Hypothesis RI : rng_aimg RNG.
  Variables (F FLG : Z).
  Hypothesis F64 : F mod 64 = 0.
  Hypothesis FB : ablk F (F + 64).
  Hypothesis FTOP : F + 64 <= ATOP.
  Hypothesis GB : ablk FLG (FLG + 1).
  Hypothesis GTOP : FLG + 1 <= ATOP.
  Hypothesis GF : FLG + 1 <= F \/ F + 64 <= FLG.
  Hypothesis RF : rng RNG F 64.
  Hypothesis RSF : rng RNG (Z.shiftr F 3 + 2147450880) 8.
  Hypothesis RG : rng RNG FLG 1.

  Notation SHF := (Z.shiftr F 3 + 2147450880).

  (* the 1.4 epilogue keeps the fake frame's shadow in s8, the fake frame in s9 and the return value in s7 (1.3.1: s4,
     s7, s11); the code is otherwise the same *)
  Lemma inf_epi : forall (r : Z) (x1 x2 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x26 x27 x28 x29 x30 x31 : word) m
      (jB : list byte) (h0 h1 h2 : word) (jk : list byte) (c0 c1 c2 c3 c4 c5 c6 c7 : bv 8),
    stk asegs m lo SPA -> stk asegs m (SPA + 536) (SP + -104) -> mem_inv asegs m ->
    rw_cells asegs m SPA [CB 536 jB] ->
    rw_cells asegs m (SP + -104) (inf_SAVED ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    rw_cells asegs m F [C8 h0; C8 h1; C8 h2; CB 32 jk; C8 (Z_to_bv 64 FLG)] ->
    rw_cells asegs m FLG [C1 (Z_to_bv 8 1)] ->
    rw_cells asegs m SHF [C1 c0; C1 c1; C1 c2; C1 c3; C1 c4; C1 c5; C1 c6; C1 c7] ->
    evtF asegs RNG (fun ms' => exists (mp m' : amem) (q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 : word),
        ms' = MS (mkR ra sp gp tp q5 q6 q7 s0 s1 (Z_to_bv 64 r) q11 q12 q13 q14 q15 q16 q17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 q28 q29 q30 q31)
                 FR (ret_pc ra) fc None m' (seg_rom asegs)
        /\ munch [(SHF, SHF + 8); (F, F + 8)] m mp /\ wmono asegs m mp /\ mem_inv asegs mp
        /\ munch [(FLG, FLG + 1)] mp m' /\ wmono asegs mp m' /\ mem_inv asegs m'
        /\ stk asegs m' lo SP /\ rw_cells asegs m' FLG [C1 (Z_to_bv 8 0)])
      (MS (mkR x1 x2 gp tp x5 x6 x7 sp x9 (Z_to_bv 64 F) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 (Z_to_bv 64 r) (Z_to_bv 64 SHF) (Z_to_bv 64 F) x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x92998) fc None m (seg_rom asegs)).
  Proof using All.
    intros until c7. intros STL STG MI FRA FRB FH FLC FSH.
    unfold inf_SAVED in *.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP. unfold KEND in SPT.
    atop_facts. pose proof (ablk_lin _ _ FB) as (FB1 & FB2 & FB3 & FB4). unfold AIMG_HI in FB1.
    pose proof (ablk_lin _ _ GB) as (GB1 & GB2 & GB3 & GB4). unfold AIMG_HI in GB1.
    assert (SPAB : SP - 656 <= SPA <= SP - 640 /\ SPA mod 32 = 0) by (rewrite ESPA; Z.div_mod_to_equations; lia).
    assert (LO0 : 0 <= lo) by (destruct STL as [? _]; assumption).
    assert (F8 : F mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (BSF : 2147450880 <= SHF /\ SHF + 8 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
    assert (DSF : SHF + 8 <= F \/ F + 64 <= SHF)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; unfold ablk, AIMG_HI, KLS in FB; Z.div_mod_to_equations; lia).
    assert (DSG : SHF + 8 <= FLG \/ FLG + 1 <= SHF)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; unfold ablk, AIMG_HI, KLS in FB, GB; Z.div_mod_to_equations; lia).
    pose proof (munch_refl [(SHF, SHF + 8); (F, F + 8)] m) as MU1. pose proof (wmono_refl asegs m) as WM1.
    zrunb [0x929d4].
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      lazymatch goal with MIx : mem_inv asegs mx |- _ => pose proof MIx as MIp; change (mem_inv asegs mx) with (ibx (mem_inv asegs mx)) in MIp end end.
    lazymatch type of MU1 with ?T => change T with (ibx T) in MU1 end.
    lazymatch type of WM1 with ?T => change T with (ibx T) in WM1 end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => pose proof (munch_refl [(FLG, FLG + 1)] mx) as MU2; pose proof (wmono_refl asegs mx) as WM2 end.
    zs.
    zs.
    zs. zs. zs.
    do 13 zs. zs. zs.
    lazymatch goal with H : rw_cells asegs _ SPA _ |- _ => rename H into FRA2 end.
    lazymatch goal with H : rw_cells asegs _ (SP + -104) _ |- _ => rename H into FRB2 end.
    lazymatch goal with H : stk asegs _ lo SPA |- _ => rename H into STL2 end.
    lazymatch goal with H : stk asegs _ (SPA + 536) (SP + -104) |- _ => rename H into STG2 end.
    eapply stk_release in FRA2; [| exact STL2| lia]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FRA2.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      pose proof (stk_merge asegs mx lo (SPA + 536) (SP + -104) FRA2 STG2 ltac:(lia)) as ST2 end.
    release_frame FRB2 ST2 (bv_unsigned sp).
    apply evtF_done. unfold ibx in MU1, WM1, MIp.
    replace (Z.shiftr F 3 + 2147450888) with (SHF + 8) by lia.
    eexists _, _. do 14 eexists. split; [reflexivity|]. split; [exact MU1|]. split; [exact WM1|]. split; [exact MIp|].
    split; [exact MU2|]. split; [exact WM2|]. split; [eassumption|]. split; [exact ST2| eassumption].
  Qed.
End S.
End CANSEC1.
End InfA_epi.

Module InfA_fin.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.

Import C7_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABytes.
Import KitCore_general.ABase AsanStatementsAndWalkKit_general.AMalloc_iface AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit.AUri_kit.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2ABlobAndU2AStore.U2ABlob U2GlueAndU2Client.U2AClient U2ACall U2GlueAndU2Client.U2AGlue U2IfaceAnd2More.U2AIface
  InfABase InfGlueEAnd3More.InfAGlueE InfAKit
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  InfGlueEAnd3More.InfAIface InfPure_entryAnd3More.InfPure Init_preAndInf_pro.InfA_pro InfA_epi.
Import StepFAndExecF.StepF.
Import StrFun STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Notation in_ranges := NodesAAndSysStepF.NodesA.in_ranges.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.

Import Stdlib.Logic.FunctionalExtensionality.

Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Lemma retrule_val : forall vin have out left rv, 0 <= vin -> 0 <= have -> 0 <= out -> 0 <= left -> 0 <= rv ->
  Z.land (Z.lor (Z.b2z (18446744073709551612 <? 1)) (Z.b2z (Z.lor (Z.lxor vin have) (Z.lxor out left) <? 1))) (Z.b2z (rv <? 1))
  = if ((vin =? have) && (out =? left) && (rv =? 0))%bool then 1 else 0.
Proof.
  intros vin have out left rv H1 H2 H3 H4 H5.
  assert (LX : forall a b, 0 <= a -> 0 <= b -> (Z.lxor a b = 0 <-> a = b)) by (intros; apply Z.lxor_eq_0_iff).
  assert (N1 : 0 <= Z.lxor vin have) by (apply Z.lxor_nonneg; lia).
  assert (N2 : 0 <= Z.lxor out left) by (apply Z.lxor_nonneg; lia).
  assert (N3 : 0 <= Z.lor (Z.lxor vin have) (Z.lxor out left)) by (apply Z.lor_nonneg; lia).
  pose proof (Z.lor_eq_0_iff (Z.lxor vin have) (Z.lxor out left)) as LO.
  change (18446744073709551612 <? 1) with false. cbn [Z.b2z]. rewrite Z.lor_0_l.
  destruct (Z.eqb_spec vin have) as [E1|E1]; destruct (Z.eqb_spec out left) as [E2|E2]; destruct (Z.eqb_spec rv 0) as [E3|E3]; cbn [andb];
    destruct (Z.ltb_spec (Z.lor (Z.lxor vin have) (Z.lxor out left)) 1) as [Q|Q]; destruct (Z.ltb_spec rv 1) as [Q2|Q2]; cbn [Z.b2z];
    try reflexivity; exfalso;
    first [ lia
          | apply E1, LX; [lia| lia|]; apply LO; lia
          | apply E2, LX; [lia| lia|]; apply LO; lia
          | assert (Z.lor (Z.lxor vin have) (Z.lxor out left) = 0) by (apply LO; split; apply LX; lia); lia ].
Qed.

Section CANSEC1. Context {rc : runConstT}.
Section R.
  Variables (RNG : footprint) (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).

  Lemma inf_retrule : forall (SPA Zs F0 S : Z) (vin out left have rv : Z) (v0 v8 v16 v240 vret vput vnext v504 j512 j520 : word)
      (x1 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x28 x30 x31 : word) (m : amem)
      (K : forall (rc' : Z) (y11 y12 y13 : word),
         (rc' = rv \/ rc' = 18446744073709551611) -> (rc' = 0 -> vin <> have \/ out <> left) ->
         evtF asegs RNG POST
           (* 1.4 keeps out in a1, left in t4, have in s11 and the return code in s7 (1.3.1: s10, t5, s8, s11) *)
           (MS (mkR x1 (Z_to_bv 64 SPA) gp tp x5 x6 x7 x8 (Z_to_bv 64 SPA) x10 y11 y12 y13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 (Z_to_bv 64 rc') x24 x25 x26 (Z_to_bv 64 have) x28 (Z_to_bv 64 left) x30 x31)
               FR (Z_to_bv 64 0x92998) fc None m (seg_rom asegs))),
    0 <= vin < 4294967296 -> 0 <= have < 4294967296 -> 0 <= out < 4294967296 -> 0 <= left < 4294967296 -> 0 <= rv < 18446744073709551616 ->
    rng RNG SPA 536 ->
    rw_cells asegs m SPA (inf_locals S Zs F0 v0 v8 v16 v240 vret (Z_to_bv 64 vin) (Z_to_bv 64 out) vput vnext v504 j512 j520) ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 SPA) gp tp x5 x6 x7 x8 (Z_to_bv 64 SPA) x10 (Z_to_bv 64 out) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 (Z_to_bv 64 rv) x24 x25 x26 (Z_to_bv 64 have) x28 (Z_to_bv 64 left) x30 x31)
          FR (Z_to_bv 64 0x92964) fc None m (seg_rom asegs)).
  Proof.
    intros until m. intros K RVIN RHAVE ROUT RLEFT RRV RFRM FRM.
    unfold inf_locals in FRM.
    do 11 zs.
    setreg 11 (Z_to_bv 64 (if ((vin =? have) && (out =? left) && (rv =? 0))%bool then 1 else 0)) ltac:(rewrite retrule_val by lia; reflexivity).
    destruct ((vin =? have) && (out =? left) && (rv =? 0))%bool eqn:NP.
    -
      zs. zs.
      rewrite <- (Z_to_bv_mod64 (-5)). change ((-5) mod 2 ^ 64) with 18446744073709551611.
      eapply K; [right; reflexivity| intros X; discriminate X].
    - zs.
      eapply K; [left; reflexivity|]. intros ->.
      destruct (Z.eqb_spec vin have) as [E1|E1]; [| left; exact E1]. destruct (Z.eqb_spec out left) as [E2|E2]; [| right; exact E2].
      cbn in NP. discriminate NP.
  Qed.

  Lemma inf_uwret : forall (SPA Zs F0 S : Z) (v0 v8 v16 v240 vret vin vout vput vnext v504 j512 j520 : word)
      (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (m : amem)
      (* 1.4 loads one more frame word (ld a2,448(s1)), copies s3 into t4 (1.3.1: t5), and joins the return rule, whose
         ld a1,432(s1) the walk takes too *)
      (* the join's ld a1,432(s1) leaves out (frame slot 432 = vout) in a1, which inf_fin's 1.4 entry needs *)
      (K : forall (y12 y13 : word),
         evtF asegs RNG POST
           (MS (mkR x1 (Z_to_bv 64 SPA) gp tp x5 x6 x7 x8 (Z_to_bv 64 SPA) (Z_to_bv 64 F0) vout y12 y13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x19 x30 x31)
               FR (Z_to_bv 64 0x92964) fc None m (seg_rom asegs))),
    rng RNG SPA 536 ->
    rw_cells asegs m SPA (inf_locals S Zs F0 v0 v8 v16 v240 vret vin vout vput vnext v504 j512 j520) ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 SPA) gp tp x5 x6 x7 x8 (Z_to_bv 64 SPA) (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x92900) fc None m (seg_rom asegs)).
  Proof.
    intros until m. intros K RFRM FRM. unfold inf_locals in FRM.
    do 7 zs. eapply K.
  Qed.
End R.

Section F.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variable fflag : alayout -> Z -> Z -> Z.
  Notation FB0 F := (mkABlock (ABFake 0) F 64).
  Hypothesis AI_fake_flag : forall L RNG st LB m cls F N,
    AHEAP AI L RNG st LB m -> In (mkABlock (ABFake cls) F N) LB ->
    rw_cells asegs m (fflag L cls F) [C1 (Z_to_bv 8 1)] /\ rng RNG (fflag L cls F) 1
    /\ ablk (fflag L cls F) (fflag L cls F + 1) /\ fflag L cls F + 1 <= ATOP
    /\ (forall b, In b LB -> fflag L cls F + 1 <= ab_addr b \/ ab_addr b + ab_size b <= fflag L cls F)
    /\ ~ in_ranges CI (fflag L cls F).
  Hypothesis AI_fake_release : forall L RNG st LB m cls F N,
    AHEAP AI L RNG st (mkABlock (ABFake cls) F N :: LB) m ->
    AHEAP AI L RNG st LB (write_to_mem m (wa (fflag L cls F)) [Z_to_bv 8 0]).

  Variables (L : alayout) (RNG : footprint) (stA : astate) (LBr : list ablock).
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32).
  Variables (m0 : amem) (payload : list Z).
  Notation SP := (bv_unsigned sp).

  Local Ltac dj12 := cbn [disjoint_from]; repeat split; try exact I; lia.

  Lemma inf_fin_epi : forall (cx : ictx) (SPA Zs F0 lo Fu : Z) (st : ist) (rc' : Z) (lf cf wf fo fw : Z -> Z)
      (v0 v8 v16 v240 v504 vnext j512 j520 zti zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total back was pad : word)
      (h0 h1 h2 : word) (jk : list byte) (c0 c1 c2 c3 c4 c5 c6 c7 : bv 8)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x26 x27 x28 x29 x30 x31 : word) (m : amem),
    inf_ctx cx (ILAY SP SPA Zs F0 lo) AI RNG (FB0 F0 :: LBr) -> atmost1_c0 LBr -> atmost1_c2 LBr -> strm_home LBr Fu Zs ->
    (c_w cx <> 0 -> c_q cx + c_n cx <= c_w cx \/ c_w cx + 32768 <= c_q cx) ->
    Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    rng RNG F0 64 -> rng RNG (Z.shiftr F0 3 + 2147450880) 8 ->
    sinv cx st lf cf -> inf_arr_ok cx wf fo -> 0 <= rc' < 18446744073709551616 -> (rc' = 0 -> M2 cx st < M2e cx) ->
    inf_vis cx (ILAY SP SPA Zs F0 lo) st lf cf wf fo payload v0 v8 v16 v240 v504 vnext j512 j520
            (Z_to_bv 64 (c_q cx + t_cin st)) (Z_to_bv 64 (c_n cx - t_cin st)) zti (Z_to_bv 64 (c_ob cx + t_cout st)) (Z_to_bv 64 (c_osz cx - t_cout st))
            zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total (Z_to_bv 64 (t_hold st)) (Z_to_bv 64 (t_bits st)) back was pad m ->
    inf_hid cx (ILAY SP SPA Zs F0 lo) AI L RNG stA (FB0 F0 :: LBr) LBr m0 fw (inf_SAVED ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
            [C8 h0; C8 h1; C8 h2; CB 32 jk; C8 (Z_to_bv 64 (fflag L 0 F0))] [C1 c0; C1 c1; C1 c2; C1 c3; C1 c4; C1 c5; C1 c6; C1 c7] m ->
    evtF asegs RNG (inf_ret AI L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc stA LBr cx Fu Zs lo payload m0)
      (MS (mkR x1 (Z_to_bv 64 SPA) gp tp x5 x6 x7 sp (Z_to_bv 64 SPA) (Z_to_bv 64 F0) x11 x12 x13 x14 x15 x16 x17
               (* the 1.4 epilogue homes: return code s7, fake shadow s8, fake frame s9 (InfA_epi) *)
               x18 x19 x20 x21 x22 (Z_to_bv 64 rc') (Z_to_bv 64 (Z.shiftr F0 3 + 2147450880)) (Z_to_bv 64 F0) x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x92998) fc None m (seg_rom asegs)).
  Proof using AI_fake_flag AI_fake_release.
    intros until m. intros CTX NOL AM1 SHOME PAYW PAYR PLEN RF0 RSF0 SI ARR RRC M2C VIS HID.
    change (ibx (c_w cx <> 0 -> c_q cx + c_n cx <= c_w cx \/ c_w cx + 32768 <= c_q cx)) in PAYW.
    pose proof HID as (AH & _).
    pose proof (inf_facts AI L RNG stA _ cx _ m AH CTX) as LIN0.
    destruct (AI_fake_flag L RNG stA _ m 0 F0 64 AH ltac:(left; reflexivity)) as (FLC & RFLG & GB & GTOP & GBL & GCI).
    set (FLG := fflag L 0 F0) in *.
    pose proof SI as (RN & _ & _ & _). unfold IDefs.RNG in RN. cbv zeta in RN. destruct RN as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & _).
    pose proof CTX as (S16 & SB & (ps & HPS & PAYH) & _ & RZ & RSZ & HF0 & F064 & F0B & RS & RSS & OBE & OSZ & OCI & ROB & ROBS & WDC
                     & D1 & NR & D16 & RD & RSD & LOC & LOS & SPAR & SPA32 & SP16 & SPT & RSTK & RI & RISH & RSFU & TABC1 & TABC2 & LBABLK).
    cbn [l_SP l_SPA l_Zs l_F0 l_lo] in *.
    pose proof VIS as (FRM & STRM & SSC & LENS & WORK & CODES & TAIL & OUT & PAYB & STK & MI & MNE).
    cbn [l_SP l_SPA l_Zs l_F0 l_lo] in *.
    destruct HID as (_ & SHZ & SHS & SHO & WIN & UNP & SAVED & _ & FK & _ & FKSH & _ & SUBL & CAG & SHLF & SHDF & SHOR & SHO6
                     & IT1 & IT2 & IT3 & IT4 & IT5 & IT6 & GAP & (obr & OBR) & WFU).
    cbn [l_SP l_SPA l_Zs l_F0 l_lo] in *.
    unfold inf_locals in FRM. apply rw_cells_forget in FRM. destruct FRM as [jB FRB]. cbn [cells_size csize Nat.add] in FRB.
    atop_facts. unfold KEND in SPT.
    assert (ESPA : SPA = (SP - 640) - (SP - 640) mod 32) by (Z.div_mod_to_equations; lia).
    assert (F0TOP : F0 + 64 <= ATOP) by (pose proof (AI_block_bounds AI _ _ _ _ _ _ AH HF0) as (_ & _ & X); exact X).
    assert (GF : FLG + 1 <= F0 \/ F0 + 64 <= FLG) by (exact (GBL _ HF0)).
    eapply evtF_mono;
      [ eapply (inf_epi ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo SPA RNG ltac:(lia) LOC SP16 ltac:(unfold KEND; lia) ESPA RSTK RI
                   F0 FLG F064 F0B F0TOP GB GTOP GF RF0 RSF0 RFLG);
         [exact STK| exact GAP| exact MI| exact FRB| exact SAVED| exact FK| exact FLC| exact FKSH] |].
    cbv beta. intros ms' (mp & m' & q5 & q6 & q7 & q11 & q12 & q13 & q14 & q15 & q16 & q17 & q28 & q29 & q30 & q31
                          & -> & MU1 & WM1 & MIp & MU2 & WM2 & MI' & ST' & FLC').
    destruct LIN0 as (Fu' & ZSE & FU256 & HFU & (S1 & S2 & bS & BS0 & BS1 & BS2) & (U1 & U2 & bU & BU0 & BU1 & BU2) & (F1 & F2 & bF & BF0 & BF1 & BF2)
                     & DL1 & DL2 & (bD & BD0 & BD1 & BD2) & (cSU & CSU0 & CSU1 & CSU2) & (cSF & CSF0 & CSF1 & CSF2) & (cUF & CUF0 & CUF1 & CUF2)
                     & (cSD & CSD0 & CSD1 & CSD2) & (cUD & CUD0 & CUD1 & CUD2) & (cFD & CFD0 & CFD1 & CFD2)).
    cbn [l_SP l_SPA l_Zs l_F0 l_lo] in *.
    destruct SHOME as (HFUr & ZSE2 & FUr256 & FUB). assert (Fu' = Fu) by lia. subst Fu'.
    pose proof (ablk_lin _ _ GB) as (GB1 & GB2 & GB3 & GB4). unfold AIMG_HI in GB1.
    destruct (ablk_ind _ _ GB) as (bG & BG0 & BG1 & BG2). unfold KLS in BG1.
    pose proof (GBL _ HPS) as GS. pose proof (GBL _ HFU) as GU. cbn [ab_addr ab_size] in GS, GU, GF.
    assert (GD : FLG + 1 <= c_q cx \/ c_q cx + c_n cx <= FLG).
    { destruct PAYH as [(pd & HPD & _)|(N0 & DE)]; [exact (GBL _ HPD)| lia]. }
    assert (GOB : FLG + 1 <= c_ob cx \/ c_ob cx + 262144 <= FLG).
    { destruct OCI as (iv & OCI1 & OCI2 & OCI3). destruct (Z_lt_le_dec FLG (c_ob cx)) as [X|X]; [left; lia|].
      destruct (Z_lt_le_dec FLG (c_ob cx + 262144)) as [Y|Y]; [| right; lia]. exfalso. apply GCI. exists iv. split; [exact OCI1| lia]. }
    assert (F8 : F0 mod 8 = 0) by (clear - F064; Z.div_mod_to_equations; lia).
    assert (Z8 : Zs mod 8 = 0) by (clear - ZSE2 FUr256; Z.div_mod_to_equations; lia).
    unfold A_OUTBUF in OBE.
    assert (O8 : c_ob cx mod 8 = 0) by (rewrite OBE; reflexivity).
    pose (W12 := [(Z.shiftr F0 3 + 2147450880, Z.shiftr F0 3 + 2147450880 + 8); (F0, F0 + 8); (FLG, FLG + 1)]).
    assert (MU12 : munch W12 m m').
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        intros x Hx; clear - Hx; unfold W12 in *; cbn [outside] in *; tauto. }
    pose proof (wmono_trans asegs _ _ _ WM1 WM2) as WM12.
    assert (AHp : AHEAP AI L RNG stA (FB0 F0 :: LBr) mp).
    { eapply (AI_frame AI _ _ _ _ m mp _ AH MU1 WM1).
      constructor; [cbn [fst snd]; eapply (acr_fake_sh AI _ 0 F0 64 F0 8); [exact HF0| exact F8| lia| lia| lia]|].
      constructor; [cbn [fst snd]; eapply acr_fake; [exact HF0| lia| lia]| constructor]. }
    assert (EQ : m' = write_to_mem mp (wa FLG) [Z_to_bv 8 0]).
    { apply inf_mem_eq_single; [lia| lia| exact MU2|]. apply inf_byte_of_c1; [exact FLC'| lia]. }
    assert (AH' : AHEAP AI L RNG stA LBr m') by (rewrite EQ; subst FLG; apply (AI_fake_release L RNG stA LBr mp 0 F0 64 AHp)).
    assert (OUT12 : forall a, aclient_addr CI LBr SP a -> outside W12 a).
    { intros a HC.
      destruct (inf_client_outside AI L RNG stA LBr m F0 FLG lo SP a AH ltac:(intros b Hb; apply LBABLK; right; exact Hb) F0B F8 GB GBL GCI LOC ltac:(lia) HC)
        as (O1 & O2 & O3 & O4).
      unfold W12. cbn [outside]. repeat split; try exact I; lia. }
    assert (CAG' : client_agree AI LBr SP (inf_WR cx (ILAY SP 0 Zs 0 lo)) m0 m').
    { eapply client_agree_trans; [exact CAG|]. eapply (client_agree_munch AI LBr _ _ W12 m m' MU12 WM12). intros a _ HC _. exact (OUT12 a HC). }
    clear OUT12 CAG.
    assert (SHFU : shad Fu = Z.shiftr Zs 3 + 2147450880 - 4)
      by (rewrite shad_div; unfold ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; clear - ZSE2 FUr256; Z.div_mod_to_equations; lia).
    assert (DJU : disjoint_from W12 (shad (c_q cx)) (shad (c_q cx + c_n cx - 1) + 1 - shad (c_q cx))).
    { unfold W12. cbn [disjoint_from]. rewrite !shad_div. unfold ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
      clear - F8 F1 F2 BF0 BF1 BF2 DL1 DL2 BD0 BD1 BD2 CFD0 CFD1 CFD2 GB1 GB3 BG0 BG1 BG2 GD D1 NR H. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    destruct (shr3_lin8 F0 ltac:(lia) F8) as (qF & EQF & QF). destruct (shr3_lin8 Zs ltac:(lia) Z8) as (qZ & EQZ & QZ).
    destruct (shr3_lin8 (c_ob cx) ltac:(lia) O8) as (qO & EQO & QO).
    unfold W12 in *. clear W12. rewrite ?EQF, ?EQZ, ?EQO in *.
    exists rc', st, lf, cf, wf, fo, zti, zto, zmsg, zopq, zdt, zadl, zres, zp1, zp2, zp3, havedict, dmax, check, total, back, was, pad.
    exists q5, q6, q7, q11, q12, q13, q14, q15, q16, q17, q28, q29, q30, q31, m'.
    split; [reflexivity|]. split; [exact RRC|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact AH'|]. split; [exact CAG'|].
    split.
    {
      unfold inf_objs, strm_sh. rewrite ?EQZ, ?EQO.
      split; [split; [exact HFUr| split; [exact ZSE2| split; [exact FUr256| exact FUB]]]|].
      split.
      { split; [eapply shadow_bytes_munch; [exact SHZ| exact MU12| dj12]|]. split; [exact RZ|].
        rewrite SHFU.
        split; [eapply wr_at_transport; [exact WFU| exact WM12]| exact RSFU]. }
      split.
      { exists ps. split; [destruct HPS as [X|X]; [discriminate X| exact X]|].
        destruct PAYH as [(pd & HPD & NP & PNE)|(N0 & DE)]; [left; exists pd; split; [destruct HPD as [X|X]; [discriminate X| exact X]| split; assumption]| right; split; assumption]. }
      split.
      { destruct WDC as [W0|(_ & _ & (pw & HPW) & _)]; [left; exact W0| right; exists pw; destruct HPW as [X|X]; [discriminate X| exact X]]. }
      split; [exact NOL|]. split; [exact OBE|]. split; [exact OSZ|]. split; [exact OCI|].
      split; [eapply shadow_bytes_munch; [exact SHO| exact MU12| dj12]|].
      split; [exact ROB|]. split; [exact ROBS|]. split; [exact D1|]. split; [exact NR|]. split; [exact D16|]. split; [exact PAYR|]. split; [exact PLEN|].
      split; [eapply unpoisoned_munch; [exact UNP| exact MU12| exact DJU]|]. split; [exact RD|]. split; [exact RSD|].
      split.
      { unfold u2_tabsh.
      split; [eapply shadow_bytes_munch; [exact SHLF| exact MU12| dj12]|]. split; [eapply shadow_bytes_munch; [exact SHDF| exact MU12| dj12]|].
      split; [eapply shadow_bytes_munch; [exact SHOR| exact MU12| dj12]|]. split; [eapply shadow_bytes_munch; [exact SHO6| exact MU12| dj12]|].
      split; [eapply shadow_bytes_munch; [exact IT1| exact MU12| dj12]|]. split; [eapply shadow_bytes_munch; [exact IT2| exact MU12| dj12]|].
      split; [eapply shadow_bytes_munch; [exact IT3| exact MU12| dj12]|]. split; [eapply shadow_bytes_munch; [exact IT4| exact MU12| dj12]|].
      split; [eapply shadow_bytes_munch; [exact IT5| exact MU12| dj12]|]. eapply shadow_bytes_munch; [exact IT6| exact MU12| dj12]. }
      split; [exact AM1|]. split; [intros b Hb; apply LBABLK; right; exact Hb|]. split; [exact TABC1|]. split; [exact TABC2| exact PAYW]. }
    split; [apply ainv_of_sinv; exact SI|]. split; [exact MNE|].
    split.
    {
      assert (DJA : forall A N, 0 <= N ->
                (Zs <= A /\ A + N <= Zs + 112) \/ (c_p cx <= A /\ A + N <= c_p cx + 7176) \/ (c_ob cx <= A /\ A + N <= c_ob cx + 262144)
                \/ (c_q cx <= A /\ A + N <= c_q cx + c_n cx) ->
                disjoint_from [(qF + 2147450880, qF + 2147450880 + 8); (F0, F0 + 8); (FLG, FLG + 1)] A N).
      { clear - QF F1 F2 BF0 BF1 BF2 GB1 GB3 BG0 BG1 BG2 GF GS GU GD GOB S1 S2 BS0 BS1 BS2 U1 U2 BU0 BU1 BU2 ZSE2 CSF0 CSF1 CSF2 CUF0 CUF1 CUF2
                CFD0 CFD1 CFD2 DL1 DL2 BD0 BD1 BD2 OBE H.
        intros A N HN HR. cbn [disjoint_from]. repeat split; try exact I; lia. }
      unfold inf_emem. cbv zeta.
      split; [eapply rw_cells_transport; [exact STRM| exact MU12| exact WM12|]; unfold strm_cells; cbn [cells_size csize Nat.add];
              apply DJA; [clear; lia| left; clear; lia]|].
      split; [eapply rw_cells_transport; [exact SSC| exact MU12| exact WM12|]; unfold istate_cells; cbn [cells_size csize Nat.add];
              apply DJA; [clear; lia| right; left; clear; lia]|].
      split; [unfold f16arr in LENS |- *; eapply u16arr_transport; [exact LENS| exact MU12| exact WM12|]; rewrite fws_length;
              apply DJA; [clear; lia| right; left; clear; lia]|].
      split; [unfold f16arr in WORK |- *; eapply u16arr_transport; [exact WORK| exact MU12| exact WM12|]; rewrite fws_length;
              apply DJA; [clear; lia| right; left; clear; lia]|].
      split; [unfold f32arr in CODES |- *; eapply u32arr_transport; [exact CODES| exact MU12| exact WM12|]; rewrite fws_length;
              apply DJA; [clear; lia| right; left; clear; lia]|].
      split; [eapply rw_cells_transport; [exact TAIL| exact MU12| exact WM12|]; unfold itail_cells; cbn [cells_size csize Nat.add];
              apply DJA; [clear; lia| right; left; clear; lia]|].
      split; [unfold f8arr in OUT |- *; eapply u8arr_transport; [exact OUT| exact MU12| exact WM12|]; rewrite map_length, seq_length, Z2Nat.id by (clear - OSZ; lia);
              apply DJA; [clear - OSZ; lia| right; right; left; clear - OSZ; lia]|].
      split; [eapply bytes_at_transport; [exact PAYB| exact MU12|]; rewrite map_length, PLEN;
              apply DJA; [clear - NR; lia| right; right; right; clear; lia]|].
      split; [exact ARR|].
      split.
      { exists obr. eapply rw_cells_transport; [exact OBR| exact MU12| exact WM12|]. cbn [cells_size csize Nat.add].
        rewrite Nat.add_0_r, Z2Nat.id by (clear - OSZ; lia). apply DJA; [clear - OSZ; lia| right; right; left; clear - OSZ; lia]. }
      intros WN. destruct (WIN WN) as (_ & FW). exists fw.
      destruct WDC as [W0|(W16 & WB & (pw & HPW) & _)]; [contradiction|].
      pose proof (ablk_lin _ _ WB) as (WB1 & WB0 & WB3 & WB4). unfold AIMG_HI in WB1.
      destruct (ablk_ind _ _ WB) as (bW & BW0 & BW1 & BW2). unfold KLS in BW1.
      pose proof (AI_blocks_disjoint AI _ _ _ _ _ _ _ AH HPW HF0 ltac:(discriminate)) as DWF. cbn [ab_addr ab_size] in DWF.
      pose proof (GBL _ HPW) as GW. cbn [ab_addr ab_size] in GW.
      unfold f8arr in FW |- *. eapply u8arr_transport; [exact FW| exact MU12| exact WM12|]. rewrite map_length, seq_length.
      clear - QF F1 F2 BF0 BF1 BF2 GB1 GB3 BG0 BG1 BG2 WB1 WB0 WB3 WB4 BW0 BW1 BW2 DWF GW H.
      cbn [disjoint_from]. repeat split; try exact I; lia. }
    split; [exact M2C| eapply leave_wm; exact SI].
  Qed.

  Lemma inf_fin : forall (cx : ictx) (SPA Zs F0 lo Fu : Z) (st : ist) (rv : Z) (lf cf wf fo fw : Z -> Z)
      (v0 v8 v16 v240 v504 vnext j512 j520 zti zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total back was pad : word)
      (h0 h1 h2 : word) (jk : list byte) (c0 c1 c2 c3 c4 c5 c6 c7 : bv 8)
      (x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x26 x28 x30 x31 : word) (m : amem),
    inf_ctx cx (ILAY SP SPA Zs F0 lo) AI RNG (FB0 F0 :: LBr) -> atmost1_c0 LBr -> atmost1_c2 LBr -> strm_home LBr Fu Zs ->
    (c_w cx <> 0 -> c_q cx + c_n cx <= c_w cx \/ c_w cx + 32768 <= c_q cx) ->
    Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    0 <= c_cin0 cx <= c_n cx ->
    rng RNG F0 64 -> rng RNG (Z.shiftr F0 3 + 2147450880) 8 ->
    sinv cx st lf cf -> inf_arr_ok cx wf fo -> 0 <= rv < 18446744073709551616 ->
    inf_vis cx (ILAY SP SPA Zs F0 lo) st lf cf wf fo payload v0 v8 v16 v240 v504 vnext j512 j520
            (Z_to_bv 64 (c_q cx + t_cin st)) (Z_to_bv 64 (c_n cx - t_cin st)) zti (Z_to_bv 64 (c_ob cx + t_cout st)) (Z_to_bv 64 (c_osz cx - t_cout st))
            zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total (Z_to_bv 64 (t_hold st)) (Z_to_bv 64 (t_bits st)) back was pad m ->
    inf_hid cx (ILAY SP SPA Zs F0 lo) AI L RNG stA (FB0 F0 :: LBr) LBr m0 fw (inf_SAVED ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
            [C8 h0; C8 h1; C8 h2; CB 32 jk; C8 (Z_to_bv 64 (fflag L 0 F0))] [C1 c0; C1 c1; C1 c2; C1 c3; C1 c4; C1 c5; C1 c6; C1 c7] m ->
    evtF asegs RNG (inf_ret AI L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc stA LBr cx Fu Zs lo payload m0)
      (* the 1.4 return-rule homes (out a1, rv s7, have s11, left t4) and the epilogue homes (s8, s9) *)
      (MS (mkR x1 (Z_to_bv 64 SPA) gp tp x5 x6 x7 sp (Z_to_bv 64 SPA) (Z_to_bv 64 F0) (Z_to_bv 64 (t_out st)) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 (Z_to_bv 64 rv) (Z_to_bv 64 (Z.shiftr F0 3 + 2147450880)) (Z_to_bv 64 F0) x26
               (Z_to_bv 64 (c_n cx - t_cin st)) x28 (Z_to_bv 64 (c_osz cx - t_cout st)) x30 x31)
          FR (Z_to_bv 64 0x92964) fc None m (seg_rom asegs)).
  Proof using AI_fake_flag AI_fake_release.
    intros until m. intros CTX NOL AM1 SHOME PAYW PAYR PLEN CIN0 RF0 RSF0 SI ARR RRV VIS HID.
    pose proof SI as (RN & _ & _ & _). unfold IDefs.RNG in RN. cbv zeta in RN. destruct RN as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & _).
    pose proof CTX as (S16 & SB & _ & _ & RZ & RSZ & HF0 & F064 & F0B & RS & RSS & OBE & OSZ & OCI & ROB & ROBS & WDC
                     & D1 & NR & D16 & RD & RSD & LOC & LOS & SPAR & SPA32 & SP16 & SPT & RSTK & RI & RISH & RSFU & TABC1 & TABC2 & LBABLK).
    pose proof VIS as (FRM & _). cbn [l_SP l_SPA l_Zs l_F0 l_lo] in *.
    eapply (inf_retrule RNG gp tp FR fc _ SPA Zs F0 (c_p cx) (c_n cx - c_cin0 cx) (t_out st) (c_osz cx - t_cout st) (c_n cx - t_cin st) rv);
      [| lia| lia| lia| lia| exact RRV| eapply rng_sub'; [exact RSTK| lia]| exact FRM].
    intros rc' y11 y12 y13 RCV PROGRESS.
    eapply (inf_fin_epi cx SPA Zs F0 lo Fu st rc' lf cf wf fo fw); try eassumption.
    - destruct RCV as [->| ->]; lia.
    - intros RC0. eapply leave_progress; [exact SI| exact CIN0| lia|]. apply PROGRESS. exact RC0.
  Qed.
End F.
End CANSEC1.
End InfA_fin.
