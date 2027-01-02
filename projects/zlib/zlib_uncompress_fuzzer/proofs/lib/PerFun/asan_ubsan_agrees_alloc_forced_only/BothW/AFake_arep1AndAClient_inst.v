(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AFake_arep1.v, SHA-256
   52c9258461cff82150e424549a26a414623f91e6a0d97d8f7ed670cff9ebfa77 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AClient_inst.v, SHA-256
   50d4db0351f33d73ed48862dfb29bfb73ad25113aed81b67231aa7aedb72f22f; 2 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AFake_arep1AndAClient_inst_2.v,
   SHA-256 7e26bdff51f0f2b74439c3c0d7b81dcec5de8c2188eda9c68d7b2cf4e9a52d54; 2 modules of that file joined in this one;
   loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AFake_arep1AndAClient_inst.v,
   SHA-256 11799c111bffa382c17f75750bedfe0cef6722a3e6fa767d5a823871e818300f,
   projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AFake_arep0L.v, SHA-256
   8e50bfebaced1ee837aeddc23c2b323f1ec97269ec94cb9dbdb50696011b6324, and
   projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AClient_inst.v, SHA-256
   6e6d65d51e77e670668628fb1faa37d6f169aef858b58d021ddebdce4ffd0035; with the module paths, names and addresses of this
   target; the module AFake_arep0L of the second file in place of AFake_arep1, the lemma SM0_AI of the third, and no
   lemmas on fake stack frames of class 1, which this program does not have. *)
(* 2 modules, each named after the file that it was; other files name them AFake_arep1AndAClient_inst.<module>:
   AFake_arep0L, AClient_inst. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw PropExec SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  MachineSteps_MStateAndPropExec MemAnd3More Cells MachineStepsAndNumberGoals RegsEquivAnd2More Arr Tac InitMem ITree
  Nodes Decode ZifyLit MachineSteps_FastStepsAndStepDiet SysStepAndMonadX.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  ITreeA
  Shadow NodesAAndSysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree AsanCtrl
  AsanEmbed Prelim StdioAnd5More AsanProgDepsAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  Stdio_kitAndRtCells AProtoAnd2More ABase ABytes BothStatementsAndWalkKit BothRuntimeState
  FakeCellsAndAFake_iface_data ATsafeProgAndAFake_iface F_tlsgaAnd5More F_m2s_b AFake_arep AFake_arep2L AFake_inst.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.ck Require C8_Iface C8_IfaceHeap C8_1 C8_11.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  KitCore_general BothRuntimeState_general AsanMemset_code_generalAndC8_2_general2 AD_main_C_generalAnd6More
  SFModel_generalAndF_memset_general.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require
  U2IfaceAnd2More.

Module AFake_arep0L.
Import STRW_memsetAndRunDraw.RunDraw.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem Cells MemAnd3More.Exec.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
Import RegsEquivAnd2More.Frame Arr
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem ITree
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import StepFAndExecF.ExecF ITreeA Shadow.
Import STree OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl
  AsanEmbed.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.AProto.

Import C8_Iface.AProto.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes.
Import BothRuntimeState_general2And3More.ABase_general.ABase KitCore_general.ABase
  BothStatementsAndWalkKit.AMalloc_iface.
Import BothRuntimeState.ADepot_iface.
Import AsanW.KitCore.ARep.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState.ARep.
Import BothRuntimeState_general.ALayout BothRuntimeState.ALayout.
Import BothRuntimeState.AHeapP.
Import C8_Iface.AHeapP.

Import C8_IfaceHeap.ARepExt.
Import C8_Iface.FsKit.
Import FakeCellsAndAFake_iface_data.AFake_iface_data2.AFake_iface.
Import AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.AFake_arep.
Import ATsafeProgAndAFake_iface.AFake_iface F_tlsgaAnd5More.F_tlsga
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.F_m2s_b
  F_tlsgaAnd5More.AFake_sm0 F_tlsgaAnd5More.AFake_sm2 F_tlsgaAnd5More.AFake_sm0L
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AFake_arep.
Import StepFAndExecF.StepF.
Import FakeCellsAndAFake_iface_data.FakeCells.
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
Local Notation in_ranges := NodesAAndSysStepF.NodesA.in_ranges.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import AD_main_C_generalAnd6More.AD_main_C_general.AFake_arep0L.
Section CANSEC1. Context {rc : runConstT}.
Section S.
Variable DI : ADepotIface.
Variables (AQ ASEC : alayout -> astate -> aconc -> amem -> Prop).
Notation AH := (AFake_arep.AH DI AQ ASEC).
Hypothesis HL : ahole_laws AH.
Variable CI : list (Z * Z).
Hypothesis CI_OK : forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= AIMG_HI.
Local Notation AREP_cells := (AFake_arep.AREP_cells DI AQ ASEC).
Local Notation HB_FAKE := (AFake_arep.HB_FAKE DI AQ ASEC).
Local Notation arep_ext_sm0 := (AFake_arep.arep_ext_sm0 DI AQ ASEC HL).
Local Notation sm0_postP := (AFake_arep.sm0_postP DI AQ ASEC CI).
Notation FB0 F := (mkABlock (ABFake 0) F 64).

Definition atmost1_c0 (LB : list ablock) : Prop :=
  forall F1 n1 F2 n2, In (mkABlock (ABFake 0) F1 n1) LB -> In (mkABlock (ABFake 0) F2 n2) LB -> F1 = F2.

Theorem stack_malloc_0_P1 : forall (L : alayout) (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (lo : Z),
  AHEAP_P AH L RNG st LB m ->
  atmost1_c0 LB ->
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - SM_STACK ->
  bv_unsigned sp <= al_top L ->
  tp = Z_to_bv 64 ATP ->
  rng RNG lo (al_top L - lo) -> rng_aimg RNG -> afake_rng L RNG ->
  evtF bsegs RNG (sm0_postP L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc st LB lo m)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           FR (Z_to_bv 64 ASTKMALLOC0) fc None m (seg_rom bsegs)).
Proof.
  intros until lo. intros AHP ATM1 MI ST BOT LO SPT TP RSTK RIMG (RF & RSH & RD).
  pose proof AHP as (ALO & ARNG & [X [AR BL]] & HFK). cbn [AH ah_fake] in HFK.
  pose proof HFK as (G & CE & (h0 & h1 & h2 & hs & HNT) & LOG & NGC & DC1 & DC2 & FL & LV).
  pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11).
  pose proof (ablk_lin _ _ G2) as (GL1 & GL2 & GL3 & GL4). pose proof G5 as (G5s & G5i & G5l). pose proof G7 as (G7s & G7i & G7l).
  unfold BothRuntimeState_general2And3More.ABase_general.ABase.sclr, KLS in G5s, G7s. pose proof G7i as G7I. unfold iclr, AIMG_LO in G7I. pose proof atop_range as ATR.
  destruct CE as (REAL & DTVP & DV & DTV1 & BD & CF & VERB & T48).
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4). pose proof (alayout_t_lin L ALO) as (TL5 & _).
  pose proof (alayout_ctx L ALO) as (CL1 & CL2 & CL3 & CL4 & CL5).
  pose proof (alayout_stack L ALO) as (SK1 & SK2 & SK3).
  destruct (AREP_cells L st X m AR) as (R2 & R11 & R13 & R14 & R15 & R16 & R24 & R25 & R28 & RR).
  pose proof (relro_word m 0xd1380 0x1695d8 RR ltac:(unfold ARELRO_LO; lia) ltac:(unfold ARELRO_HI; lia) ltac:(vm_compute; reflexivity)) as GB0.
  pose proof (relro_word m 0xd2068 8 RR ltac:(unfold ARELRO_LO; lia) ltac:(unfold ARELRO_HI; lia) ltac:(vm_compute; reflexivity)) as G08.
  assert (DESC : rw_cells bsegs m AFSDESC [C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 18446744073709549568)]).
  { unfold AFSDESC. apply (proj2 (rw_cells_app bsegs m 0xd2058 [C8 (Z_to_bv 64 1)] [C8 (Z_to_bv 64 18446744073709549568)])).
    split; [| cbn]; (apply relro_word; [exact RR| unfold ARELRO_LO; lia| unfold ARELRO_HI; lia| vm_compute; reflexivity]). }
  unfold FAKESZ, KHIGH, AIMG_HI, SM_STACK in *.
  set (h := bv_unsigned h0).
  assert (HB : 0 <= h < 2^64) by (subst h; apply bv_unsigned_in_range).
  set (pos1 := Z.land h 16383). set (flag1 := (al_fake L) + 4096 + pos1).
  assert (PB1 : 0 <= pos1 < 16384).
  { subst pos1. change 16383 with (Z.ones 14). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  assert (EFL1 : flag1 = fk_flag L 0 pos1) by (subst flag1; unfold fk_flag, fk_flags; cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.sub]; lia).
  pose proof (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) flag1 1 DC1 ltac:(lia) ltac:(lia) ltac:(lia)) as D31.
  destruct (c1_of_dc m flag1 D31) as [fb1 FLP1].
  destruct (decide (fb1 = Z_to_bv 8 0)) as [E1|NE1].
  -
    subst fb1. subst flag1 pos1. clear D31.
    set (pos := Z.land h 16383). set (flag := (al_fake L) + 4096 + pos). set (F := (al_fake L) + 36864 + pos * 64).
    assert (PB : 0 <= pos < 16384).
    { subst pos. change 16383 with (Z.ones 14). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
    assert (EFL : flag = fk_flag L 0 pos) by (subst flag; unfold fk_flag, fk_flags; cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.sub]; lia).
    assert (EFR : F = fk_frame L 0 pos) by (subst F; unfold fk_frame, fk_frames, fk_fsize; cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.add]; lia).
    assert (EFF : fflag L 0 F = flag) by (rewrite EFR, fflag_frame, <- EFL by lia; reflexivity).
    assert (SHF : shad F = 0x7fff8000 + F / 8) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (SHS : shad (al_fake L) = 0x7fff8000 + (al_fake L) / 8 /\ shlen 11571200 = 1446400).
    { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. split; reflexivity. }
    destruct SHS as [SHS SHL]. rewrite SHL in *.
    assert (SHB : shad (al_fake L) + 4608 + 8 * pos = shad F /\ shad F + 8 <= shad (al_fake L) + 1446400 /\ shad F + 8 <= 0x10007fff8000).
    { rewrite SHF, SHS. subst F. clear - G1 GL1 G3 PB ATR. Z.div_mod_to_equations. lia. }
    destruct SHB as (SB1 & SB2 & SB3).
    assert (SHD : shad F + 8 <= al_fake L \/ al_fake L + 11571200 <= shad F).
    { pose proof G2 as G2c. unfold ablk, AIMG_HI, KLS in G2c. rewrite SHF. subst F. clear - G2c G3 PB ATR. lia. }
    pose proof (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) flag 1 DC1 ltac:(lia) ltac:(lia) ltac:(lia)) as D3.
    assert (FL0 : rw_cells bsegs m flag [C1 (Z_to_bv 8 0)]) by exact FLP1.
    assert (FLM : m (wa flag) = Some (Z_to_bv 8 0)) by (apply (rw_C1_high m flag _ FL0); subst flag; lia).
    pose proof (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) F 24 DC1 ltac:(lia) ltac:(lia) ltac:(lia)) as DJ0.
    pose proof (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) (F + 24) 8 DC1 ltac:(lia) ltac:(lia) ltac:(lia)) as D24.
    pose proof (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) (F + 32) 24 DC1 ltac:(lia) ltac:(lia) ltac:(lia)) as DJ1.
    pose proof (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) (F + 56) 8 DC1 ltac:(lia) ltac:(lia) ltac:(lia)) as D56.
    destruct (c8_of_dc m _ D24) as [j24 F24]. destruct (c8_of_dc m _ D56) as [j56 F56].
    pose proof (dc_sub m (shad (al_fake L)) 1446400 (shad F) 8 DC2 ltac:(lia) ltac:(lia) ltac:(lia)) as DS2.
    destruct (c8_of_dc m _ DS2) as [sh0 SH0].
    destruct (c8c8_of_dc m _ T48) as (tb & te & T48').
    assert (HNT' : rw_cells bsegs m (al_fake L) [C8 (Z_to_bv 64 h); C8 h1; C8 h2; CB 64 hs]) by (subst h; rewrite Z_to_bv_bv_unsigned; exact HNT).
    pose proof ARNG as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
    assert (HPOS : pos = Z.land h 16383) by reflexivity. assert (HFLAG : flag = (al_fake L) + 4096 + pos) by reflexivity.
    assert (HFF : F = (al_fake L) + 36864 + pos * 64) by reflexivity.
    clearbody h pos flag F.
    eapply evtF_mono.
    { eapply (stack_malloc0_cspec RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 FR fc m lo (BothRuntimeState_general2And3More.ABase_general.ABase.al_ctx L)
                   (BothRuntimeState_general2And3More.ABase_general.ABase.al_t L) (al_dtls L) 0x65ccf8 (al_fake L) h pos flag F j24 j56 sh0 h1 h2 hs);
        try exact MI; try exact ST; try exact TP; try eassumption; try reflexivity; try (unfold AIMG_HI; lia).
      all: try (unfold tlsga_cells; split; [exact REAL|]; split; [exact DESC|]; split; [exact DTVP|]; split; [exact DTV1|];
        split; [exact R2|]; split; [exact CF|]; split; [exact GB0|]; split; [exact VERB|]; split; [exact G08|];
        split; [exact DV|]; split; [exact BD|]; exists tb, te; exact T48').
      all: try (eapply rng_sub'; [exact RSTK| lia]).
      all: try (eapply rng_sub'; [exact A3| lia]). }
    cbv beta. intros ms' PO.
    destruct PO as (y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & m' & -> & MU & WM & MI' & ST' & HNT2 & FLN1 & F24' & F56' & SH').
    unfold sm0_W in MU. rewrite SHF in MU.
    assert (OUT : forall a, 0 <= a < 2^64 ->
              ~ (bv_unsigned sp - 208 <= a < bv_unsigned sp) -> ~ ((al_fake L) <= a < (al_fake L) + 8) -> a <> flag ->
              ~ (F + 24 <= a < F + 32) -> ~ (F + 56 <= a < F + 64) -> ~ (2147450880 + F / 8 <= a < 2147450880 + F / 8 + 8) ->
              m' (wa a) = m (wa a)).
    { intros a Ha N1 N2 N3 N4 N5 N6. apply MU. rewrite wa_unsigned by lia. cbn [outside]. repeat split; lia. }
    assert (F64 : F mod 64 = 0) by (rewrite EFR; apply fk_frame_al64; [exact G1| lia]).
    assert (AR' : AREP AH L st X m').
    { eapply (arep_ext_sm0 L st X m m' (bv_unsigned sp) (al_fake L) flag F ALO AR MU WM); first [reflexivity | lia]. }
    assert (NOTIN : ~ In (FB0 F) LB).
    { intros Hin. destruct (LV 0 F 64 Hin) as (_ & _ & pos' & Hp' & HF' & Hb').
      assert (pos' = pos) as ->.
      { rewrite HFF in HF'. unfold fk_frame, fk_frames, fk_fsize in HF'. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.add] in HF'. unfold fk_nframes in Hp'. cbn in Hp'. clear - HF' Hp' PB. lia. }
      rewrite <- EFL in Hb'. rewrite FLM in Hb'. clear - Hb'. assert (X : Z_to_bv 8 0 = Z_to_bv 8 1) by congruence. apply (f_equal bv_unsigned) in X. vm_compute in X. discriminate. }
    assert (HFK' : AFAKE L (FB0 F :: LB) m').
    { split; [exact G|]. split.
      { unfold afake_cells. split; [xport REAL MU WM|]. split; [xport DTVP MU WM|]. split; [xport DV MU WM|]. split; [xport DTV1 MU WM|].
        split; [xportk BD MU WM ltac:(clear -G5s G6 G9 G3 GL1 BOT LO SPT HFLAG HFF PB SHF SB1 SB3 SHD ATR)|]. split; [xport CF MU WM|]. split; [xport VERB MU WM|]. eapply dc_at_any2; [exact T48| exact WM| clear -G7I; lia]. }
      split; [exists (Z_to_bv 64 (h + 1)), h1, h2, hs; exact HNT2|].
      split; [xportk LOG MU WM ltac:(clear -G3 GL1 BOT LO SPT HFLAG HFF PB SHF SHD ATR)|]. split; [xportk NGC MU WM ltac:(clear -G3 GL1 BOT LO SPT HFLAG HFF PB SHF SHD ATR)|].
      split; [eapply dc_at_any; [exact DC1| exact WM| lia]|].
      split; [eapply dc_at_any; [exact DC2| exact WM| lia]|].
      split.
      - intros c pos' b Hc Hp Hb NZ.
        destruct (Z.eq_dec c 0) as [->|NC]; [destruct (Z.eq_dec pos' pos) as [->|NP]|].
        + left. rewrite <- EFR. unfold fk_fsize. reflexivity.
        + right. pose proof (fk_flags_disjoint L 0 pos' 0 pos Hc Hp Hc ltac:(unfold fk_nframes; cbn; lia) ltac:(congruence)) as NE.
          rewrite <- EFL in NE. pose proof (fk_flag_range L 0 pos' Hc Hp) as FRG.
          rewrite OUT in Hb by (first [clear -FRG NE Hb G1 G3 GL1 GL2 GL3 GL4 BOT LO SPT HFF HFLAG PB SHD SHF ATR; unfold FAKESZ in *; lia | unfold FAKESZ in *; lia]). eapply FL; eauto.
        + right. pose proof (fk_flags_disjoint L c pos' 0 pos Hc Hp ltac:(unfold FK_NCLS; lia) ltac:(unfold fk_nframes; cbn; lia) ltac:(congruence)) as NE.
          rewrite <- EFL in NE. pose proof (fk_flag_range L c pos' Hc Hp) as FRG.
          rewrite OUT in Hb by (first [clear -FRG NE Hb G1 G3 GL1 GL2 GL3 GL4 BOT LO SPT HFF HFLAG PB SHD SHF ATR; unfold FAKESZ in *; lia | unfold FAKESZ in *; lia]). eapply FL; eauto.
      - intros c F' n' [E|Hin].
        + injection E as <- <- <-. split; [unfold FK_NCLS; lia|]. split; [reflexivity|].
          exists pos. split; [unfold fk_nframes; cbn; lia|]. split; [exact EFR|].
          rewrite <- EFL. apply (rw_C1_high m' flag _ FLN1). lia.
        + destruct (LV c F' n' Hin) as (Hc & Hn & pos' & Hp & HF' & B1).
          split; [exact Hc|]. split; [exact Hn|]. exists pos'. split; [exact Hp|]. split; [exact HF'|].
          assert (NE : fk_flag L c pos' <> flag).
          { rewrite EFL. apply (fk_flags_disjoint L c pos' 0 pos Hc Hp ltac:(unfold FK_NCLS; lia) ltac:(unfold fk_nframes; cbn; lia)).
            intros E. injection E as -> ->. apply NOTIN. rewrite EFR, <- HF'. rewrite Hn in Hin. unfold fk_fsize in Hin.
            cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.add] in Hin. exact Hin. }
          pose proof (fk_flag_range L c pos' Hc Hp) as FRG. rewrite OUT by (first [clear -FRG NE G1 G3 GL1 GL2 GL3 GL4 BOT LO SPT HFF HFLAG PB SHD SHF ATR; unfold FAKESZ in *; lia | unfold FAKESZ in *; lia]). exact B1. }
    assert (BL' : ablocks L st X (FB0 F :: LB)).
    { destruct BL as (B1 & B2 & B3 & B4). split; [|split; [|split]].
      - intros p A n [E|Hin]; [discriminate| exact (B1 p A n Hin)].
      - intros c A n [E|Hin]; [| exact (B2 c A n Hin)]. injection E as <- <- <-. unfold FAKESZ in *; lia.
      - cbn. exact B3.
      - constructor; [exact NOTIN| exact B4]. }
    assert (AHP' : AHEAP_P AH L RNG st (FB0 F :: LB) m').
    { split; [exact ALO|]. split; [exact ARNG|]. split; [exists X; split; [exact AR'| exact BL']|]. cbn [AH ah_fake]. exact HFK'. }
    assert (BLK : forall b, In b LB -> ablk (ab_addr b) (ab_addr b + ab_size b) /\ ab_addr b + ab_size b <= ATOP
              /\ (ab_addr b + ab_size b <= al_fake L \/ al_fake L + 36864 <= ab_addr b)
              /\ (ab_addr b + ab_size b <= F \/ F + 64 <= ab_addr b)).
    { intros b Hb. destruct b as [[p|c'] A' n']; cbn.
      - pose proof (HB_FAKE L RNG st LB m p A' n' AHP Hb) as [[Q1 [Q2 [Q3 Q4]]] D]. split; [exact Q1|]. first [clear -Q2 Q3 Q4 D HFF PB G1 G3 GL1 ATR; unfold FAKESZ in *; lia | lia].
      - pose proof (afake_lb L LB m c' A' n' HFK Hb) as (Hc' & Hn' & Np' & _ & X1 & X2 & X3 & X4 & pos' & Hp' & HF' & _).
        assert (NEQ : (c', pos') <> (0, pos)).
        { intros E; injection E as -> ->. apply NOTIN. rewrite EFR, <- HF'. rewrite Hn' in Hb.
          replace (fk_fsize 0) with 64 in Hb by reflexivity. exact Hb. }
        pose proof (fk_frames_disjoint L c' pos' 0 pos Hc' Hp' ltac:(unfold FK_NCLS; lia) ltac:(unfold fk_nframes; cbn; lia) NEQ) as DJ.
        rewrite <- HF', <- EFR, <- Hn' in DJ. replace (fk_fsize 0) with 64 in DJ by reflexivity.
        split; [exact X3|]. first [clear -X1 X2 X4 DJ; unfold FAKESZ in *; lia | unfold FAKESZ in *; lia]. }
    assert (CLA : forall a', (ATOP <= a' < 2^47 \/ in_ranges CI a' \/ in_fake LB a') ->
              0 <= a' < 2^47 /\ ~ (F <= a' < F + 64)).
    { intros a' [X1|[(iv & Hiv & Hr)|(c' & FA & fn & Hb & Hr)]];
        [ atop_facts; clear - X1 G3 HFF PB; lia | pose proof (CI_OK iv Hiv); clear - Hr H GL1 HFF PB; lia |].
      destruct (BLK _ Hb) as (Y1 & Y2 & Y3 & Y4). cbn in Y1, Y2, Y3, Y4, Hr. apply ablk_lin in Y1. clear - Y1 Y2 Y3 Y4 Hr ATR. lia. }
    clear R2 R11 R13 R14 R15 R16 R24 R25 R28 REAL DTVP DV DTV1 BD CF VERB T48 T48' HNT HNT' LOG NGC DC1 DC2 GB0 G08 DESC FL0 F24 F56 SH0
          D3 D24 D56 DS2 RR A10.
    assert (HPR : aheap_pres CI LB (bv_unsigned sp) m m').
    { intros a Ha Hc. split; [| intros W0; apply WM; exact W0].
      destruct Hc as [Hs|[(iv & Hiv & Hr)|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
      - apply OUT; clear - Ha Hs SK3 BOT LO GL1 G3 HFF HFLAG PB ATR; lia.
      - pose proof (CI_OK iv Hiv). apply OUT; clear - Ha H Hr SK3 BOT LO GL1 G3 HFF HFLAG PB ATR; lia.
      - destruct (BLK b Hb) as (Y1 & Y2 & Y3 & Y4). unfold ablk, AIMG_HI, KLS in Y1. apply OUT; clear - Ha Y1 Y2 Y3 Y4 Hr SK3 BOT LO GL1 G3 HFF HFLAG PB ATR; lia.
      - destruct (CLA a' Ha') as [A'R NA].
        assert (SHA : shad a' = 2147450880 + a' / 8) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
        rewrite SHA in Ha |- *.
        pose proof G2 as G2b. unfold ablk, AIMG_HI, KLS in G2b.
        apply OUT; clear - Ha A'R NA F64 G2b G3 HFF HFLAG PB LO SK3 BOT ATR; Z.div_mod_to_equations; lia. }
    pose proof (dc_at_any m m' F 24 DJ0 WM ltac:(lia)) as DJ0'.
    pose proof (dc_at_any m m' (F + 32) 24 DJ1 WM ltac:(lia)) as DJ1'.
    destruct (dc_take m' F 24 8 DJ0' ltac:(lia)) as [DW0 DW12]. replace (24 - 8) with 16 in DW12 by reflexivity.
    destruct (c8_of_dc m' F DW0) as [j0 J0]. destruct (c8c8_of_dc m' (F + 8) DW12) as (j1 & j2 & J12).
    destruct DJ1' as [junk1 J1]. change (Z.to_nat 24) with 24%nat in J1.
    assert (LJ : length junk1 = 24%nat) by (destruct J1 as [[[WF _] _] _]; cbn in WF; lia).
    assert (FRM : rw_cells bsegs m' F [C8 j0; C8 j1; C8 j2; CB 32 (le8 sp ++ junk1); C8 (Z_to_bv 64 (fflag L 0 F))]).
    { rewrite EFF.
      apply (proj2 (rw_cells_app bsegs m' F [C8 j0] _)). split; [exact J0|]. cbn [cells_size csize Nat.add].
      apply (proj2 (rw_cells_app bsegs m' (F + Z.of_nat 8) [C8 j1; C8 j2] _)). split; [replace (F + Z.of_nat 8) with (F + 8) by lia; exact J12|].
      cbn [cells_size csize Nat.add].
      apply (proj2 (rw_cells_app bsegs m' (F + Z.of_nat 8 + Z.of_nat 16) [CB 32 (le8 sp ++ junk1)] _)). split.
      - replace (F + Z.of_nat 8 + Z.of_nat 16) with (F + 24) by lia.
        eapply rw_cells_recast; [apply (proj2 (rw_cells_app bsegs m' (F + 24) [C8 sp] [CB 24 junk1])); split; [exact F24'|];
          cbn [cells_size csize Nat.add]; replace (F + 24 + Z.of_nat 8) with (F + 32) by lia; exact J1 | | |].
        + cbn [cells_wf cell_wf]. rewrite length_app, length_le8, LJ. split; [reflexivity| exact I].
        + cbn [cells_bytes cbytes app]. rewrite <- app_assoc. cbn [app]. rewrite !app_nil_r. reflexivity.
        + reflexivity.
      - cbn [cells_size csize Nat.add]. replace (F + Z.of_nat 8 + Z.of_nat 16 + Z.of_nat 32) with (F + 56) by lia. exact F56'. }
    unfold AFake_arep.sm0_postP. exists F. do 14 eexists. exists m', j0, j1, j2, (le8 sp ++ junk1).
    split; [reflexivity|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact HPR|]. split; [exact AHP'|].
    split; [exact F64|]. split; [eapply ablk_sub; [exact G2| clear - HFF PB; lia| clear - HFF PB; lia]|]. split; [atop_facts; clear - G3 HFF PB; lia|].
    split; [exact FRM|]. split; [exact SH'|].
    split; [eapply rng_sub'; [exact A7| clear - GL1 G3 HFF PB; lia]|].
    eapply rng_sub'; [exact A8| rewrite SHL; clear - SB1 SB2 PB; lia].
  -
    assert (LIVE1 : In (FKB 0 (fk_frame L 0 pos1) (fk_fsize 0)) LB).
    { apply (FL 0 pos1 fb1); [unfold FK_NCLS; lia| unfold fk_nframes; cbn; lia| | exact NE1]. rewrite <- EFL1. apply (rw_C1_high m flag1 fb1 FLP1). subst flag1. lia. }
    assert (V1 : 0 < bv_unsigned fb1 < 256).
    { pose proof (bv_unsigned_in_range 8 fb1) as R8. unfold bv_modulus in R8. change (2 ^ Z.of_N 8) with 256 in R8.
      destruct (Z.eq_dec (bv_unsigned fb1) 0) as [Z0|NZ]; [exfalso; apply NE1; apply bv_eq; rewrite Z0; reflexivity | lia]. }
    assert (E8 : Z_to_bv 8 (bv_unsigned fb1) = fb1) by (apply bv_eq; rewrite Z_to_bv_unsigned; apply bv_wrap_small; apply bv_unsigned_in_range).
    assert (FLP1' : rw_cells bsegs m flag1 [C1 (Z_to_bv 8 (bv_unsigned fb1))]) by (rewrite E8; exact FLP1).
    assert (HPOS1 : pos1 = Z.land h 16383) by reflexivity. assert (HFLAG1 : flag1 = (al_fake L) + 4096 + pos1) by reflexivity.
    set (pos := Z.land ((h + 1) mod 18446744073709551616) 16383). set (flag := (al_fake L) + 4096 + pos). set (F := (al_fake L) + 36864 + pos * 64).
    assert (PB : 0 <= pos < 16384).
    { subst pos. change 16383 with (Z.ones 14). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
    assert (EFL : flag = fk_flag L 0 pos) by (subst flag; unfold fk_flag, fk_flags; cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.sub]; lia).
    assert (EFR : F = fk_frame L 0 pos) by (subst F; unfold fk_frame, fk_frames, fk_fsize; cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.add]; lia).
    assert (EFF : fflag L 0 F = flag) by (rewrite EFR, fflag_frame, <- EFL by lia; reflexivity).
    assert (SHF : shad F = 0x7fff8000 + F / 8) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (SHS : shad (al_fake L) = 0x7fff8000 + (al_fake L) / 8 /\ shlen 11571200 = 1446400).
    { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. split; reflexivity. }
    destruct SHS as [SHS SHL]. rewrite SHL in *.
    assert (SHB : shad (al_fake L) + 4608 + 8 * pos = shad F /\ shad F + 8 <= shad (al_fake L) + 1446400 /\ shad F + 8 <= 0x10007fff8000).
    { rewrite SHF, SHS. subst F. clear - G1 GL1 G3 PB ATR. Z.div_mod_to_equations. lia. }
    destruct SHB as (SB1 & SB2 & SB3).
    assert (SHD : shad F + 8 <= al_fake L \/ al_fake L + 11571200 <= shad F).
    { pose proof G2 as G2c. unfold ablk, AIMG_HI, KLS in G2c. rewrite SHF. subst F. clear - G2c G3 PB ATR. lia. }
    pose proof (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) flag 1 DC1 ltac:(lia) ltac:(lia) ltac:(lia)) as D3.
    destruct (c1_of_dc m flag D3) as [fb FL0].
    assert (fb = Z_to_bv 8 0) as ->.
    { destruct (decide (fb = Z_to_bv 8 0)) as [E|NE]; [exact E| exfalso].
      assert (LIVE2 : In (FKB 0 (fk_frame L 0 pos) (fk_fsize 0)) LB).
      { apply (FL 0 pos fb); [unfold FK_NCLS; lia| unfold fk_nframes; cbn; lia| | exact NE]. rewrite <- EFL. apply (rw_C1_high m flag fb FL0). subst flag. lia. }
      pose proof (ATM1 _ _ _ _ LIVE1 LIVE2) as EQF.
      unfold fk_frame, fk_frames, fk_fsize in EQF. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.add] in EQF.
      assert (NEP : pos1 <> pos).
      { subst pos1 pos. change 16383 with (Z.ones 14). rewrite !Z.land_ones by lia. change (2^14) with 16384. change (2^64) with 18446744073709551616. clear - HB. Z.div_mod_to_equations. lia. }
      clear - EQF NEP. lia. }
    assert (FLM : m (wa flag) = Some (Z_to_bv 8 0)) by (apply (rw_C1_high m flag _ FL0); subst flag; lia).
    pose proof (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) F 24 DC1 ltac:(lia) ltac:(lia) ltac:(lia)) as DJ0.
    pose proof (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) (F + 24) 8 DC1 ltac:(lia) ltac:(lia) ltac:(lia)) as D24.
    pose proof (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) (F + 32) 24 DC1 ltac:(lia) ltac:(lia) ltac:(lia)) as DJ1.
    pose proof (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) (F + 56) 8 DC1 ltac:(lia) ltac:(lia) ltac:(lia)) as D56.
    destruct (c8_of_dc m _ D24) as [j24 F24]. destruct (c8_of_dc m _ D56) as [j56 F56].
    pose proof (dc_sub m (shad (al_fake L)) 1446400 (shad F) 8 DC2 ltac:(lia) ltac:(lia) ltac:(lia)) as DS2.
    destruct (c8_of_dc m _ DS2) as [sh0 SH0].
    destruct (c8c8_of_dc m _ T48) as (tb & te & T48').
    assert (HNT' : rw_cells bsegs m (al_fake L) [C8 (Z_to_bv 64 h); C8 h1; C8 h2; CB 64 hs]) by (subst h; rewrite Z_to_bv_bv_unsigned; exact HNT).
    pose proof ARNG as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
    assert (HPOS : pos = Z.land ((h + 1) mod 18446744073709551616) 16383) by reflexivity. assert (HFLAG : flag = (al_fake L) + 4096 + pos) by reflexivity.
    assert (HFF : F = (al_fake L) + 36864 + pos * 64) by reflexivity.
    clearbody h pos flag F.
    eapply evtF_mono.
    { eapply (stack_malloc0L_cspec RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 FR fc m lo (BothRuntimeState_general2And3More.ABase_general.ABase.al_ctx L)
                   (BothRuntimeState_general2And3More.ABase_general.ABase.al_t L) (al_dtls L) 0x65ccf8 (al_fake L) h pos1 flag1 (bv_unsigned fb1) pos flag F j24 j56 sh0 h1 h2 hs);
        try exact MI; try exact ST; try exact TP; try eassumption; try reflexivity; try (unfold AIMG_HI; lia).
      all: try (unfold tlsga_cells; split; [exact REAL|]; split; [exact DESC|]; split; [exact DTVP|]; split; [exact DTV1|];
        split; [exact R2|]; split; [exact CF|]; split; [exact GB0|]; split; [exact VERB|]; split; [exact G08|];
        split; [exact DV|]; split; [exact BD|]; exists tb, te; exact T48').
      all: try (eapply rng_sub'; [exact RSTK| lia]).
      all: try (eapply rng_sub'; [exact A3| lia]). }
    cbv beta. intros ms' PO.
    destruct PO as (y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & m' & -> & MU & WM & MI' & ST' & HNT2 & FLN1 & F24' & F56' & SH').
    unfold sm0_W in MU. rewrite SHF in MU.
    assert (OUT : forall a, 0 <= a < 2^64 ->
              ~ (bv_unsigned sp - 208 <= a < bv_unsigned sp) -> ~ ((al_fake L) <= a < (al_fake L) + 8) -> a <> flag ->
              ~ (F + 24 <= a < F + 32) -> ~ (F + 56 <= a < F + 64) -> ~ (2147450880 + F / 8 <= a < 2147450880 + F / 8 + 8) ->
              m' (wa a) = m (wa a)).
    { intros a Ha N1 N2 N3 N4 N5 N6. apply MU. rewrite wa_unsigned by lia. cbn [outside]. repeat split; lia. }
    assert (F64 : F mod 64 = 0) by (rewrite EFR; apply fk_frame_al64; [exact G1| lia]).
    assert (AR' : AREP AH L st X m').
    { eapply (arep_ext_sm0 L st X m m' (bv_unsigned sp) (al_fake L) flag F ALO AR MU WM); first [reflexivity | lia]. }
    assert (NOTIN : ~ In (FB0 F) LB).
    { intros Hin. destruct (LV 0 F 64 Hin) as (_ & _ & pos' & Hp' & HF' & Hb').
      assert (pos' = pos) as ->.
      { rewrite HFF in HF'. unfold fk_frame, fk_frames, fk_fsize in HF'. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.add] in HF'. unfold fk_nframes in Hp'. cbn in Hp'. clear - HF' Hp' PB. lia. }
      rewrite <- EFL in Hb'. rewrite FLM in Hb'. clear - Hb'. assert (X : Z_to_bv 8 0 = Z_to_bv 8 1) by congruence. apply (f_equal bv_unsigned) in X. vm_compute in X. discriminate. }
    assert (HFK' : AFAKE L (FB0 F :: LB) m').
    { split; [exact G|]. split.
      { unfold afake_cells. split; [xport REAL MU WM|]. split; [xport DTVP MU WM|]. split; [xport DV MU WM|]. split; [xport DTV1 MU WM|].
        split; [xportk BD MU WM ltac:(clear -G5s G6 G9 G3 GL1 BOT LO SPT HFLAG HFF PB SHF SB1 SB3 SHD ATR)|]. split; [xport CF MU WM|]. split; [xport VERB MU WM|]. eapply dc_at_any2; [exact T48| exact WM| clear -G7I; lia]. }
      split; [exists (Z_to_bv 64 (h + 2)), h1, h2, hs; exact HNT2|].
      split; [xportk LOG MU WM ltac:(clear -G3 GL1 BOT LO SPT HFLAG HFF PB SHF SHD ATR)|]. split; [xportk NGC MU WM ltac:(clear -G3 GL1 BOT LO SPT HFLAG HFF PB SHF SHD ATR)|].
      split; [eapply dc_at_any; [exact DC1| exact WM| lia]|].
      split; [eapply dc_at_any; [exact DC2| exact WM| lia]|].
      split.
      - intros c pos' b Hc Hp Hb NZ.
        destruct (Z.eq_dec c 0) as [->|NC]; [destruct (Z.eq_dec pos' pos) as [->|NP]|].
        + left. rewrite <- EFR. unfold fk_fsize. reflexivity.
        + right. pose proof (fk_flags_disjoint L 0 pos' 0 pos Hc Hp Hc ltac:(unfold fk_nframes; cbn; lia) ltac:(congruence)) as NE.
          rewrite <- EFL in NE. pose proof (fk_flag_range L 0 pos' Hc Hp) as FRG.
          rewrite OUT in Hb by (first [clear -FRG NE Hb G1 G3 GL1 GL2 GL3 GL4 BOT LO SPT HFF HFLAG PB SHD SHF ATR; unfold FAKESZ in *; lia | unfold FAKESZ in *; lia]). eapply FL; eauto.
        + right. pose proof (fk_flags_disjoint L c pos' 0 pos Hc Hp ltac:(unfold FK_NCLS; lia) ltac:(unfold fk_nframes; cbn; lia) ltac:(congruence)) as NE.
          rewrite <- EFL in NE. pose proof (fk_flag_range L c pos' Hc Hp) as FRG.
          rewrite OUT in Hb by (first [clear -FRG NE Hb G1 G3 GL1 GL2 GL3 GL4 BOT LO SPT HFF HFLAG PB SHD SHF ATR; unfold FAKESZ in *; lia | unfold FAKESZ in *; lia]). eapply FL; eauto.
      - intros c F' n' [E|Hin].
        + injection E as <- <- <-. split; [unfold FK_NCLS; lia|]. split; [reflexivity|].
          exists pos. split; [unfold fk_nframes; cbn; lia|]. split; [exact EFR|].
          rewrite <- EFL. apply (rw_C1_high m' flag _ FLN1). lia.
        + destruct (LV c F' n' Hin) as (Hc & Hn & pos' & Hp & HF' & B1).
          split; [exact Hc|]. split; [exact Hn|]. exists pos'. split; [exact Hp|]. split; [exact HF'|].
          assert (NE : fk_flag L c pos' <> flag).
          { rewrite EFL. apply (fk_flags_disjoint L c pos' 0 pos Hc Hp ltac:(unfold FK_NCLS; lia) ltac:(unfold fk_nframes; cbn; lia)).
            intros E. injection E as -> ->. apply NOTIN. rewrite EFR, <- HF'. rewrite Hn in Hin. unfold fk_fsize in Hin.
            cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.add] in Hin. exact Hin. }
          pose proof (fk_flag_range L c pos' Hc Hp) as FRG. rewrite OUT by (first [clear -FRG NE G1 G3 GL1 GL2 GL3 GL4 BOT LO SPT HFF HFLAG PB SHD SHF ATR; unfold FAKESZ in *; lia | unfold FAKESZ in *; lia]). exact B1. }
    assert (BL' : ablocks L st X (FB0 F :: LB)).
    { destruct BL as (B1 & B2 & B3 & B4). split; [|split; [|split]].
      - intros p A n [E|Hin]; [discriminate| exact (B1 p A n Hin)].
      - intros c A n [E|Hin]; [| exact (B2 c A n Hin)]. injection E as <- <- <-. unfold FAKESZ in *; lia.
      - cbn. exact B3.
      - constructor; [exact NOTIN| exact B4]. }
    assert (AHP' : AHEAP_P AH L RNG st (FB0 F :: LB) m').
    { split; [exact ALO|]. split; [exact ARNG|]. split; [exists X; split; [exact AR'| exact BL']|]. cbn [AH ah_fake]. exact HFK'. }
    assert (BLK : forall b, In b LB -> ablk (ab_addr b) (ab_addr b + ab_size b) /\ ab_addr b + ab_size b <= ATOP
              /\ (ab_addr b + ab_size b <= al_fake L \/ al_fake L + 36864 <= ab_addr b)
              /\ (ab_addr b + ab_size b <= F \/ F + 64 <= ab_addr b)).
    { intros b Hb. destruct b as [[p|c'] A' n']; cbn.
      - pose proof (HB_FAKE L RNG st LB m p A' n' AHP Hb) as [[Q1 [Q2 [Q3 Q4]]] D]. split; [exact Q1|]. first [clear -Q2 Q3 Q4 D HFF PB G1 G3 GL1 ATR; unfold FAKESZ in *; lia | lia].
      - pose proof (afake_lb L LB m c' A' n' HFK Hb) as (Hc' & Hn' & Np' & _ & X1 & X2 & X3 & X4 & pos' & Hp' & HF' & _).
        assert (NEQ : (c', pos') <> (0, pos)).
        { intros E; injection E as -> ->. apply NOTIN. rewrite EFR, <- HF'. rewrite Hn' in Hb.
          replace (fk_fsize 0) with 64 in Hb by reflexivity. exact Hb. }
        pose proof (fk_frames_disjoint L c' pos' 0 pos Hc' Hp' ltac:(unfold FK_NCLS; lia) ltac:(unfold fk_nframes; cbn; lia) NEQ) as DJ.
        rewrite <- HF', <- EFR, <- Hn' in DJ. replace (fk_fsize 0) with 64 in DJ by reflexivity.
        split; [exact X3|]. first [clear -X1 X2 X4 DJ; unfold FAKESZ in *; lia | unfold FAKESZ in *; lia]. }
    assert (CLA : forall a', (ATOP <= a' < 2^47 \/ in_ranges CI a' \/ in_fake LB a') ->
              0 <= a' < 2^47 /\ ~ (F <= a' < F + 64)).
    { intros a' [X1|[(iv & Hiv & Hr)|(c' & FA & fn & Hb & Hr)]];
        [ atop_facts; clear - X1 G3 HFF PB; lia | pose proof (CI_OK iv Hiv); clear - Hr H GL1 HFF PB; lia |].
      destruct (BLK _ Hb) as (Y1 & Y2 & Y3 & Y4). cbn in Y1, Y2, Y3, Y4, Hr. apply ablk_lin in Y1. clear - Y1 Y2 Y3 Y4 Hr ATR. lia. }
    clear R2 R11 R13 R14 R15 R16 R24 R25 R28 REAL DTVP DV DTV1 BD CF VERB T48 T48' HNT HNT' LOG NGC DC1 DC2 GB0 G08 DESC FL0 F24 F56 SH0
          D3 D24 D56 DS2 RR A10.
    assert (HPR : aheap_pres CI LB (bv_unsigned sp) m m').
    { intros a Ha Hc. split; [| intros W0; apply WM; exact W0].
      destruct Hc as [Hs|[(iv & Hiv & Hr)|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
      - apply OUT; clear - Ha Hs SK3 BOT LO GL1 G3 HFF HFLAG PB ATR; lia.
      - pose proof (CI_OK iv Hiv). apply OUT; clear - Ha H Hr SK3 BOT LO GL1 G3 HFF HFLAG PB ATR; lia.
      - destruct (BLK b Hb) as (Y1 & Y2 & Y3 & Y4). unfold ablk, AIMG_HI, KLS in Y1. apply OUT; clear - Ha Y1 Y2 Y3 Y4 Hr SK3 BOT LO GL1 G3 HFF HFLAG PB ATR; lia.
      - destruct (CLA a' Ha') as [A'R NA].
        assert (SHA : shad a' = 2147450880 + a' / 8) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
        rewrite SHA in Ha |- *.
        pose proof G2 as G2b. unfold ablk, AIMG_HI, KLS in G2b.
        apply OUT; clear - Ha A'R NA F64 G2b G3 HFF HFLAG PB LO SK3 BOT ATR; Z.div_mod_to_equations; lia. }
    pose proof (dc_at_any m m' F 24 DJ0 WM ltac:(lia)) as DJ0'.
    pose proof (dc_at_any m m' (F + 32) 24 DJ1 WM ltac:(lia)) as DJ1'.
    destruct (dc_take m' F 24 8 DJ0' ltac:(lia)) as [DW0 DW12]. replace (24 - 8) with 16 in DW12 by reflexivity.
    destruct (c8_of_dc m' F DW0) as [j0 J0]. destruct (c8c8_of_dc m' (F + 8) DW12) as (j1 & j2 & J12).
    destruct DJ1' as [junk1 J1]. change (Z.to_nat 24) with 24%nat in J1.
    assert (LJ : length junk1 = 24%nat) by (destruct J1 as [[[WF _] _] _]; cbn in WF; lia).
    assert (FRM : rw_cells bsegs m' F [C8 j0; C8 j1; C8 j2; CB 32 (le8 sp ++ junk1); C8 (Z_to_bv 64 (fflag L 0 F))]).
    { rewrite EFF.
      apply (proj2 (rw_cells_app bsegs m' F [C8 j0] _)). split; [exact J0|]. cbn [cells_size csize Nat.add].
      apply (proj2 (rw_cells_app bsegs m' (F + Z.of_nat 8) [C8 j1; C8 j2] _)). split; [replace (F + Z.of_nat 8) with (F + 8) by lia; exact J12|].
      cbn [cells_size csize Nat.add].
      apply (proj2 (rw_cells_app bsegs m' (F + Z.of_nat 8 + Z.of_nat 16) [CB 32 (le8 sp ++ junk1)] _)). split.
      - replace (F + Z.of_nat 8 + Z.of_nat 16) with (F + 24) by lia.
        eapply rw_cells_recast; [apply (proj2 (rw_cells_app bsegs m' (F + 24) [C8 sp] [CB 24 junk1])); split; [exact F24'|];
          cbn [cells_size csize Nat.add]; replace (F + 24 + Z.of_nat 8) with (F + 32) by lia; exact J1 | | |].
        + cbn [cells_wf cell_wf]. rewrite length_app, length_le8, LJ. split; [reflexivity| exact I].
        + cbn [cells_bytes cbytes app]. rewrite <- app_assoc. cbn [app]. rewrite !app_nil_r. reflexivity.
        + reflexivity.
      - cbn [cells_size csize Nat.add]. replace (F + Z.of_nat 8 + Z.of_nat 16 + Z.of_nat 32) with (F + 56) by lia. exact F56'. }
    unfold AFake_arep.sm0_postP. exists F. do 14 eexists. exists m', j0, j1, j2, (le8 sp ++ junk1).
    split; [reflexivity|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact HPR|]. split; [exact AHP'|].
    split; [exact F64|]. split; [eapply ablk_sub; [exact G2| clear - HFF PB; lia| clear - HFF PB; lia]|]. split; [atop_facts; clear - G3 HFF PB; lia|].
    split; [exact FRM|]. split; [exact SH'|].
    split; [eapply rng_sub'; [exact A7| clear - GL1 G3 HFF PB; lia]|].
    eapply rng_sub'; [exact A8| rewrite SHL; clear - SB1 SB2 PB; lia].
Qed.
End S.
End CANSEC1.
End AFake_arep0L.

Module AClient_inst.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP.
Import Prelim StdioAnd5More.Monad STree
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.AsanProgDeps.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.AProto.
Import C8_Iface.AProto.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothRuntimeState.ADepot_iface.
Import AsanW.KitCore.ARep.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState.ARep.
Import BothRuntimeState.ALayout.
Import BothRuntimeState.AHeapP.
Import C8_Iface.AHeapP.
Import C8_Iface.AQConst.
Import BothRuntimeState.ARepQ.
Import C8_Iface.ARepQ.
Import C8_11.ASec.
Import C8_1.F_adepot.
Import ATsafeProgAndAFake_iface.AFake_iface
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AFake_arep
  AFake_arep1AndAClient_inst.AFake_arep0L
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AFake_arep2L
  F_tlsgaAnd5More.ADriver_iface.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AFake_inst.
Import U2IfaceAnd2More.U2BIface.
Import STRW_memsetAndRunDraw.RunDraw.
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
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf_in H.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Notation in_ranges := NodesAAndSysStepF.NodesA.in_ranges.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Section Inst.
  Variable DI : ADepotIface.
  Variables (AQ ASEC : alayout -> astate -> aconc -> amem -> Prop).
  Hypothesis HL : ahole_laws (AH DI AQ ASEC).
  Variable CI : list (Z * Z).
  Hypothesis CI_OK : forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= AIMG_HI.
  Variable AI : AMallocIface.
  Hypothesis E : AHEAP AI = AHEAP_P (AH DI AQ ASEC).
  Hypothesis EC : aci AI = CI.

  Lemma fake_flag_AI : forall L RNG st LB m cls F N,
    AHEAP AI L RNG st LB m -> In (mkABlock (ABFake cls) F N) LB ->
    rw_cells bsegs m (fflag L cls F) [C1 (Z_to_bv 8 1)] /\ rng RNG (fflag L cls F) 1
    /\ ablk (fflag L cls F) (fflag L cls F + 1) /\ fflag L cls F + 1 <= ATOP
    /\ (forall b, In b LB -> fflag L cls F + 1 <= ab_addr b \/ ab_addr b + ab_size b <= fflag L cls F)
    /\ ~ in_ranges (aci AI) (fflag L cls F).
  Proof. intros L RNG st LB m cls F N AHx Hin. rewrite E in AHx. rewrite EC. eapply fake_flag_P; eassumption. Qed.

  Lemma fake_release_AI : forall L RNG st LB m cls F N,
    AHEAP AI L RNG st (mkABlock (ABFake cls) F N :: LB) m ->
    AHEAP AI L RNG st LB (write_to_mem m (wa (fflag L cls F)) [Z_to_bv 8 0]).
  Proof. intros L RNG st LB m cls F N AHx. rewrite E in AHx |- *. eapply fake_release_P; eassumption. Qed.

  Local Ltac sm_close E EC PO :=
    let F := fresh "F" in
    destruct PO as (F & x0 & x1 & x2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & m' & j0 & j1 & j2 & junk & EQ & MI' & ST' & HPR & AH' & REST);
    exists F, x0, x1, x2, y1, y2, y3, y4, y5, y6, y7, x3, x4, x5, x6, m', j0, j1, j2, junk;
    rewrite E, EC; repeat (split; [assumption|]); exact REST.

  Lemma SM0_AI : SM0_stmt AI fflag afake_rng.
  Proof.
    unfold SM0_stmt, sm_stmt. intros until lo. intros AHx NOFK MI ST BOT LO SPT TP RSTK RI RFS.
    rewrite E in AHx. unfold ASM0.
    eapply evtF_mono; [eapply stack_malloc_0_P1; try eassumption; unfold
      AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.U2AIface.SM_STACK,
      AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.AFake_arep.SM_STACK in *; lia|].
    cbv beta. intros ms' PO. unfold sm0_postP in PO. unfold sm_post. sm_close E EC PO.
  Qed.
  Lemma SM2_AI : SM2_stmt AI fflag afake_rng.
  Proof.
    unfold SM2_stmt, sm_stmt. intros until lo. intros AHx NOFK MI ST BOT LO SPT TP RSTK RI RFS.
    rewrite E in AHx. unfold ASM2.
    eapply evtF_mono; [eapply stack_malloc_2_P1; try eassumption; unfold
      AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.U2AIface.SM_STACK,
      AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.AFake_arep.SM_STACK in *; lia|].
    cbv beta. intros ms' PO. unfold sm2_postP in PO. unfold sm_post. sm_close E EC PO.
  Qed.
End Inst.

Section OfFree.
  Hypothesis FREE : afree_stmt aci_I AHEAP_I.
  Notation AIF := (AI_of FREE).
  Local Ltac inst_args := first [exact AH_laws | exact (AI_of_CI_OK FREE) | exact (AI_of_E FREE) | reflexivity].
  Lemma inst_fake_flag : forall L RNG st LB m cls F N,
    AHEAP AIF L RNG st LB m -> In (mkABlock (ABFake cls) F N) LB ->
    rw_cells bsegs m (fflag L cls F) [C1 (Z_to_bv 8 1)] /\ rng RNG (fflag L cls F) 1
    /\ ablk (fflag L cls F) (fflag L cls F + 1) /\ fflag L cls F + 1 <= ATOP
    /\ (forall b, In b LB -> fflag L cls F + 1 <= ab_addr b \/ ab_addr b + ab_size b <= fflag L cls F)
    /\ ~ in_ranges (aci AIF) (fflag L cls F).
  Proof. intros L RNG st LB m cls F N AHx Hin. eapply (fake_flag_AI adepot_iface AQUAR ASEC_of); [inst_args ..| exact AHx| exact Hin]. Qed.
  Lemma inst_fake_release : forall L RNG st LB m cls F N,
    AHEAP AIF L RNG st (mkABlock (ABFake cls) F N :: LB) m ->
    AHEAP AIF L RNG st LB (write_to_mem m (wa (fflag L cls F)) [Z_to_bv 8 0]).
  Proof. intros L RNG st LB m cls F N AHx. eapply (fake_release_AI adepot_iface AQUAR ASEC_of); [inst_args ..| exact AHx]. Qed.
  Lemma inst_SM0 : SM0_stmt AIF fflag afake_rng.
  Proof. eapply (SM0_AI adepot_iface AQUAR ASEC_of); inst_args. Qed.
  Lemma inst_SM2 : SM2_stmt AIF fflag afake_rng.
  Proof. eapply (SM2_AI adepot_iface AQUAR ASEC_of); inst_args. Qed.
  Definition inst_rng_fs_mono := afake_rng_mono.

  Lemma inst_OBC : exists iv, In iv (aci AIF) /\ fst iv <= 0x60c1c0 /\ 0x60c1c0 + 262144 <= snd iv.
  Proof. exists (0x60c1c0, 0x65c1c0). split; [apply AI_of_DRV_CI; unfold drv_img_ranges; cbn; tauto| cbn; lia]. Qed.
  Lemma inst_VCL : exists iv, In iv (aci AIF) /\ fst iv <= 141152 /\ 141160 <= snd iv.
  Proof. exists (0x22760, 0x22780). split; [apply AI_of_DRV_CI; unfold drv_img_ranges; cbn; tauto| cbn; lia]. Qed.
  Lemma inst_TABC1 : exists iv, In iv (aci AIF) /\ fst iv <= 141376 /\ 152288 <= snd iv.
  Proof. exists (0x22840, 0x25300). split; [apply AI_of_DRV_CI; unfold drv_img_ranges; cbn; tauto| cbn; lia]. Qed.
  Lemma inst_TABC2 : exists iv, In iv (aci AIF) /\ fst iv <= 149216 /\ 149568 <= snd iv.
  Proof. exists (0x246e0, 0x24860). split; [apply AI_of_DRV_CI; unfold drv_img_ranges; cbn; tauto| cbn; lia]. Qed.
  Lemma inst_CI_LO : forall iv, In iv (aci AIF) -> 32768 <= fst iv.
  Proof. intros iv Hin. pose proof aci_ok as OK. rewrite Forall_forall in OK. destruct (OK iv Hin) as (LO & _). lia. Qed.
End OfFree.
End CANSEC1.
End AClient_inst.
