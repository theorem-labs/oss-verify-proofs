(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARepInit_B.v, SHA-256
   8d4fbd9d0e34d5c36ee0e443dc348215861e49a89b2e9dc298119cc05065fda4 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AResv.v, SHA-256
   836b24f7427dc6e1b53c2d04260f3f076019db784166815677b4b7333b35423a; 2 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARepInit_BAndAResv.v, SHA-256
   3b9a943b9d9500fcc18889ee13933d88a2de407465f1ff79405c6bed048759a3; with the module paths and addresses of this target.
   *)
(* 2 modules, each named after the file that it was; other files name them ARepInit_BAndAResv.<module>: ARepInit_B,
   AResv. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  MachineSteps_MStateAndPropExec MemAnd3More Cells MachineStepsAndNumberGoals RegsEquivAnd2More Arr InitMem ZifyLit
  Tac MachineSteps_FastStepsAndStepDiet ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree AsanCtrl
  AsanEmbed AsanHandoff.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  HexScanFastAnd2More
  AsanMainEntry MainFactsAsan AsanPlan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase
  ABytes
  ACanary AsanRuntimeState KitCore ARepInit_AAnd2More AsanStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface C7_IfaceHeap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore KitCore_general C8_Iface_general
  C7_IfaceHeap_general2 AsanHandoff_general BothRuntimeState_general2And3More AsanMemset_code_generalAndC8_2_general2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.

Module ARepInit_B.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem Cells.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
Import RegsEquivAnd2More.Frame Arr InitMem.
Import StepFAndExecF.ExecF.
Import STree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl
  AsanEmbed
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanHandoff.
Import AsanMainEntry.MainExport.
Import MainFactsAsan.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import KitCore_general.ABase C7_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABytes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ACanary.
Import AsanRuntimeState.ALayout.
Import AsanRuntimeState.ARep.
Import AsanW.KitCore.ARep.
Import AsanRuntimeState.AHeapP.
Import C7_Iface.AHeapP.
Import C7_Iface.AQConst.
Import AsanRuntimeState.ARepQ.
Import C8_Iface_general.AQConst C7_Iface.ARepQ.

Import C8_Iface_general.ADepot_tabscan C7_IfaceHeap_general2.ARepInit_kit C7_IfaceHeap.ARepInit_kit.
Import ARepInit_AAnd2More.ARepInit_A.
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
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma zscanN_fastE_p04 : forall s fuel base n, zscanN s fuel base n = HexScanFastAnd2More.HexScanFast.gscanN
  (HexScanFastAnd2More.HexScanFast.byte_zero s) fuel base n.
Proof. intros s fuel. induction fuel as [|f IH]; intros base n; cbn [zscanN HexScanFastAnd2More.HexScanFast.gscanN];
  [reflexivity|]. rewrite !IH. reflexivity. Qed.

Section CANSEC1. Context {rc : runConstT}.
Section B.
  Variables (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem).
  Hypothesis HM : Forall (mfact_ok asegs V m) asan_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) asan_pure_facts.
  Let L := mkALayout (LV V) w U.

  Lemma arelro_init : arelro m.
  Proof. intros i Hi. unfold ARELRO_LO, ARELRO_HI in Hi. mimg V m HM 0xcc000 0xd1000 IMG. apply IMG. lia. Qed.

  Lemma flags85_init : rw_cells asegs m 0xd61cd [C1 (Z_to_bv 8 1)].
  Proof.
    mf V m HM (MCell (ZLit 877000) 8 (ZLit 72340172838010881)) F.
    assert (F' : rw_cells asegs m 877000 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1);
                                          C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]) by recast F.
    do 5 apply rw_cells_tl in F'. apply rw_cells_hd in F'. exact F'.
  Qed.

  Lemma cflags34_init : rw_cells asegs m 0x16a4ca [C1 (Z_to_bv 8 1)].
  Proof.
    mf V m HM (MCell (ZLit 1483976) 8 (ZLit 128849084416)) F.
    assert (F' : rw_cells asegs m 1483976 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 30);
                                          C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]) by recast F.
    do 2 apply rw_cells_tl in F'. apply rw_cells_hd in F'. exact F'.
  Qed.

  Theorem arep_rt_init : arep_rt L m.
  Proof.
    unfold arep_rt.
    aimg V m HM 0xd0170 [C8 (Z_to_bv 64 0x168420)] I1.
    aimg V m HM 0xd0180 [C8 (Z_to_bv 64 0x16a4a8); C8 (Z_to_bv 64 0xd6178); C8 (Z_to_bv 64 0xd8978);
                          C8 (Z_to_bv 64 0xd9668); C8 (Z_to_bv 64 0xd9670); C8 (Z_to_bv 64 0xd9660)] I2.
    aimg V m HM 0xd01b0 [C8 (Z_to_bv 64 0xd2048)] I3.
    aimg V m HM 0xd0cf8 [C8 (Z_to_bv 64 0xd9659)] I4.
    aimg V m HM 0xd0de8 [C8 (Z_to_bv 64 0x10)] I5.
    aimg V m HM 0xd2040 [C8 (Z_to_bv 64 0xc64c8); C8 (Z_to_bv 64 0xc68cc)] I6.
    aimg V m HM 0xd9668 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] I7.
    aimg V m HM 0x15abe0 [C1 (Z_to_bv 8 0)] I8.
    aimg V m HM 0x15abe2 [C1 (Z_to_bv 8 0)] I9.
    aimg V m HM 0x16a440 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] I10.
    aimg V m HM 0x65bb48 [C4 (Z_to_bv 64 0)] I11.
    mf V m HM (MCell (ZLit 876856) 8 (ZLit 1099511627776)) F1.
    mf V m HM (MCell (ZLit 876864) 2 (ZLit 16)) F2.
    mf V m HM (MCell (ZLit 876866) 2 (ZLit 2048)) F3.
    mf V m HM (MCell (ZLit 876868) 1 (ZLit 1)) F4.
    mf V m HM (MCell (ZLit 876920) 4 (ZLit 4294967295)) F5.
    mf V m HM (MCell (ZLit 876924) 4 (ZLit 256)) F6.
    mf V m HM (MCell (ZLit 876928) 4 (ZLit 1024)) F7.
    mf V m HM (MCell (ZLit 876932) 4 (ZLit 16)) F8.
    mf V m HM (MCell (ZLit 876936) 4 (ZLit 2048)) F9.
    mf V m HM (MCell (ZLit 876964) 4 (ZLit 4096)) F10.
    mf V m HM (MCell (ZLit 876968) 8 (ZLit 816043786240)) F11.
    assert (F11' : rw_cells asegs m 876968 [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)]) by recast F11.
    mf V m HM (MCell (ZLit 887160) 8 (ZLit 2147450880)) F12.
    mf V m HM (MCell (ZLit 885212) 1 (ZLit 1)) F13.
    mf V m HM (MCell (ZLit 885216) 1 (ZLit 1)) F14.
    mf V m HM (MCell (ZLit 885220) 4 (ZLit 0)) F15.
    mf V m HM (MCell (ZLit 890456) 1 (ZLit 1)) F16.
    mf V m HM (MCell (ZLit 890457) 1 (ZLit 1)) F17.
    mf V m HM (MCell (ZLit 890464) 8 (ZLit 140737488355327)) F18.
    mf V m HM (MCell (ZLit 890492) 4 (ZLit 30)) F19.
    mf V m HM (MCell (ZLit 1420257) 1 (ZLit 1)) F20.
    mf V m HM (MCell (ZLit 1475616) 8 (ZLit 4096)) F21.
    mf V m HM (MCell (ZLit 1483976) 8 (ZLit 128849084416)) F22.
    mf V m HM (MCell (ZLit 1484064) 8 (ZLit 18446744073709551615)) F23.
    mf V m HM (MCell (ZLit 6666976) 8 (ZLit 6803168)) F24.
    mf V m HM (MCell (ZLit 6803168) 8 (ZMul (ZLit 4096) (ZV 228))) F25.
    mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 8)) 4 (ZLit 0)) F26.
    mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 152)) 8 (ZMul (ZLit 4096) (ZV 227))) F27.
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|]. split; [exact I6|].
    split; [apply rw_cells_cons; [exact F1| apply rw_cells_cons; [exact F2| apply rw_cells_cons; [exact F3| exact F4]]]|].
    split; [apply rw_cells_cons; [exact F5| apply rw_cells_cons; [exact F6| apply rw_cells_cons; [exact F7| apply rw_cells_cons; [exact F8| exact F9]]]]|].
    split; [apply rw_cells_cons; [exact F10| exact F11']|].
    split; [exact flags85_init|].
    split; [exact F12|]. split; [exact F13|]. split; [exact F14|]. split; [exact F15|].
    split; [apply rw_cells_cons; [exact F16| exact F17]|].
    split; [apply rw_cells_cons; [exact F18| exact I7]|].
    split; [exact F19|].
    split; [apply rw_cells_cons; [exact I8| apply rw_cells_cons; [exact F20| exact I9]]|].
    split; [exact F21|]. split; [exact I10|]. split; [exact F22|]. split; [exact cflags34_init|]. split; [exact F23|].
    split; [exact F24|]. split; [exact F25|]. split; [exact I11|]. split; [exact F26| exact F27].
  Qed.

  Theorem arep_rt2_init : arep_rt2 m.
  Proof.
    unfold arep_rt2.
    mf V m HM (MCell (ZLit 1484200) 8 (ZLit 16843009)) F1.
    assert (F1' : rw_cells asegs m 1484200 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0);
                                           C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]) by recast F1.
    do 4 apply rw_cells_tl in F1'. apply rw_cells_hd in F1'.
    mf V m HM (MCell (ZLit 1484088) 8 (ZLit 0)) F2.
    aimg V m HM 0xd1f00 [C8 (Z_to_bv 64 0xc63cc)] I1.
    split; [exact F1'|]. split; [exact F2| exact I1].
  Qed.

  Theorem arep_rt3_init : arep_rt3 m.
  Proof.
    unfold arep_rt3.
    aimg V m HM 0xd1f30 [C8 (Z_to_bv 64 0xc5e14); C8 (Z_to_bv 64 0xc2d04)] I1.
    aimg V m HM 0xd1f10 [C8 (Z_to_bv 64 0xcbbcc)] I2.
    aimg V m HM 0xd1f18 [C8 (Z_to_bv 64 0xc2ad0)] I3.
    aimg V m HM 0xd1ff0 [C8 (Z_to_bv 64 0xc6d54)] I4.
    aimg V m HM 0xd1f00 [C8 (Z_to_bv 64 0xc63cc)] I5.
    mf V m HM (MCell (ZLit 1484024) 8 (ZLit 4294967296)) F1.
    mf V m HM (MCell (ZLit 1484192) 8 (ZLit 72340172838076673)) F2.
    mf V m HM (MCell (ZLit 887168) 4 (ZLit 1)) F3.
    mf V m HM (MCell (ZLit 877016) 1 (ZLit 1)) F4.
    mf V m HM (MCell (ZLit 1475608) 4 (ZLit 0)) F5.
    aimg V m HM 0xd0170 [C8 (Z_to_bv 64 0x168420); C8 (Z_to_bv 64 0xd2080)] I6.
    aimg V m HM 0xd2080 [C8 (Z_to_bv 64 0x1a078)] I7.
    mf V m HM (MCell (ZLit 1475616) 8 (ZLit 4096)) F6.
    mf V m HM (MCell (ZLit 1484160) 8 (ZLit 1103823372544)) F7.
    mf V m HM (MCell (ZLit 1484184) 8 (ZLit 72339073309605888)) F8.
    mf V m HM (MCell (ZLit 6798840) 8 (ZLit 4096)) F10.
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|].
    split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|]. split; [exact F5|].
    split; [exact I6|]. split; [exact I7|]. split; [exact F6|]. split; [exact F7|]. split; [exact F8|]. split; [apply premap_canary_any| exact F10].
  Qed.

  Theorem ainstance_init : ainstance L (ST0 V) m.
  Proof.
    unfold ainstance, AINSTANCE.
    mf V m HM (MCell (ZLit 873272) 8 (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208)) (ZMul (ZLit (-4096)) (ZV 209))) (ZLit 65536))) F1.
    mf V m HM (MCell (ZLit 873288) 8 (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208)) (ZMul (ZLit (-4096)) (ZV 209))) (ZLit 137439019008))) F2.
    mf V m HM (MCell (ZLit 873304) 8 (ZLit 4096)) F3.
    mf V m HM (MCell (ZLit 873312) 8 (ZMul (ZLit 4096) (ZV 226))) F4.
    aimg V m HM 0xd5388 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] I5.
    mf V m HM (MCell (ZLit 873920) 1 (ZLit 0)) F6.
    aimg V m HM 0xd56f0 [C1 (Z_to_bv 8 0)] I7.
    mf V m HM (MCell (ZLit 873280) 4 (ZLit 18446744073709551615)) F8.
    assert (F8' : rw_cells asegs m 873280 [C4 (Z_to_bv 64 4294967295)]) by recast F8.
    mf V m HM (MCell (ZLit 873296) 1 (ZLit 0)) F9.
    assert (ESB : al_space_beg L = 4096 * V 208%nat + -4096 * V 209%nat + 65536) by (unfold al_space_beg; cbn [al_V L LV Nat.eqb]; lia).
    split; [rewrite ESB; exact F1|].
    split; [rewrite ESB; unfold K_SPACE_SIZE; replace (4096 * V 208%nat + -4096 * V 209%nat + 65536 + 2 ^ 37)
                                                 with (4096 * V 208%nat + -4096 * V 209%nat + 137439019008) by lia; exact F2|].
    split; [exact F3|]. split; [exact F4|]. split; [exact I5|]. split; [exact F6|]. split; [exact I7|]. split; [exact F8'| exact F9].
  Qed.

  Theorem aquar_glob_const_init : aquar_glob_const m.
  Proof.
    unfold aquar_glob_const, AQ_MAX, AQ_MUTEX.
    mf V m HM (MCell (ZLit 874032) 8 (ZLit 268435456)) F1.
    mf V m HM (MCell (ZLit 874040) 8 (ZLit 241591905)) F2.
    mf V m HM (MCell (ZLit 874048) 8 (ZLit 1048576)) F3.
    mf V m HM (MCell (ZLit 874120) 1 (ZLit 0)) F4.
    mf V m HM (MCell (ZLit 874121) 1 (ZLit 0)) F5.
    aimg V m HM 0xd568a [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] I6.
    split.
    - apply rw_cells_cons; [exact F1|]. apply rw_cells_cons; [exact F2| exact F3].
    - apply rw_cells_cons; [exact F4|]. apply rw_cells_cons; [exact F5| exact I6].
  Qed.

  Theorem aqcache_glob_init : aqcache L m AQ_GCACHE [] [] 0.
  Proof.
    unfold aqcache, AQ_GCACHE. aimg V m HM 0xd5690 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] IG.
    split; [exact IG| exact Logic.I].
  Qed.

  Lemma aia_scan : zscanN Tgt_zlib_uncompress3_fuzzer_asan_seg_bytes_003 64 (Z.to_N (AIA_BASE - SEG3)) (Z.to_N AIA_SIZE) = true.
  Proof. rewrite zscanN_fastE_p04. apply HexScanFastAnd2More.HexScanFast.zscanN_of_I; [vm_cast_no_check (eq_refl true) |
    vm_compute; reflexivity]. Qed.

  Theorem aintal_init : aintal false m.
  Proof.
    unfold aintal, AIA_FLAG.
    aimg V m HM 0x168408 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] I1.
    split; [exact I1|]. split; [| intros; discriminate].
    mimg V m HM 0xd9b80 (0xd9b80 + 0x81030) IMG. mwr V m HM (ZLit 835584) 5962616 W.
    assert (EQN : Z.of_N (Z.to_N AIA_SIZE) = AIA_SIZE) by (apply Z2N.id; unfold AIA_SIZE; lia).
    pose proof (img_zero_stk (Z.to_N (AIA_BASE - SEG3)) (Z.to_N AIA_SIZE) m AIA_BASE aia_scan) as K. rewrite EQN in K.
    apply K.
    - unfold AIA_BASE, SEG3. reflexivity.
    - unfold AIA_BASE, AIA_SIZE. lia.
    - intros i Hi. apply IMG. unfold AIA_BASE, AIA_SIZE in Hi. lia.
    - eapply wr_at_sub; [exact W| unfold AIA_BASE; lia| unfold AIA_BASE; lia| unfold AIA_BASE, AIA_SIZE; lia].
  Qed.
End B.
End CANSEC1.
End ARepInit_B.

Module AResv.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem Cells ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import AsanHandoff_general.AsanHandoff.
Import STree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanHandoff.
Import AsanPlan.
Import AsanMainEntry.MainExport.
Import MainFactsAsan.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import C7_Iface.ABase.
Import BothRuntimeState_general2And3More.ABase_general.ABase KitCore_general.ABase
  AsanStatementsAndWalkKit.AMalloc_iface.

Import C7_IfaceHeap.ARepInit_kit.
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
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AP.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Lemma resv_named : forall V k n kd lo hi,
  In (LMap (ZMul (ZLit 4096) (ZV k)) n kd) asan_ledger ->
  0 <= V k <= 34359738368 -> 0 <= n < 2^62 ->
  4096 * V k <= lo -> hi <= 4096 * V k + n ->
  pcov (resv_of V) lo hi.
Proof.
  intros V k n kd lo hi HIN HV HN LO HI x Hx.
  exists (4096 * V k, 4096 * V k + n). split; [| cbn [fst snd]; lia].
  unfold resv_of, resv_entries. rewrite map_app. apply in_app_iff. left.
  apply in_map_iff. exists (wa (zv V (ZMul (ZLit 4096) (ZV k))), wa n). split.
  - unfold iv_of, wa. cbn [fst snd zv]. rewrite !unsigned_lit by lia. reflexivity.
  - apply in_flat_map. exists (LMap (ZMul (ZLit 4096) (ZV k)) n kd). split; [exact HIN| left; reflexivity].
Qed.

Lemma resv_lit : forall V b n kd lo hi,
  In (LMap (ZLit b) n kd) asan_ledger ->
  0 <= b < 2^62 -> 0 <= n < 2^62 ->
  b <= lo -> hi <= b + n ->
  pcov (resv_of V) lo hi.
Proof.
  intros V b n kd lo hi HIN HB HN LO HI x Hx.
  exists (b, b + n). split; [| cbn [fst snd]; lia].
  unfold resv_of, resv_entries. rewrite map_app. apply in_app_iff. left.
  apply in_map_iff. exists (wa (zv V (ZLit b)), wa n). split.
  - unfold iv_of, wa. cbn [fst snd zv]. rewrite !unsigned_lit by lia. reflexivity.
  - apply in_flat_map. exists (LMap (ZLit b) n kd). split; [exact HIN| left; reflexivity].
Qed.

Lemma resv_img : forall V, pcov (resv_of V) 0x10000 AIMG_HI.
Proof.
  intros V x Hx. unfold AIMG_HI in Hx.
  assert (SEG : forall b n, In (b, n) (map uns2 (segments_reserved asegs)) -> In (b, b + n) (resv_of V)).
  { intros b n Hin. apply in_map_iff in Hin. destruct Hin as ([a m] & E & Hin). unfold uns2 in E. cbn [fst snd] in E. injection E as <- <-.
    unfold resv_of, resv_entries. rewrite map_app. apply in_app_iff. right. apply in_map_iff. exists (a, m). split; [reflexivity| exact Hin]. }
  rewrite reserved_eval in SEG.
  destruct (Z_lt_le_dec x 241664); [| destruct (Z_lt_le_dec x 835584); [| destruct (Z_lt_le_dec x 856064)]].
  - exists (65536, 65536 + 176128). split; [apply SEG; cbn; tauto| cbn [fst snd]; lia].
  - exists (241664, 241664 + 593920). split; [apply SEG; cbn; tauto| cbn [fst snd]; lia].
  - exists (835584, 835584 + 20480). split; [apply SEG; cbn; tauto| cbn [fst snd]; lia].
  - exists (856064, 856064 + 5951488). split; [apply SEG; cbn; tauto| cbn [fst snd]; lia].
Qed.

End CANSEC1.
Import AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.AResv.
Ltac pv := AsanHandoff_general.AResv.pv_with pfact_find.

Section CANSEC2. Context {rc : runConstT}.
Theorem aresv_ok_handoff : forall V (w : bool) (U : list (list Z)),
  Forall (pfact_ok V) asan_pure_facts ->
  aresv_ok (mkALayout (LV V) w U) (resv_of V).
Proof.
  intros V w U PF.
  pv PF 78%nat 1662 34359736304. pv PF 207%nat 1662 34359735410. pv PF 208%nat 4295491576 34326181871.
  pv PF 226%nat 1662 34359734272. pv PF 227%nat 1 34359736319. pv PF 228%nat 1662 34359736304.
  pv PF 245%nat 1 34359736319. pv PF 310%nat 1 34359736319. pv PF 377%nat 1662 34359733495.
  pv PF 453%nat 1662 34359736064. pv PF 454%nat 1662 34359734272. pv PF 471%nat 1 34359736319. pv PF 471%nat 1 34359736319.
  unfold aresv_ok, al_space_beg, al_ptr_array, al_t, al_ctx, al_nodes, al_store, al_fake. cbv [al_V LV Nat.eqb].
  split; [apply resv_img|].
  split.
  {
    intros x Hx.
    destruct (Z_lt_le_dec x 0x8fff7000); [| destruct (Z_lt_le_dec x 0x2008fff7000)].
    - eapply (resv_lit V 2147446784 268435456 KRWLAZY); [inled| lia| lia| | | exact (conj (proj1 Hx) l)]; cbn; lia.
    - eapply (resv_lit V 2415882240 2199023255552 KNONELAZY); [inled| lia| lia| | | exact (conj l l0)]; cbn; lia.
    - eapply (resv_lit V 2201439137792 15392894357504 KRWLAZY); [inled| lia| lia| | | exact (conj l0 (proj2 Hx))]; cbn; lia. }
  split; [eapply (resv_named V 208 137439023104 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 226 8388608 KNONELAZY); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 227 4096 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 228 65536 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 453 1048576 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 454 8388608 KRWLAZY); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 377 11571200 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 310 4096 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 78 65536 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 207 3727360 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 245 4096 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 471 4096 KRW); [inled| lia| lia| lia| cbn; lia]|].
  eapply (resv_named V 471 4096 KRW); [inled| lia| lia| lia| cbn; lia].
Qed.
End CANSEC2.
End AResv.
