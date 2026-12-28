(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a Require sentence that named both kinds is split in two. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AMain_closed.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67 (with the change that the line above names), with these modules of its
   Require lines re-pointed: asan_ubsan_agrees_alloc_forced_only/Spec/AsanHandoffBoth -> ck/PAAsanStart and
   ck/PAAsanStartU; asan_ubsan_agrees_alloc_forced_only/BothMain -> ck/AMainBoth;
   asan_ubsan_agrees_alloc_forced_only/BothW/AResv -> ck/PBResv; asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_A ->
   ck/PBRepInit_A; asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit -> ck/PBRepInit;
   asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_S -> ck/PBRepInit_S;
   asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_glue -> ck/PBRepInit_glue;
   asan_ubsan_agrees_alloc_forced_only/BothW/AMain_asm -> ck/PBMain_asm;
   asan_ubsan_agrees_alloc_forced_only/BothW/AD_handoff -> ck/PBD_handoff;
   asan_ubsan_agrees_alloc_forced_only/BothW/ATsafeMain -> the module PTBsafeMain of ck/C8.v (a Require sentence that
   then names two folders is split by folder); Spec/MallocCtrl required (not imported) after the first ck Require line,
   as the modules it replaces loaded it: it sets Keyed Unification for every file that loads it (Global Set); the
   qualified names ATsafeMain.x made C8.PTBsafeMain.x (7 places: A0, A0_ashc, A0_init); its lines 65-72 (model_ok) left
   out: the module AsanUbsanModelOK of ck/C8.v holds it; the rest word for word; lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that
   clear unused section variables on 6 section lemmas; 1 other Local redefinition, of acc_facts, with the body that a
   release file gives it, but with names in it written with a longer module path in front (for example BND_ok as
   C8_2.I_read.BND_ok); a Require of ck/C8.v, in place of the release text's Requires of ADepot_init, AHarness_closed,
   AInstance, AQConst, ASec, CkB_closed, F_adepot, F_amalloc_arep and Strnlen_proof, which are modules of the merged ck/
   files; 10 Import sentences of modules of the merged ck/ files (for example Import C8_1.ABase), 8 of them between the
   parts of 1 Require sentence of the release text, which is split around them; in 1 sentence besides those 7 places and
   the Local redefinitions, a name written with the merged ck/ file and module that hold it in front
   (CkB_closed.ck_fuzz_B as C8.CkB_closed.ck_fuzz_B). *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AMain_closedI.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67 (with the change that the line above names), with these modules of its
   Require lines re-pointed: asan_ubsan_agrees_alloc_forced_only/BothMain -> ck/AMainBoth;
   asan_ubsan_agrees_alloc_forced_only/BothW/ATsafeMain -> the module PTBsafeMain of ck/C8.v;
   asan_ubsan_agrees_alloc_forced_only/BothW/AMain_asm -> ck/PBMain_asm;
   asan_ubsan_agrees_alloc_forced_only/BothW/AMain_closed -> ck/PBMain_closed (a Require sentence that then names two
   folders is split by folder); Spec/MallocCtrl required (not imported) after the first ck Require line, as the modules
   it replaces loaded it: it sets Keyed Unification for every file that loads it (Global Set); the qualified name
   ATsafeMain.x made C8.PTBsafeMain.x (1 place: A0); its lines 19-26 (both_impl_closed) left out: W6 comes from
   asan_ubsan_walk_of_adrv of the module AsanUbsanModelOK of ck/C8.v; the rest word for word; lia's entry points first
   run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that
   clear unused section variables on 1 section lemma; 1 other Local redefinition, of acc_facts, with the body that a
   release file gives it, but with names in it written with a longer module path in front (for example BND_ok as
   C8_2.I_read.BND_ok); a Require of ck/C8.v, in place of the release text's Requires of AInstance, AInstanceF and
   AInstanceM, which are modules of the merged ck/ files; 3 Import sentences of modules of the merged ck/ files (for
   example Import C8_1.ABase), with 1 Require sentence of the release text split into parts around them. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; 1 comment is reworded in the module PBMain_closed; a new comment
   says what the modules hold; the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PBMain_closed.v,
   sha256 4e49b3d7141c730cc1422742d022a9c2e22871c6cfee0610302ec6643ac86f32;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PBMain_closedI.v,
   sha256 c1312c30e5a92f1619538c7cf6e8bfff226a6e3c36a07bb743ef66165e079978. *)
(* 2 modules, each named after the file that it was; other files name them
   BothHandoff_PBMainClosedAndPBMainClosedI.<module>. What they hold:
   - the hand-over from the start-up to main in the ASan+UBSan build, and the run from there: PBMain_closed,
     PBMain_closedI. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence LinuxProcessSem.BvBase
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Cells MachineStepsAndNumberGoals Frame Arr InitMem ITree Nodes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require ExecF ITreeA
  AsanMachineSteps_MmapAnswers.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require STree AsanCtrl AsanEmbed
  AsanProgDeps ProgA MallocCtrl.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PAAsanStart PAAsanStartU AMainBoth C8 BothHandoff_Allocator
  PBMain_asm BothHandoff_PBDHandoff0.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanMainEntry.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require MainFactsBoth
  MainEntryBoth.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg ABase ABytes
  BothRuntimeState BothStatementsAndWalkKit BothOutputAndExit Strnlen_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require
  BothChecksumStatementsAndImage.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require PImg.

Module PBMain_closed.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr InitMem ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes.
Import ExecF ITreeA AsanMachineSteps_MmapAnswers.ModelX.
Import STree AsanCtrl AsanEmbed AsanProgDeps ProgA. Import PAAsanStart PAAsanStartU.
Import AsanMainEntry.MainExport. Import MainFactsBoth MainEntryBoth.
Import AMainBoth.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_1.ABase.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes
  BothRuntimeState.ALayout BothRuntimeState.ARep.
Import C8_1.ARep.
Import BothRuntimeState.AHeapP.
Import C8_1.AHeapP C8_1.AQConst.
Import BothRuntimeState.ARepQ.
Import C8_1.ARepQ.
Import BothRuntimeState.ADepot_iface BothRuntimeState.ADepot.
Import C8_1.ADepot C8_7.ADepot_init C8_1.F_adepot C8_5.F_amalloc_arep.
Import BothStatementsAndWalkKit.AMalloc_iface BothStatementsAndWalkKit.AHarness_iface BothOutputAndExit.ADriver_iface.
Import C8_3.ADriver_iface C8_2.AF_atexit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Strnlen_iface.
Import C8_7.Strnlen_proof.
Import BothHandoff_Allocator.PBResv.
Import C8_11.ASec C8_11.AInstance.
Import BothHandoff_Allocator.PBRepInit_A BothHandoff_Allocator.PBRepInit BothHandoff_Allocator.PBRepInit_S
  BothHandoff_Allocator.PBRepInit_glue PBMain_asm BothHandoff_PBDHandoff0.PBD_handoff.
Import C8_3.AHarness_closed.
Import C8.PTBsafeMain.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts Bf ::= pose
  proof C8_2.I_read.BND_ok as Bf; unfold C8_2.I_read.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in Bf.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Definition rng_fs0 : alayout -> footprint -> Prop := fun _ _ => True.

Section CANSEC1. Context {rc : runConstT}.
Section Closed.
  Let H : aholes := AH adepot_iface AQUAR ASEC_of AFK0.
  Let HL : ahole_laws H := AH_laws.
  Variable AI : AMallocIface.
  Hypothesis E : AHEAP AI = AHEAP_P H.
  Hypothesis CI_OK : forall iv, In iv (aci AI) -> 0 <= fst iv /\ snd iv <= AIMG_HI.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv (aci AI).

  Lemma UDRV_len : (length UDRV <= 4096)%nat.
  Proof using . ltac2:(PinC.pin_clear []). cbn. lia. Qed.
  Lemma UDRV_traces : Forall (fun u => (length u <= 254)%nat) UDRV.
  Proof using . ltac2:(PinC.pin_clear []). unfold UDRV. repeat constructor. Qed.

  Lemma aheap_init : aheap_init_stmt AI C8.PTBsafeMain.A0.
  Proof using rc AI E. ltac2:(PinC.pin_clear [@rc; @AI; @E; @H]).
    intros en inp w V m ms mo HV HI HM HA. rewrite E. unfold H, AH, LDRV.
    apply (aheapP_at_main C8.PTBsafeMain.A0 C8.PTBsafeMain.A0_init C8.PTBsafeMain.A0_ashc UDRV UDRV_len UDRV_traces
      ASEC_of en inp w V m ms mo HV HI HM HA).
    (* bmain_open has bmain_at's argv-facts conjunct (AS/MainEntryBoth) *)
    pose proof HM as (_ & _ & PIN & HMF & HPF & _ & _ & _ & _ & SH0 & _). apply Forall_app in HMF as [HMF _]. apply Forall_app in HPF as [HPF _].
    assert (HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP).
    { destruct PIN as (_ & _ & _ & USP & _). rewrite USP. exact HA. }
    apply (ASEC_of_init V w UDRV m HMF HPF); first [exact HAT | exact SH0 | unfold AUMAX; cbn; lia].
  Qed.

  Lemma aresv_init : aresv_init_stmt.
  Proof using . ltac2:(PinC.pin_clear []).
    intros en inp w V m ms mo _ _ HM. pose proof HM as (_ & _ & _ & _ & HPF & _). apply Forall_app in HPF as [HPF _].
    apply aresv_ok_handoff. exact HPF.
  Qed.

  Lemma fuzz_oneA : fuzz_oneA_stmt AI rng_fs0.
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]). exact (fuzz_oneA_of_ck C8.CkB_closed.ck_fuzz_B AI rng_fs0). Qed.

  Lemma adrv : adrv_stmt C8.PTBsafeMain.A0.
  Proof using rc AI E CI_OK DRV_CI. ltac2:(PinC.pin_clear [@rc; @AI; @E; @CI_OK; @DRV_CI]).
    exact (adrv_closed AI rng_fs0 C8.PTBsafeMain.A0 C8.PTBsafeMain.A0_init aheap_init aresv_init (fun _ _ _ _ _ => I)
             (fun _ _ _ _ _ => I) DRV_CI (fun iv Hiv => proj1 (CI_OK iv Hiv))
             (dmalloc_of_AI AI) (dfree_of_AI AI) (dfree_null_of_AI AI) fuzz_oneA strnlen_a_proof).
  Qed.
End Closed.
End CANSEC1.
End PBMain_closed.

Module PBMain_closedI.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import AMainBoth.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.PImg.
Import BImg BothStatementsAndWalkKit.AMalloc_iface.
Import C8_1.ABase.
Import BothOutputAndExit.ADriver_iface.
Import C8_3.ADriver_iface C8_2.AF_atexit C8_11.AInstance C8_13.AInstanceM C8_13.AInstanceF.
Import C8.PTBsafeMain.
Import PBMain_asm PBMain_closed.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts Bf ::= pose
  proof C8_2.I_read.BND_ok as Bf; unfold C8_2.I_read.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in Bf.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1. Context {rc : runConstT}.
Theorem adrv_closedI : adrv_stmt C8.PTBsafeMain.A0.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  exact (adrv (AI_of AHI_free) (AI_of_E AHI_free) (AI_of_CI_OK AHI_free) (AI_of_DRV_CI AHI_free)).
Qed.
End CANSEC1.
End PBMain_closedI.
