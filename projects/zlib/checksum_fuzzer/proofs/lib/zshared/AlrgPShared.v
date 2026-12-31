(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: large_spec of F_alarge.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; 35 per-build addresses as section variables with range facts); the
   callee lemmas junk_split, junk_merge, fill_split, c8_of_junk, c8c8_of_junk, junk_of_cells, rw_cells_recast,
   poison_cells_frame, thread_stats_spec, mmapz_spec, rmapd_spec, poison_shadow_spec_k, poison_shadow_spec0_k as
   hypotheses; junk_at .. fill_at, poison_cells, rmap_cells .. rmap_post, mmapz_post, poison_post_k copied over the
   image variable, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_alarge.v (lines
   19-797: its definitions, tactics and lemmas, large_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARep.v (lines 63-66: junk_at, fill_at);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apoison.v (lines 20-28, 30-32:
   poison_cells, poison_cells_frame);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_ammap.v (lines 26-44: rmap_cells,
   rmap_post); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_ammapz.v (lines 27-35,
   37-56, 136-153: mmapz_post, mmapz_spec, rmapd_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apoison0.v (lines 134-141, 143-155,
   161-173: poison_post_k, poison_shadow_spec_k, poison_shadow_spec0_k);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARepKit.v (lines 81-82, 91, 102-103,
   126, 128, 140: junk_split, junk_merge, fill_split, c8_of_junk, c8c8_of_junk, junk_of_cells);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_stdout_write.v (lines 49-51:
   rw_cells_recast); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aalloc3.v (lines
   25-43: thread_stats_spec), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that load the
   ASan image (AsanW/AImg, AsanW/AProto, AsanW/ABase, AsanW/ABytes, AsanW/AKit, AsanW/AKit2, AsanW/AKitQ,
   AsanW/ASecFacts, AsanW/ASecSlog, AsanW/RT_stubs, AsanW/ARep, AsanW/ARepKit, AsanW/F_memset, AsanW/F_apoison,
   AsanW/F_apoison0, AsanW/F_aalloc3, AsanW/F_acache3, AsanW/F_ammap, AsanW/F_ammapz) dropped, so that this file loads
   no image; imported at their places: the modules AImg, AProto, ABase, AKit, AKit2, AKitQ, ASecFacts, ASecSlog, ARep,
   F_acache3, F_ammap, F_ammapz of AsanW/KitCore; AsanW/KitCells (which hold the names this file used from them) and
   Prog/ATypes (which they exported); required there: Prog/AGen, zshared/SymZb (which they loaded, for the same
   effects); the tactics snapshot, xport and carry taken from the module WalkLtac of zshared/KitCore (imported with
   ZAKitQ and ZAKit), which read the image from the goal in place of AsanW/AKit2's ASan image; after the imports, a
   Local redefinition of zify_pre_extra as atop_facts, as the global one of AsanW/AImg (no longer loaded here) did;
   lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia
   likewise; Proof using lines that clear unused section variables on 15 section lemmas; at 31 calls of lia that met
   goals with no variable, zlia (a Local Ltac: the goal is checked closed, then decided by a boolean that the vm
   computes, else lia) in place of lia, so the proofs of large_cells_frame, mtx_to_C4, mtx_of_C4, c8x4_of_junk,
   large_tail_spec and large_spec and the Local Ltac aload changed, and their statements did not; the tactic dlia is
   renamed p4_dlia. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega
   and from asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same
   tactic bodies as before; the redefinition of zify_pre_extra in AsanW/AImg.v is Local now. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* AlrgPShared.v (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypothesis
   holds; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Cells Exec MachineStepsAndNumberGoals Frame Arr Tac ITree Nodes Decode SysStep
  InitMem.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells Exec
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import MM_syscalls StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Import AsanW.KitCore.AImg AsanW.KitCore.AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require AGen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import ATypes.
Import AsanW.KitCore.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import KitCells.
Import AsanW.KitCore.AKit AsanW.KitCore.AKit2 AsanW.KitCore.AKitQ.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AModelFacts
  APrimFacts.
Import AsanW.KitCore.ASecFacts AsanW.KitCore.ASecSlog AsanW.KitCore.ARep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require SymZb.
Import AsanW.KitCore.F_acache3 AsanW.KitCore.F_ammap AsanW.KitCore.F_ammapz.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require KitCore.
Import zshared.KitCore.ZAKitQ zshared.KitCore.ZAKit zshared.KitCore.WalkLtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import SymZh SymAmoOff SymTab SymRet SymAcc SymStore
  SymStore2 SymClr.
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
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Local Ltac zify_pre_extra ::= atop_facts.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac zlia := first [lazymatch goal with |- ?G =>
  AsanTraceLemmasAndSymbolicSteps_DrainSim.StepTac.check_closed_term G end;
  AsanTraceLemmasAndSymbolicSteps_DrainSim.StepTac.vm_refl_bv | lia].
Definition _ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm_items (d_128 d_140 s__ZN11__sanitizer6ReportEPKcz d_168 s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc s__ZN6__asan12PoisonShadowEmmh s__ZN6__asan21GetCurrentThreadStatsEv d_784 d_788 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_816 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv d_836 d_868 d_900 d_932 d_964 d_992 d_996 s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv d_1056 s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc : Z) : list item := [IW 0xfa010113; IW 0x04113c23; IW 0x04813823; IW 0x04913423; IW 0x05213023; IW 0x03313c23; IW 0x03413823;
   IW 0x03513423; IW 0x03613023; IW 0x01713c23; IW 0x01813823; IW 0x01913423; IW 0x00058413; IW 0xfff68c13;
   IW 0x0186f5b3; IW 0x2c059a63; IW 0x00050493; IW 0x00053503; IW 0xfff50593; IW 0x00b575b3; IW 0x2e059063;
   IW 0x00060993; IW 0x00a605b3; IW 0x40a00633; IW 0xfff58593; IW 0x00c5f5b3; IW 0x00d53633; IW 0x40c00633;
   IW 0x00a58533; IW 0x00d67633; IW 0x00c50933; IW 0x03397463; IA 10 d_128; IL (load_word 3 10 10) d_128 4;
   IW 0x00053583; IA 10 d_140; IL (addi_word 10 10) d_140 4; IW 0x00090613; IJ 1 s__ZN11__sanitizer6ReportEPKcz;
   IW 0x00000513; IW 0x23c0006f; IW 0x00068a93; IA 10 d_168; IL (load_word 3 10 10) d_168 4; IW 0x00053583;
   IW 0x00090513; IJ 1 s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc; IW 0x22050063; IW 0x00050a13; IW 0x0004b503;
   IW 0xfff50593; IW 0x0145f5b3; IW 0x26059863; IW 0x01490b33; IW 0x01450533; IW 0x018575b3; IW 0x0015b613;
   IW 0x40ba85b3; IW 0xfff60613; IW 0x00b675b3; IW 0x00a58cb3; IW 0x013c8ab3; IW 0x007c8513; IW 0xff8afb93;
   IW 0xff857513; IW 0x414505b3; IW 0x0fa00613; IW 0x000a0513; IJ 1 s__ZN6__asan12PoisonShadowEmmh; IW 0x417b05b3;
   IW 0x0fa00613; IW 0x000b8513; IJ 1 s__ZN6__asan12PoisonShadowEmmh; IJ 1 s__ZN6__asan21GetCurrentThreadStatsEv;
   IW 0x04853603; IW 0x05053683; IW 0x018cf733; IW 0x00160613; IW 0x012686b3; IW 0x04c53423; IW 0x04d53823;
   IW 0x20071e63; IW 0x000c8513; IW 0x0004b583; IW 0xfff58613; IW 0x01967633; IW 0x22061463; IW 0x254ae263;
   IW 0x275b6063; IW 0x40b50ab3; IW 0x014ab023; IW 0x012ab423; IW 0x013ab823; IW 0x26090663; IW 0x26848593;
   IW 0x0ff00613; IW 0xffc5f693; IW 0x00100713; IW 0x1406a7af; IW 0x00070813; IW 0x0107c833; IW 0x00c87833;
   IW 0x0107c833; IW 0x1906a82f; IW 0xfe0814e3; IW 0x0ff7f613; IW 0x24061c63; IW 0x0384b683; IW 0x0146d593;
   IW 0x26059463; IW 0x00195593; IW 0x55555637; IW 0x33333737; IW 0x0f0f17b7; IW 0x00b965b3; IW 0x5556061b;
   IW 0x3337071b; IW 0xf0f7879b; IW 0x0025d813; IW 0x0105e5b3; IW 0x02061813; IW 0x01060633; IW 0x02071813;
   IW 0x01070733; IW 0x02079813; IW 0x010787b3; IW 0x0045d813; IW 0x0105e5b3; IW 0x0085d813; IW 0x0105e5b3;
   IW 0x0105d813; IW 0x0105e5b3; IW 0x0205d813; IW 0x0105e5b3; IW 0xfff5c593; IW 0x0015d813; IW 0x00c87633;
   IW 0x01010837; IW 0x40c585b3; IW 0x0025d613; IW 0x00e5f5b3; IW 0x00e67633; IW 0x0304b703; IW 0x1018081b;
   IW 0x00c585b3; IW 0x0045d613; IW 0x00c585b3; IW 0x02081613; IW 0x00f5f5b3; IW 0x00c80633; IW 0x02c585b3;
   IW 0x0385d993; IW 0x1ce68c63; IW 0x0084b603; IW 0x03f9c593; IW 0x00dabc23; IW 0x00369713; IW 0x00e60633;
   IW 0x01563023; IW 0x0484b703; IW 0x0584b783; IW 0x00168813; IW 0x0604b603; IW 0x00170713; IW 0x012786b3;
   IW 0x0304bc23; IW 0x04048023; IW 0x04e4b423; IW 0x04d4bc23; IW 0x00c6e463; IW 0x00068613; IW 0x00359593;
   IW 0x00b485b3; IW 0x0685b683; IW 0x00168693; IW 0x06c4b023; IW 0x06d5b423; IW 0x01040593; IW 0x0125b02f;
   IW 0x01840413; IW 0x0124302f; IW 0x0310000f; IW 0x26048423; IW 0x05813083; IW 0x05013403; IW 0x04813483;
   IW 0x04013903; IW 0x03813983; IW 0x03013a03; IW 0x02813a83; IW 0x02013b03; IW 0x01813b83; IW 0x01013c03;
   IW 0x00813c83; IW 0x06010113; IW 0x00008067; IA 10 d_784; IA 11 d_788; IL (addi_word 10 10) d_784 8;
   IL (addi_word 12 11) d_788 8; IW 0x05600593; IW 0x00000693; IW 0x00000713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_816; IL (addi_word 10 10) d_816 4;
   IJ 1 s__ZN11__sanitizer8RawWriteEPKc; IJ 1 s__ZN11__sanitizer3DieEv; IA 10 d_784; IA 11 d_836;
   IL (addi_word 10 10) d_784 8; IL (addi_word 12 11) d_836 8; IW 0x06500593; IW 0x00000693; IW 0x00000713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_784; IA 11 d_868; IL (addi_word 10 10) d_784 8;
   IL (addi_word 12 11) d_868 8; IW 0x06b00593; IW 0x00000693; IW 0x00000713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_784; IA 11 d_900; IL (addi_word 10 10) d_784 8;
   IL (addi_word 12 11) d_900 8; IW 0x06c00593; IW 0x00000693; IW 0x00000713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_784; IA 11 d_932; IL (addi_word 10 10) d_784 8;
   IL (addi_word 12 11) d_932 8; IW 0x06d00593; IW 0x000a8693; IW 0x000a0713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_784; IA 11 d_964; IL (addi_word 10 10) d_784 8;
   IL (addi_word 12 11) d_964 8; IW 0x06e00593; IW 0x000a8693; IW 0x000b0713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_992; IA 11 d_996; IL (addi_word 10 10) d_992 8;
   IL (addi_word 12 11) d_996 8; IW 0x1a800593; IW 0x00000693; IW 0x00000713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IW 0x00050993; IW 0x00058513;
   IJ 1 s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; IW 0x00098513; IW 0x0384b683; IW 0x0146d593; IW 0xda0580e3;
   IA 10 d_784; IA 12 d_1056; IW 0x02a00593; IL (addi_word 10 10) d_784 12; IL (addi_word 12 12) d_1056 12;
   IW 0x00100737; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IW 0x0104b583; IW 0x01048713; IW 0x00369693;
   IW 0x00b685b3; IW 0x00020637; IW 0x00050a13; IW 0x00070513; IW 0x00000693;
   IJ 1 s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc; IW 0x000a0513; IW 0x0304b583; IW 0x0384b683;
   IW 0x00004637; IW 0x00c585b3; IW 0x02b4b823; IW 0xdf1ff06f].
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym2 segs m a bs n Hn Ha Hl.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= transport_chunks_sym2 segs m a bs.
Local Ltac SymAmo.amo_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply rng_sub'; [exact H | lia] end ].
Section ZPORT.
Local Ltac SymClr.zrg_prune ::=
  repeat match goal with
  | H : (65536 <= ?X /\ ?X + 4096 <= 6254592)%Z |- _ =>
      assert_fails (idtac; match goal with
                    | |- context [X] => idtac
                    | H' : context [X] |- _ => assert_fails (constr_eq H' H)
                    end);
      clear H
  end.
Variable segs : list Segment.
Variable za : Z.
Variable d_140 : Z.
Variable s__ZN11__sanitizer6ReportEPKcz : Z.
Variable s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc : Z.
Variable s__ZN6__asan12PoisonShadowEmmh : Z.
Variable s__ZN6__asan21GetCurrentThreadStatsEv : Z.
Variable d_784 : Z.
Variable d_788 : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z.
Variable d_816 : Z.
Variable s__ZN11__sanitizer8RawWriteEPKc : Z.
Variable s__ZN11__sanitizer3DieEv : Z.
Variable d_836 : Z.
Variable d_868 : Z.
Variable d_900 : Z.
Variable d_932 : Z.
Variable d_964 : Z.
Variable d_992 : Z.
Variable d_996 : Z.
Variable s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv : Z.
Variable d_1056 : Z.
Variable s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc : Z.
Variable L_92ab8 : Z.
Variable L_92ebc : Z.
Variable L_99768 : Z.
Variable L_9b5e0 : Z.
Variable AINSTANCE : Z.
Variable L_9f1f8 : Z.
Variable L_a0c00 : Z.
Variable L_a125c : Z.
Variable L_a19f8 : Z.
Variable L_a26e0 : Z.
Variable L_1314a0 : Z.
Variable L_133528 : Z.
Variable ATP88 : Z.
Variable ATSD : Z.
Hypothesis ZCA : code_at segs za (fill za (_ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm_items (L_99768 + 0x58) d_140 s__ZN11__sanitizer6ReportEPKcz (L_99768 + 0x8) s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc s__ZN6__asan12PoisonShadowEmmh s__ZN6__asan21GetCurrentThreadStatsEv d_784 d_788 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_816 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv d_836 d_868 d_900 d_932 d_964 d_992 d_996 s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv d_1056 s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc)).
Hypothesis ZOK : items_okb za 0 (_ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm_items (L_99768 + 0x58) d_140 s__ZN11__sanitizer6ReportEPKcz (L_99768 + 0x8) s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc s__ZN6__asan12PoisonShadowEmmh s__ZN6__asan21GetCurrentThreadStatsEv d_784 d_788 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_816 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv d_836 d_868 d_900 d_932 d_964 d_992 d_996 s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv d_1056 s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc) = true.
Hypothesis ZNR : forall x : word, (bv_unsigned x + 1 <= 0x10000 \/ 0x5f7000 <= bv_unsigned x)%Z -> ro_addr segs x = false.
Hypothesis ZRG_L_92ab8 : (0x10000 <= L_92ab8 /\ L_92ab8 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_92ebc : (0x10000 <= L_92ebc /\ L_92ebc + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_99768 : (0x10000 <= L_99768 /\ L_99768 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_9b5e0 : (0x10000 <= L_9b5e0 /\ L_9b5e0 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_AINSTANCE : (0x10000 <= AINSTANCE /\ AINSTANCE + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_9f1f8 : (0x10000 <= L_9f1f8 /\ L_9f1f8 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_a0c00 : (0x10000 <= L_a0c00 /\ L_a0c00 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_a125c : (0x10000 <= L_a125c /\ L_a125c + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_a19f8 : (0x10000 <= L_a19f8 /\ L_a19f8 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_a26e0 : (0x10000 <= L_a26e0 /\ L_a26e0 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_1314a0 : (0x10000 <= L_1314a0 /\ L_1314a0 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_133528 : (0x10000 <= L_133528 /\ L_133528 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_ATP88 : (0x10000 <= ATP88 /\ ATP88 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_ATSD : (0x10000 <= ATSD /\ ATSD + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZOD_0 : (L_99768 + 0x1000 <= AINSTANCE)%Z.
Hypothesis ZOD_1 : (L_9b5e0 + 0x1000 <= AINSTANCE)%Z.
Hypothesis ZOD_2 : (AINSTANCE + 0x2d0 <= L_a0c00)%Z.
Hypothesis ZOD_3 : (L_a0c00 + 0x0 <= L_a125c)%Z.
Hypothesis ZOD_4 : (L_a0c00 + 0x0 <= L_a19f8)%Z.
Hypothesis ZOD_5 : (L_a0c00 + 0x0 <= L_a26e0)%Z.
Hypothesis ZOD_6 : (L_a0c00 + 0x0 <= L_1314a0)%Z.
Hypothesis ZOD_7 : (L_a0c00 + 0x0 <= L_133528)%Z.
Hypothesis ZOD_8 : (L_a0c00 + 0x0 <= ATP88)%Z.
Hypothesis ZOD_9 : (L_a0c00 + 0x0 <= ATSD)%Z.
Hypothesis ZAL_AINSTANCE : (AINSTANCE mod 8 = 0)%Z.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, d_140, s__ZN11__sanitizer6ReportEPKcz, s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc, s__ZN6__asan12PoisonShadowEmmh, s__ZN6__asan21GetCurrentThreadStatsEv, d_784, d_788, s__ZN11__sanitizer11CheckFailedEPKciS1_yy, d_816, s__ZN11__sanitizer8RawWriteEPKc, s__ZN11__sanitizer3DieEv, d_836, d_868, d_900, d_932, d_964, d_992, d_996, s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv, d_1056, s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc, L_92ab8, L_92ebc, L_99768, L_9b5e0, AINSTANCE, L_9f1f8, L_a0c00, L_a125c, L_a19f8, L_a26e0, L_1314a0, L_133528, ATP88, ATSD, ZCA, ZOK, ZNR, ZRG_L_92ab8, ZRG_L_92ebc, ZRG_L_99768, ZRG_L_9b5e0, ZRG_AINSTANCE, ZRG_L_9f1f8, ZRG_L_a0c00, ZRG_L_a125c, ZRG_L_a19f8, ZRG_L_a26e0, ZRG_L_1314a0, ZRG_L_133528, ZRG_ATP88, ZRG_ATSD, ZOD_0, ZOD_1, ZOD_2, ZOD_3, ZOD_4, ZOD_5, ZOD_6, ZOD_7, ZOD_8, ZOD_9, ZAL_AINSTANCE) as ZU; clear ZU.
Local Ltac zstep ::= pcnorm; first [ sstep8c ZCA ZOK | zswap; sstep8c ZCA ZOK ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm_items : simpl never.
Local Ltac StepF.step ::= pcnorm; first [ sstep8_1 ZCA ZOK | zswap; sstep8_1 ZCA ZOK ].
Local Ltac if_lit ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ assert_fails (idtac; match c with context [?x] => is_var x end);
            let v := eval vm_compute in c in replace c with v by (vm_compute; reflexivity); cbv iota; pcnorm
          | let K := fresh "ZK" in destruct c eqn:K; zify_cond K; try (exfalso; lia); pcnorm ]
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => idtac
  end.
Local Ltac amo_stepA AMO ::= land_align; pcnorm; let HF := fresh "HF" in sfetchq ZCA ZOK HF; first [ sstep_amoadd HF | sstep_lr HF | sstep_sc HF ]; zsimp; pcnorm.
Local Ltac SymAmo.amo_cell segs m s k_ret ::= amo_cell2 segs m s k_ret.
Local Ltac eass_fast :=
  first [ match goal with H : ?T |- ?G => constr_eq T G; exact H end
        | lazymatch goal with
          | |- rw_cells _ ?m ?a _ => match goal with H : rw_cells _ m a _ |- _ => exact H end
          | |- bytes_at _ ?m ?a _ => match goal with H : bytes_at _ m a _ |- _ => exact H end
          | |- u64arr _ ?m ?a _ => match goal with H : u64arr _ m a _ |- _ => exact H end
          | |- u32arr _ ?m ?a _ => match goal with H : u32arr _ m a _ |- _ => exact H end
          | |- stk _ ?m _ _ => match goal with H : stk _ m _ _ |- _ => exact H end
          | |- mem_inv _ ?m => match goal with H : mem_inv _ m |- _ => exact H end
          end
        | eassumption ].
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Lemma outside_In8 : forall (W : list ivl) x lo hi, outside W x -> In (lo, hi) W -> ~ (lo <= x < hi)%Z.
Proof using L_92ab8 L_92ebc L_99768 L_9b5e0 AINSTANCE L_9f1f8 L_a0c00 L_a125c L_a19f8 L_a26e0 L_1314a0 L_133528 ATP88
  ATSD ZRG_L_92ab8 ZRG_L_92ebc ZRG_L_99768 ZRG_L_9b5e0 ZRG_AINSTANCE ZRG_L_9f1f8 ZRG_L_a0c00 ZRG_L_a125c ZRG_L_a19f8
  ZRG_L_a26e0 ZRG_L_1314a0 ZRG_L_133528 ZRG_ATP88 ZRG_ATSD. ltac2:(PinC.pin_clear [@L_92ab8; @L_92ebc; @L_99768;
  @L_9b5e0; @AINSTANCE; @L_9f1f8; @L_a0c00; @L_a125c; @L_a19f8; @L_a26e0; @L_1314a0; @L_133528; @ATP88; @ATSD;
  @ZRG_L_92ab8; @ZRG_L_92ebc; @ZRG_L_99768; @ZRG_L_9b5e0; @ZRG_AINSTANCE; @ZRG_L_9f1f8; @ZRG_L_a0c00; @ZRG_L_a125c;
  @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_1314a0; @ZRG_L_133528; @ZRG_ATP88; @ZRG_ATSD; @lo; @segs; @m; @za; @d_140;
  @s__ZN11__sanitizer6ReportEPKcz; @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv; @d_784; @d_788; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_836; @d_868; @d_900; @d_932; @d_964; @d_992; @d_996;
  @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056; @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc;
  @ZCA; @ZOK; @ZNR; @ZOD_0; @ZOD_1; @ZOD_2; @ZOD_3; @ZOD_4; @ZOD_5; @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @ZAL_AINSTANCE; @v;
  @K]). induction W as [|[a b] W IH]; cbn; intros x lo hi H HI; [tauto|]. destruct HI as [E|HI]; [injection E; intros;
  subst; tauto| apply (IH x); tauto]. Qed.
Local Lemma sub_fp_cover8 : forall W W' : list ivl,
  Forall (fun iv : ivl => (snd iv <= fst iv)%Z \/ Exists (fun jv : ivl => (fst jv <= fst iv /\ snd iv <= snd jv)%Z) W') W -> sub_fp W W'.
Proof using L_92ab8 L_92ebc L_99768 L_9b5e0 AINSTANCE L_9f1f8 L_a0c00 L_a125c L_a19f8 L_a26e0 L_1314a0 L_133528 ATP88
  ATSD ZRG_L_92ab8 ZRG_L_92ebc ZRG_L_99768 ZRG_L_9b5e0 ZRG_AINSTANCE ZRG_L_9f1f8 ZRG_L_a0c00 ZRG_L_a125c ZRG_L_a19f8
  ZRG_L_a26e0 ZRG_L_1314a0 ZRG_L_133528 ZRG_ATP88 ZRG_ATSD. ltac2:(PinC.pin_clear [@L_92ab8; @L_92ebc; @L_99768;
  @L_9b5e0; @AINSTANCE; @L_9f1f8; @L_a0c00; @L_a125c; @L_a19f8; @L_a26e0; @L_1314a0; @L_133528; @ATP88; @ATSD;
  @ZRG_L_92ab8; @ZRG_L_92ebc; @ZRG_L_99768; @ZRG_L_9b5e0; @ZRG_AINSTANCE; @ZRG_L_9f1f8; @ZRG_L_a0c00; @ZRG_L_a125c;
  @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_1314a0; @ZRG_L_133528; @ZRG_ATP88; @ZRG_ATSD; @lo; @segs; @m; @za; @d_140;
  @s__ZN11__sanitizer6ReportEPKcz; @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv; @d_784; @d_788; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_836; @d_868; @d_900; @d_932; @d_964; @d_992; @d_996;
  @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056; @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc;
  @ZCA; @ZOK; @ZNR; @ZOD_0; @ZOD_1; @ZOD_2; @ZOD_3; @ZOD_4; @ZOD_5; @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @ZAL_AINSTANCE; @v;
  @K]).
  intros W W' HF x HO. induction HF as [|[lo hi] W HP HF IH]; cbn; [exact I|]. split; [| exact IH].
  cbn in HP. destruct HP as [HE|HP]; [lia|]. apply Exists_exists in HP. destruct HP as ([lo' hi'] & HI & [H1 H2]). cbn in H1, H2.
  pose proof (outside_In8 _ _ _ _ HO HI). lia.
Qed.
Local Ltac fp_cheap8 := first [ match goal with Hs : bv_unsigned _ = (bv_unsigned _ + _)%Z |- _ => clear -Hs end | clear ]; Stdlib.micromega.Lia.lia.
Local Ltac fp_find8c := first [ apply Exists_cons_hd; cbn [fst snd]; split; fp_cheap8 | apply Exists_cons_tl; fp_find8c ].
Local Ltac fp_find8 := first [ apply Exists_cons_hd; cbn [fst snd]; split; lia | apply Exists_cons_tl; fp_find8 ].
Local Ltac fp_cover8 := apply sub_fp_cover8; repeat (apply Forall_cons; [ cbn [fst snd]; first [left; fp_cheap8 | right; fp_find8c | right; fp_find8] | ]); apply Forall_nil.
Local Ltac transport_after_call segs m m' MU WM ::=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ fp_cover8 | unfold sub_fp; cbn [outside]; first [ match goal with Hs : bv_unsigned _ = bv_unsigned _ + _ |- _ => clear -Hs; intros; lia end | clear; intros; lia | intros; slia ] ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.
Local Ltac p4_dlia := repeat match goal with |- _ /\ _ => split end; first [exact I | lia].
Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.

Local Ltac ub H := let X := fresh "Y" in pose proof H as X; unbox X.
Local Ltac aload ST8 i AEXPR :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let RD := fresh "RD" in
    pose proof (u64arr_read segs mm A ws i (nth (Z.to_nat i) ws w0) (wa AEXPR) ST8
                  ltac:(apply nth_error_nth'; rewrite ?upd_length; lia) ltac:(zlia) ltac:(f_equal; lia)) as RD;
    step; clear RD
  end.
Local Ltac astore ST8 i :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let SOK := fresh "SOK" in
    pose proof (u64arr_store_ok segs mm A ws i (wa (A + 8 * i)) ST8 ltac:(rewrite ?upd_length; lia) eq_refl) as SOK;
    step;
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ (wa ?E) (le8 ?v)) _) =>
      let S2 := fresh "STATS" in
      pose proof (u64arr_write segs mm A ws i v ST8 ltac:(rewrite ?upd_length; lia)) as S2;
      replace (A + 8 * i)%Z with E in S2 by lia;
      clear ST8; store_done; try clear SOK; rename S2 into ST8
    end
  end.

Section CANSEC1. Context {rc : runConstT}.
Definition large_entry := (za + 0x0).
End CANSEC1.
Notation LARGE_STACK := 496 (only parsing).

Section CANSEC2. Context {rc : runConstT}.
Local Lemma ablk_int : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ 6254592 <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof using AINSTANCE ZRG_AINSTANCE rc. ltac2:(PinC.pin_clear [@AINSTANCE; @ZRG_AINSTANCE; @rc; @lo; @segs; @m; @za;
  @d_140; @s__ZN11__sanitizer6ReportEPKcz; @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc;
  @s__ZN6__asan12PoisonShadowEmmh; @s__ZN6__asan21GetCurrentThreadStatsEv; @d_784; @d_788;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv;
  @d_836; @d_868; @d_900; @d_932; @d_964; @d_992; @d_996; @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056;
  @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc; @L_92ab8; @L_92ebc; @L_99768; @L_9b5e0; @L_9f1f8; @L_a0c00;
  @L_a125c; @L_a19f8; @L_a26e0; @L_1314a0; @L_133528; @ATP88; @ATSD; @ZCA; @ZOK; @ZNR; @ZRG_L_92ab8; @ZRG_L_92ebc;
  @ZRG_L_99768; @ZRG_L_9b5e0; @ZRG_L_9f1f8; @ZRG_L_a0c00; @ZRG_L_a125c; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_1314a0;
  @ZRG_L_133528; @ZRG_ATP88; @ZRG_ATSD; @ZOD_0; @ZOD_1; @ZOD_2; @ZOD_3; @ZOD_4; @ZOD_5; @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9;
  @ZAL_AINSTANCE; @v; @K]). intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[?
  ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof using AINSTANCE. ltac2:(PinC.pin_clear [@AINSTANCE; @segs; @m; @za; @d_140; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv; @d_784; @d_788; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_836; @d_868; @d_900; @d_932; @d_964; @d_992; @d_996;
  @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056; @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc;
  @L_92ab8; @L_92ebc; @L_99768; @L_9b5e0; @L_9f1f8; @L_a0c00; @L_a125c; @L_a19f8; @L_a26e0; @L_1314a0; @L_133528;
  @ATP88; @ATSD; @ZCA; @ZOK; @ZNR; @ZRG_L_92ab8; @ZRG_L_92ebc; @ZRG_L_99768; @ZRG_L_9b5e0; @ZRG_AINSTANCE; @ZRG_L_9f1f8;
  @ZRG_L_a0c00; @ZRG_L_a125c; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_1314a0; @ZRG_L_133528; @ZRG_ATP88; @ZRG_ATSD; @ZOD_0;
  @ZOD_1; @ZOD_2; @ZOD_3; @ZOD_4; @ZOD_5; @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @ZAL_AINSTANCE; @v; @K]). intros a n H G1 G2.
  unfold sclr, KLS in H. destruct H; [exists 0 | exists 1]; lia. Qed.
Local Lemma iclr_int : forall a n, iclr a n -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ 4096 <= a /\ a + n <= 65536 + k * 18446744073709551616 /\ 6254592 * k <= a.
Proof using AINSTANCE. ltac2:(PinC.pin_clear [@AINSTANCE; @segs; @m; @za; @d_140; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv; @d_784; @d_788; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_836; @d_868; @d_900; @d_932; @d_964; @d_992; @d_996;
  @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056; @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc;
  @L_92ab8; @L_92ebc; @L_99768; @L_9b5e0; @L_9f1f8; @L_a0c00; @L_a125c; @L_a19f8; @L_a26e0; @L_1314a0; @L_133528;
  @ATP88; @ATSD; @ZCA; @ZOK; @ZNR; @ZRG_L_92ab8; @ZRG_L_92ebc; @ZRG_L_99768; @ZRG_L_9b5e0; @ZRG_AINSTANCE; @ZRG_L_9f1f8;
  @ZRG_L_a0c00; @ZRG_L_a125c; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_1314a0; @ZRG_L_133528; @ZRG_ATP88; @ZRG_ATSD; @ZOD_0;
  @ZOD_1; @ZOD_2; @ZOD_3; @ZOD_4; @ZOD_5; @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @ZAL_AINSTANCE; @v; @K]). intros a n H G2.
  unfold iclr, AIMG_LO, AIMG_HI in H. destruct H as [? [?|?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma ablk_shad_int : forall a ms, ablk a (a + ms) -> a mod 8 = 0 -> 0 <= ms ->
  exists k, 0 <= k <= 1 /\ a + ms <= shad a + k * 18446744073709551616 /\ shad a + ms / 8 + 8 <= a + (1 - k) * 18446744073709551616
            /\ 2148232704 <= shad a /\ shad a + ms / 8 <= 17594333495296.
Proof using AINSTANCE rc. ltac2:(PinC.pin_clear [@AINSTANCE; @rc; @segs; @m; @za; @d_140;
  @s__ZN11__sanitizer6ReportEPKcz; @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv; @d_784; @d_788; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_836; @d_868; @d_900; @d_932; @d_964; @d_992; @d_996;
  @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056; @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc;
  @L_92ab8; @L_92ebc; @L_99768; @L_9b5e0; @L_9f1f8; @L_a0c00; @L_a125c; @L_a19f8; @L_a26e0; @L_1314a0; @L_133528;
  @ATP88; @ATSD; @ZCA; @ZOK; @ZNR; @ZRG_L_92ab8; @ZRG_L_92ebc; @ZRG_L_99768; @ZRG_L_9b5e0; @ZRG_AINSTANCE; @ZRG_L_9f1f8;
  @ZRG_L_a0c00; @ZRG_L_a125c; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_1314a0; @ZRG_L_133528; @ZRG_ATP88; @ZRG_ATSD; @ZOD_0;
  @ZOD_1; @ZOD_2; @ZOD_3; @ZOD_4; @ZOD_5; @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @ZAL_AINSTANCE; @v; @K]).
  intros a ms H A8 M0. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. rewrite !Shadow.shad_div. unfold AsanEmbed.ASHOFF.
  destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; Z.div_mod_to_equations; lia.
Qed.
Definition junk_at (m : amem) (A len : Z) : Prop :=
  exists bs, rw_cells segs m A [CB (Z.to_nat len) bs].
Definition fill_at (m : amem) (A len v : Z) : Prop :=
  rw_cells segs m A [CB (Z.to_nat len) (repeat (Z_to_bv 8 v) (Z.to_nat len))].

Definition poison_cells (m : amem) : Prop :=
     rw_cells segs m (L_99768 + 0x10) [C8 (Z_to_bv 64 L_133528); C8 (Z_to_bv 64 L_9f1f8); C8 (Z_to_bv 64 L_a19f8);
                               C8 (Z_to_bv 64 (L_a26e0 + 0x8)); C8 (Z_to_bv 64 (L_a26e0 + 0x10)); C8 (Z_to_bv 64 L_a26e0)]
  /\ rw_cells segs m (L_99768 + 0x40) [C8 (Z_to_bv 64 (L_9b5e0 + 0x8))]
  /\ rw_cells segs m L_9b5e0 [C8 (Z_to_bv 64 L_92ab8); C8 (Z_to_bv 64 L_92ebc)]
  /\ rw_cells segs m L_a19f8 [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells segs m L_a26e0 [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
  /\ rw_cells segs m L_a125c [C1 (Z_to_bv 8 1)]
  /\ rw_cells segs m (L_133528 + 0x78) [C8 (Z_to_bv 64 18446744073709551615)].

Definition rmap_cells (m : amem) : Prop :=
     rw_cells segs m L_99768 [C8 (Z_to_bv 64 L_1314a0)]
  /\ rw_cells segs m L_1314a0 [C8 (Z_to_bv 64 4096)]
  /\ rw_cells segs m (L_99768 + 0x10) [C8 (Z_to_bv 64 L_133528); C8 (Z_to_bv 64 L_9f1f8); C8 (Z_to_bv 64 L_a19f8);
                               C8 (Z_to_bv 64 (L_a26e0 + 0x8)); C8 (Z_to_bv 64 (L_a26e0 + 0x10)); C8 (Z_to_bv 64 L_a26e0)]
  /\ rw_cells segs m (L_133528 + 0x104) [C1 (Z_to_bv 8 0)]
  /\ rw_cells segs m (L_133528 + 0x90) [C8 (Z_to_bv 64 0)].


Definition rmap_post (RNG : footprint) (sp : word) (addr size lo : Z) (m : amem) (RNG' : footprint) (m' : amem) : Prop :=
     fp_le RNG RNG'
  /\ addr + size <= ATOP
  /\ munch [(bv_unsigned sp - RMAP_STACK, bv_unsigned sp); (addr, addr + size)]%Z m m' /\ wmono segs m m'
  /\ mem_inv segs m'
  /\ stk segs m' lo (bv_unsigned sp)
  /\ rw_cells segs m' addr [CB (Z.to_nat size) (repeat (Z_to_bv 8 0) (Z.to_nat size))]
  /\ rng RNG' addr size /\ rng RNG' (shad addr) (shlen size)
  /\ fp_bw RNG'
  /\ rmap_cells m'.

Definition mmapz_post (RNG : footprint) (sp : word) (a size lo : Z) (m : amem) (RNG' : footprint) (m' : amem) : Prop :=
     fp_le RNG RNG' /\ fp_bw RNG'
  /\ a mod 4096 = 0 /\ 0 < a /\ a + size <= ATOP
  /\ munch [(bv_unsigned sp - MMAPZ_STACK, bv_unsigned sp); (a, a + size)]%Z m m' /\ wmono segs m m'
  /\ mem_inv segs m'
  /\ stk segs m' lo (bv_unsigned sp)
  /\ rw_cells segs m' a [CB (Z.to_nat size) (repeat (Z_to_bv 8 0) (Z.to_nat size))]
  /\ rng RNG' a size /\ rng RNG' (shad a) (shlen size)
  /\ rmap_cells m'.

Definition poison_post_k (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (addr k v lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + k)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (shad addr) [CB (Z.to_nat k) (repeat (Z_to_bv 8 v) (Z.to_nat k))].

Hypothesis ZHB : zhb (zhyp 0 (forall m A a b, junk_at m A (a + b) -> 0 <= a -> 0 <= b ->
  junk_at m A a /\ junk_at m (A + a) b) /\ zhyp 1 (forall m A a b, junk_at m A a -> junk_at m (A + a) b -> 0 <= a -> 0 <= b -> junk_at m A (a + b)) /\ zhyp 2 (forall m A a b v, fill_at m A (a + b) v -> 0 <= a -> 0 <= b ->
  fill_at m A a v /\ fill_at m (A + a) b v) /\ zhyp 3 (forall m A, junk_at m A 8 -> exists w : word, rw_cells segs m A [C8 w]) /\ zhyp 4 (forall m A, junk_at m A 16 -> exists w1 w2 : word, rw_cells segs m A [C8 w1; C8 w2]) /\ zhyp 5 (forall m A cs, rw_cells segs m A cs -> junk_at m A (Z.of_nat (cells_size cs))) /\ zhyp 6 (forall m A cs cs',
  rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> cells_size cs' = cells_size cs ->
  rw_cells segs m A cs') /\ zhyp 7 (forall m m' W,
  poison_cells m -> munch W m m' -> wmono segs m m' ->
  Forall (fun iv => AIMG_HI <= fst iv) W -> poison_cells m') /\ zhyp 8 (forall RNG (ctx t lo : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (ATP88 + 0x58) ->
  rw_cells segs m (L_a125c + 0x4) [C1 (Z_to_bv 8 1)] ->
  rw_cells segs m (L_a125c + 0x8) [C4 (Z_to_bv 64 0)] ->
  rw_cells segs m ATP88 [C8 (Z_to_bv 64 ATSD)] ->
  rw_cells segs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  0 < ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 ->
  evtF segs RNG (fun ms' => exists a1' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (t + 2800)) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan21GetCurrentThreadStatsEv) fc None m (seg_rom segs))) /\ zhyp 9 (forall RNG {R} (K : Z -> itree node (exc R)) (Q : R -> footprint -> machine_state -> Prop)
    (FRESH : Z -> bool)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (size lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - MMAPZ_STACK ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 size -> size mod 4096 = 0 -> 0 < size -> size < 2^40 -> bv_unsigned a1 <> 0 ->
  rmap_cells m ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall a, FRESH a = true -> 0 < a -> a + size <= ATOP -> AIMG_HI <= a /\ (a + size <= bv_unsigned sp - 48 \/ bv_unsigned sp <= a)) ->
  (forall a RNG' ms', FRESH a = false -> 0 < a -> a mod 4096 = 0 -> a + size <= ATOP -> fp_le RNG RNG' ->
      implS segs RNG' (K a) (epostF Q) ms') ->
  (forall a RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      FRESH a = true -> mmapz_post RNG sp a size lo m RNG' m' ->
      implS segs RNG' (K a) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 a) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (ebind (enode (NMmap 0 size 3 34) (adec_mmap ATOP size 3)) K) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc) fc None m (seg_rom segs))) /\ zhyp 10 (forall RNG {R} (K : Z -> itree node (exc R)) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RMAP_STACK ->
  mem_inv segs m ->
  a1 = Z_to_bv 64 addr -> a2 = Z_to_bv 64 size -> a3 = Z_to_bv 64 0 ->
  addr mod 4096 = 0 -> size mod 4096 = 0 -> 0 < size -> AIMG_HI <= addr -> addr + size < 2^63 ->
  rmap_cells m ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall a RNG' ms', a <> addr -> 0 < a -> a + size <= ATOP -> implS segs RNG' (K a) (epostF Q) ms') ->
  (forall RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      rmap_post RNG sp addr size lo m RNG' m' ->
      implS segs RNG' (K addr) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 addr) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (ebind (enode (NMmap addr size 3 50) (adec_mmap ATOP size 3)) K) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc) fc None m (seg_rom segs))) /\ zhyp 11 (forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size k v lo : Z) (junk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) -> shlen size = k ->
  rw_cells segs m (shad addr) [CB (Z.to_nat k) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) k ->
  evtF segs RNG (poison_post_k ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr k v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom segs))) /\ zhyp 12 (forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size k v lo : Z) (junk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 <= size -> ablk (addr - 8) (addr + size) -> addr + size < 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) -> shlen size = k ->
  rw_cells segs m (shad addr) [CB (Z.to_nat k) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) k ->
  evtF segs RNG (poison_post_k ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr k v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom segs)))).
Definition ZH_junk_split : forall m A a b, junk_at m A (a + b) -> 0 <= a -> 0 <= b ->
  junk_at m A a /\ junk_at m (A + a) b := proj1 (ZHB).
Definition ZH_junk_merge : forall m A a b, junk_at m A a -> junk_at m (A + a) b -> 0 <= a -> 0 <= b -> junk_at m A (a + b) := proj1 (proj2 (ZHB)).
Definition ZH_fill_split : forall m A a b v, fill_at m A (a + b) v -> 0 <= a -> 0 <= b ->
  fill_at m A a v /\ fill_at m (A + a) b v := proj1 (proj2 (proj2 (ZHB))).
Definition ZH_c8_of_junk : forall m A, junk_at m A 8 -> exists w : word, rw_cells segs m A [C8 w] := proj1 (proj2 (proj2 (proj2 (ZHB)))).
Definition ZH_c8c8_of_junk : forall m A, junk_at m A 16 -> exists w1 w2 : word, rw_cells segs m A [C8 w1; C8 w2] := proj1 (proj2 (proj2 (proj2 (proj2 (ZHB))))).
Definition ZH_junk_of_cells : forall m A cs, rw_cells segs m A cs -> junk_at m A (Z.of_nat (cells_size cs)) := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (ZHB)))))).
Definition ZH_rw_cells_recast : forall m A cs cs',
  rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> cells_size cs' = cells_size cs ->
  rw_cells segs m A cs' := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ZHB))))))).
Definition ZH_poison_cells_frame : forall m m' W,
  poison_cells m -> munch W m m' -> wmono segs m m' ->
  Forall (fun iv => AIMG_HI <= fst iv) W -> poison_cells m' := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ZHB)))))))).
Definition ZH_thread_stats_spec : forall RNG (ctx t lo : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (ATP88 + 0x58) ->
  rw_cells segs m (L_a125c + 0x4) [C1 (Z_to_bv 8 1)] ->
  rw_cells segs m (L_a125c + 0x8) [C4 (Z_to_bv 64 0)] ->
  rw_cells segs m ATP88 [C8 (Z_to_bv 64 ATSD)] ->
  rw_cells segs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  0 < ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 ->
  evtF segs RNG (fun ms' => exists a1' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (t + 2800)) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan21GetCurrentThreadStatsEv) fc None m (seg_rom segs)) := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ZHB))))))))).
Definition ZH_mmapz_spec : forall RNG {R} (K : Z -> itree node (exc R)) (Q : R -> footprint -> machine_state -> Prop)
    (FRESH : Z -> bool)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (size lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - MMAPZ_STACK ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 size -> size mod 4096 = 0 -> 0 < size -> size < 2^40 -> bv_unsigned a1 <> 0 ->
  rmap_cells m ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall a, FRESH a = true -> 0 < a -> a + size <= ATOP -> AIMG_HI <= a /\ (a + size <= bv_unsigned sp - 48 \/ bv_unsigned sp <= a)) ->
  (forall a RNG' ms', FRESH a = false -> 0 < a -> a mod 4096 = 0 -> a + size <= ATOP -> fp_le RNG RNG' ->
      implS segs RNG' (K a) (epostF Q) ms') ->
  (forall a RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      FRESH a = true -> mmapz_post RNG sp a size lo m RNG' m' ->
      implS segs RNG' (K a) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 a) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (ebind (enode (NMmap 0 size 3 34) (adec_mmap ATOP size 3)) K) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc) fc None m (seg_rom segs)) := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ZHB)))))))))).
Definition ZH_rmapd_spec : forall RNG {R} (K : Z -> itree node (exc R)) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RMAP_STACK ->
  mem_inv segs m ->
  a1 = Z_to_bv 64 addr -> a2 = Z_to_bv 64 size -> a3 = Z_to_bv 64 0 ->
  addr mod 4096 = 0 -> size mod 4096 = 0 -> 0 < size -> AIMG_HI <= addr -> addr + size < 2^63 ->
  rmap_cells m ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall a RNG' ms', a <> addr -> 0 < a -> a + size <= ATOP -> implS segs RNG' (K a) (epostF Q) ms') ->
  (forall RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      rmap_post RNG sp addr size lo m RNG' m' ->
      implS segs RNG' (K addr) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 addr) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (ebind (enode (NMmap addr size 3 50) (adec_mmap ATOP size 3)) K) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc) fc None m (seg_rom segs)) := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ZHB))))))))))).
Definition ZH_poison_shadow_spec_k : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size k v lo : Z) (junk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) -> shlen size = k ->
  rw_cells segs m (shad addr) [CB (Z.to_nat k) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) k ->
  evtF segs RNG (poison_post_k ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr k v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom segs)) := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ZHB)))))))))))).
Definition ZH_poison_shadow_spec0_k : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size k v lo : Z) (junk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 <= size -> ablk (addr - 8) (addr + size) -> addr + size < 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) -> shlen size = k ->
  rw_cells segs m (shad addr) [CB (Z.to_nat k) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) k ->
  evtF segs RNG (poison_post_k ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr k v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom segs)) := proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ZHB)))))))))))).
Definition large_cells (ctx t PA : Z) (m : amem) : Prop :=
     rmap_cells m /\ poison_cells m
  /\ rw_cells segs m (L_99768 + 0x8) [C8 (Z_to_bv 64 (L_9b5e0 + 0x40))] /\ rw_cells segs m (L_9b5e0 + 0x40) [C8 (Z_to_bv 64 0x191bf)]
  /\ rw_cells segs m (L_a125c + 0x4) [C1 (Z_to_bv 8 1)] /\ rw_cells segs m (L_a125c + 0x8) [C4 (Z_to_bv 64 0)]
  /\ rw_cells segs m ATP88 [C8 (Z_to_bv 64 ATSD)] /\ rw_cells segs m ATSD [C8 (Z_to_bv 64 ctx)]
  /\ rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)]
  /\ rw_cells segs m (AINSTANCE + 0x40) [C8 (Z_to_bv 64 4096); C8 (Z_to_bv 64 PA); C8 (Z_to_bv 64 PA)].

Lemma large_cells_frame : forall ctx t PA m m' W, large_cells ctx t PA m -> munch W m m' -> wmono segs m m' ->
  AIMG_HI <= ctx ->
  Forall (fun iv => ((snd iv <= AIMG_LO \/ AIMG_HI <= fst iv) /\ (snd iv <= ctx + 152 \/ ctx + 160 <= fst iv))
                    \/ ((AINSTANCE + 0x58) <= fst iv /\ snd iv <= L_a0c00)) W -> large_cells ctx t PA m'.
Proof using segs L_92ab8 L_92ebc L_99768 L_9b5e0 AINSTANCE L_9f1f8 L_a0c00 L_a125c L_a19f8 L_a26e0 L_1314a0 L_133528
  ATP88 ATSD ZRG_L_92ab8 ZRG_L_92ebc ZRG_L_99768 ZRG_L_9b5e0 ZRG_AINSTANCE ZRG_L_9f1f8 ZRG_L_a0c00 ZRG_L_a125c
  ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_1314a0 ZRG_L_133528 ZRG_ATP88 ZRG_ATSD ZOD_0 ZOD_1 ZOD_3 ZOD_4 ZOD_5 ZOD_6 ZOD_7 ZOD_8
  ZOD_9 rc. ltac2:(PinC.pin_clear [@segs; @L_92ab8; @L_92ebc; @L_99768; @L_9b5e0; @AINSTANCE; @L_9f1f8; @L_a0c00;
  @L_a125c; @L_a19f8; @L_a26e0; @L_1314a0; @L_133528; @ATP88; @ATSD; @ZRG_L_92ab8; @ZRG_L_92ebc; @ZRG_L_99768;
  @ZRG_L_9b5e0; @ZRG_AINSTANCE; @ZRG_L_9f1f8; @ZRG_L_a0c00; @ZRG_L_a125c; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_1314a0;
  @ZRG_L_133528; @ZRG_ATP88; @ZRG_ATSD; @ZOD_0; @ZOD_1; @ZOD_3; @ZOD_4; @ZOD_5; @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @rc;
  @ctx; @t; @m; @k; @lo; @za; @d_140; @s__ZN11__sanitizer6ReportEPKcz; @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc;
  @s__ZN6__asan12PoisonShadowEmmh; @s__ZN6__asan21GetCurrentThreadStatsEv; @d_784; @d_788;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv;
  @d_836; @d_868; @d_900; @d_932; @d_964; @d_992; @d_996; @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056;
  @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc; @ZCA; @ZOK; @ZNR; @ZOD_2; @ZAL_AINSTANCE; @v; @K]).
  intros ctx t PA m m' W LC MU WM CX HW.
  destruct LC as ((Q1 & Q2 & Q3 & Q4 & Q5) & (P1 & P2 & P3 & P4 & P5 & P6 & P7) & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10).
  unfold AIMG_HI, AIMG_LO in *.
  assert (D : forall A k, 0 <= k -> ((0x10000 <= A /\ A + k <= (AINSTANCE + 0x58)) \/ (L_a0c00 <= A /\ A + k <= 0x5f7000) \/ (A = ctx + 152 /\ k = 8)) -> disjoint_from W A k).
  { zrg_clear ltac:(clear -HW CX). intros A k Hk HA. induction W as [|[lo hi] W IH]; cbn; [exact I|]. inversion HW; subst. cbn in *. split; [lia| apply IH; assumption]. }
  unfold large_cells, rmap_cells, poison_cells. repeat lazymatch goal with |- _ /\ _ => split end;
    (eapply rw_cells_transport; [eass_fast | exact MU | exact WM | idtac; cbn; apply D; zlia]).
Qed.

Lemma zeros32_hdr : forall m A, fill_at m A 32 0 ->
  rw_cells segs m A [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)].
Proof using segs s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc s__ZN6__asan12PoisonShadowEmmh
  s__ZN6__asan21GetCurrentThreadStatsEv s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc L_92ab8 L_92ebc L_99768
  L_9b5e0 AINSTANCE L_9f1f8 L_a0c00 L_a125c L_a19f8 L_a26e0 L_1314a0 L_133528 ATP88 ATSD ZRG_L_92ab8 ZRG_L_92ebc
  ZRG_L_99768 ZRG_L_9b5e0 ZRG_AINSTANCE ZRG_L_9f1f8 ZRG_L_a0c00 ZRG_L_a125c ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_1314a0
  ZRG_L_133528 ZRG_ATP88 ZRG_ATSD rc ZHB. ltac2:(PinC.pin_clear [@segs; @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc;
  @s__ZN6__asan12PoisonShadowEmmh; @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc; @L_92ab8; @L_92ebc; @L_99768; @L_9b5e0; @AINSTANCE;
  @L_9f1f8; @L_a0c00; @L_a125c; @L_a19f8; @L_a26e0; @L_1314a0; @L_133528; @ATP88; @ATSD; @ZRG_L_92ab8; @ZRG_L_92ebc;
  @ZRG_L_99768; @ZRG_L_9b5e0; @ZRG_AINSTANCE; @ZRG_L_9f1f8; @ZRG_L_a0c00; @ZRG_L_a125c; @ZRG_L_a19f8; @ZRG_L_a26e0;
  @ZRG_L_1314a0; @ZRG_L_133528; @ZRG_ATP88; @ZRG_ATSD; @rc; @ZHB; @m; @za; @d_140; @s__ZN11__sanitizer6ReportEPKcz;
  @d_784; @d_788; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816; @s__ZN11__sanitizer8RawWriteEPKc;
  @s__ZN11__sanitizer3DieEv; @d_836; @d_868; @d_900; @d_932; @d_964; @d_992; @d_996;
  @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056; @ZCA; @ZOK; @ZNR; @ZOD_0; @ZOD_1; @ZOD_2; @ZOD_3; @ZOD_4;
  @ZOD_5; @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @ZAL_AINSTANCE; @v; @K]). intros m A H. eapply ZH_rw_cells_recast; [exact H |
  cbn; tauto | vm_compute; reflexivity | reflexivity]. Qed.

Lemma mtx_to_C4 : forall m (b : Z), 0 <= b < 256 ->
  rw_cells segs m (AINSTANCE + 0x2a8) [C1 (Z_to_bv 8 b); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  rw_cells segs m (AINSTANCE + 0x2a8) [C4 (Z_to_bv 64 b)].
Proof using segs s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc s__ZN6__asan12PoisonShadowEmmh
  s__ZN6__asan21GetCurrentThreadStatsEv s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc L_92ab8 L_92ebc L_99768
  L_9b5e0 AINSTANCE L_9f1f8 L_a0c00 L_a125c L_a19f8 L_a26e0 L_1314a0 L_133528 ATP88 ATSD ZRG_L_92ab8 ZRG_L_92ebc
  ZRG_L_99768 ZRG_L_9b5e0 ZRG_AINSTANCE ZRG_L_9f1f8 ZRG_L_a0c00 ZRG_L_a125c ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_1314a0
  ZRG_L_133528 ZRG_ATP88 ZRG_ATSD rc ZHB. ltac2:(PinC.pin_clear [@segs; @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc;
  @s__ZN6__asan12PoisonShadowEmmh; @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc; @L_92ab8; @L_92ebc; @L_99768; @L_9b5e0; @AINSTANCE;
  @L_9f1f8; @L_a0c00; @L_a125c; @L_a19f8; @L_a26e0; @L_1314a0; @L_133528; @ATP88; @ATSD; @ZRG_L_92ab8; @ZRG_L_92ebc;
  @ZRG_L_99768; @ZRG_L_9b5e0; @ZRG_AINSTANCE; @ZRG_L_9f1f8; @ZRG_L_a0c00; @ZRG_L_a125c; @ZRG_L_a19f8; @ZRG_L_a26e0;
  @ZRG_L_1314a0; @ZRG_L_133528; @ZRG_ATP88; @ZRG_ATSD; @rc; @ZHB; @m; @za; @d_140; @s__ZN11__sanitizer6ReportEPKcz;
  @d_784; @d_788; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816; @s__ZN11__sanitizer8RawWriteEPKc;
  @s__ZN11__sanitizer3DieEv; @d_836; @d_868; @d_900; @d_932; @d_964; @d_992; @d_996;
  @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056; @ZCA; @ZOK; @ZNR; @ZOD_0; @ZOD_1; @ZOD_2; @ZOD_3; @ZOD_4;
  @ZOD_5; @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @ZAL_AINSTANCE; @v; @K]).
  intros m b Hb H. eapply ZH_rw_cells_recast; [exact H | cbn; tauto | | reflexivity].
  cbn [cells_bytes cbytes app]. replace b with (b + 256 * 0) at 1 by lia. rewrite (le4_two_bytes b 0) by zlia.
    reflexivity.
Qed.
Lemma mtx_of_C4 : forall m (b : Z), 0 <= b < 256 ->
  rw_cells segs m (AINSTANCE + 0x2a8) [C4 (Z_to_bv 64 b)] ->
  rw_cells segs m (AINSTANCE + 0x2a8) [C1 (Z_to_bv 8 b); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)].
Proof using segs s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc s__ZN6__asan12PoisonShadowEmmh
  s__ZN6__asan21GetCurrentThreadStatsEv s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc L_92ab8 L_92ebc L_99768
  L_9b5e0 AINSTANCE L_9f1f8 L_a0c00 L_a125c L_a19f8 L_a26e0 L_1314a0 L_133528 ATP88 ATSD ZRG_L_92ab8 ZRG_L_92ebc
  ZRG_L_99768 ZRG_L_9b5e0 ZRG_AINSTANCE ZRG_L_9f1f8 ZRG_L_a0c00 ZRG_L_a125c ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_1314a0
  ZRG_L_133528 ZRG_ATP88 ZRG_ATSD rc ZHB. ltac2:(PinC.pin_clear [@segs; @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc;
  @s__ZN6__asan12PoisonShadowEmmh; @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc; @L_92ab8; @L_92ebc; @L_99768; @L_9b5e0; @AINSTANCE;
  @L_9f1f8; @L_a0c00; @L_a125c; @L_a19f8; @L_a26e0; @L_1314a0; @L_133528; @ATP88; @ATSD; @ZRG_L_92ab8; @ZRG_L_92ebc;
  @ZRG_L_99768; @ZRG_L_9b5e0; @ZRG_AINSTANCE; @ZRG_L_9f1f8; @ZRG_L_a0c00; @ZRG_L_a125c; @ZRG_L_a19f8; @ZRG_L_a26e0;
  @ZRG_L_1314a0; @ZRG_L_133528; @ZRG_ATP88; @ZRG_ATSD; @rc; @ZHB; @m; @za; @d_140; @s__ZN11__sanitizer6ReportEPKcz;
  @d_784; @d_788; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816; @s__ZN11__sanitizer8RawWriteEPKc;
  @s__ZN11__sanitizer3DieEv; @d_836; @d_868; @d_900; @d_932; @d_964; @d_992; @d_996;
  @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056; @ZCA; @ZOK; @ZNR; @ZOD_0; @ZOD_1; @ZOD_2; @ZOD_3; @ZOD_4;
  @ZOD_5; @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @ZAL_AINSTANCE; @v; @K]).
  intros m b Hb H. eapply ZH_rw_cells_recast; [exact H | cbn; tauto | | reflexivity].
  cbn [cells_bytes cbytes app]. replace b with (b + 256 * 0) at 2 by lia. rewrite (le4_two_bytes b 0) by zlia.
    reflexivity.
Qed.

Definition large_post (RNG : footprint) (sp : word) (a n ctx t PA nres nsec nres' lo : Z) (m : amem)
    (RNG' : footprint) (m' : amem) : Prop :=
  let size := needed_size n in let ms := sec_map_size n in let res := a + 4096 in let ue := res + size in
     fp_le RNG RNG' /\ fp_bw RNG'
  /\ a mod 4096 = 0 /\ ablk a (a + ms) /\ a + ms <= ATOP
  /\ munch [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp); (a, a + ms); (shad a, shad a + ms / 8);
            (AINSTANCE + 112, AINSTANCE + 720); (t + 2800, t + 3168);
            (PA + 8 * nsec, PA + 8 * nsec + 8); (PA + 8 * nres, PA + 8 * nres')]%Z m m'
  /\ wmono segs m m' /\ mem_inv segs m' /\ stk segs m' lo (bv_unsigned sp)
  /\ rw_cells segs m' a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 nsec);
                          CB (Z.to_nat (4096 - 32)) (repeat (Z_to_bv 8 0) (Z.to_nat (4096 - 32)))]
  /\ rw_cells segs m' res [CB (Z.to_nat (ms - 4096)) (repeat (Z_to_bv 8 0) (Z.to_nat (ms - 4096)))]
  /\ fill_at m' (shad a) 512 0xfa
  /\ fill_at m' (shad a + 512) (size / 8) 0
  /\ fill_at m' (shad a + 512 + size / 8) (ms / 8 - 512 - size / 8) 0xfa
  /\ rng RNG' a ms /\ rng RNG' (shad a) (ms / 8)
  /\ rw_cells segs m' (AINSTANCE + 0x70) [C8 (Z_to_bv 64 nres'); C8 (Z_to_bv 64 (nsec + 1))]
  /\ rw_cells segs m' (AINSTANCE + 0x80) [C1 (Z_to_bv 8 0)]
  /\ junk_at m' (AINSTANCE + 0x88) 32 /\ junk_at m' (AINSTANCE + 0xa8) 512
  /\ rw_cells segs m' (AINSTANCE + 0x2a8) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
  /\ junk_at m' (AINSTANCE + 0x2c0) 16
  /\ (exists sj', u64arr segs m' (t + 2800) sj' /\ length sj' = 46%nat)
  /\ rw_cells segs m' (PA + 8 * nsec) [C8 (Z_to_bv 64 a)]
  /\ ((nsec <> nres /\ nres' = nres)
      \/ (nsec = nres /\ nres' = nres + 16384
          /\ rw_cells segs m' (PA + 8 * nres + 8) [CB (Z.to_nat (131072 - 8)) (repeat (Z_to_bv 8 0) (Z.to_nat (131072 - 8)))]
          /\ rng RNG' (PA + 8 * nres) 131072))
  /\ nres' <= 1048576
  /\ large_cells ctx t PA m'.

Lemma c8x4_of_junk : forall m A, junk_at m A 32 -> exists w1 w2 w3 w4 : word, rw_cells segs m A [C8 w1; C8 w2; C8 w3; C8 w4].
Proof using segs s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc s__ZN6__asan12PoisonShadowEmmh
  s__ZN6__asan21GetCurrentThreadStatsEv s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc L_92ab8 L_92ebc L_99768
  L_9b5e0 AINSTANCE L_9f1f8 L_a125c L_a19f8 L_a26e0 L_1314a0 L_133528 ATP88 ATSD rc ZHB. ltac2:(PinC.pin_clear [@segs;
  @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv; @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc; @L_92ab8; @L_92ebc;
  @L_99768; @L_9b5e0; @AINSTANCE; @L_9f1f8; @L_a125c; @L_a19f8; @L_a26e0; @L_1314a0; @L_133528; @ATP88; @ATSD; @rc;
  @ZHB; @m; @za; @d_140; @s__ZN11__sanitizer6ReportEPKcz; @d_784; @d_788; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @d_816; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_836; @d_868; @d_900; @d_932; @d_964; @d_992;
  @d_996; @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056; @L_a0c00; @ZCA; @ZOK; @ZNR; @ZRG_L_92ab8;
  @ZRG_L_92ebc; @ZRG_L_99768; @ZRG_L_9b5e0; @ZRG_AINSTANCE; @ZRG_L_9f1f8; @ZRG_L_a0c00; @ZRG_L_a125c; @ZRG_L_a19f8;
  @ZRG_L_a26e0; @ZRG_L_1314a0; @ZRG_L_133528; @ZRG_ATP88; @ZRG_ATSD; @ZOD_0; @ZOD_1; @ZOD_2; @ZOD_3; @ZOD_4; @ZOD_5;
  @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @ZAL_AINSTANCE; @v; @K]).
  intros m A J. destruct (ZH_junk_split m A 16 16 J ltac:(zlia) ltac:(zlia)) as [J1 J2].
  destruct (ZH_c8c8_of_junk m A J1) as (w1 & w2 & H1). destruct (ZH_c8c8_of_junk m (A + 16) J2) as (w3 & w4 & H2).
  exists w1, w2, w3, w4. apply (proj2 (rw_cells_app segs m A [C8 w1; C8 w2] [C8 w3; C8 w4])). split; [exact H1| exact H2].
Qed.

Lemma lxor63 : forall k, 0 <= k <= 63 -> Z.lxor k 63 = 63 - k.
Proof using . ltac2:(PinC.pin_clear [@k; @segs; @m; @za; @d_140; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv; @d_784; @d_788; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_836; @d_868; @d_900; @d_932; @d_964; @d_992; @d_996;
  @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056; @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc;
  @L_92ab8; @L_92ebc; @L_99768; @L_9b5e0; @AINSTANCE; @L_9f1f8; @L_a0c00; @L_a125c; @L_a19f8; @L_a26e0; @L_1314a0;
  @L_133528; @ATP88; @ATSD; @ZCA; @ZOK; @ZNR; @ZRG_L_92ab8; @ZRG_L_92ebc; @ZRG_L_99768; @ZRG_L_9b5e0; @ZRG_AINSTANCE;
  @ZRG_L_9f1f8; @ZRG_L_a0c00; @ZRG_L_a125c; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_1314a0; @ZRG_L_133528; @ZRG_ATP88;
  @ZRG_ATSD; @ZOD_0; @ZOD_1; @ZOD_2; @ZOD_3; @ZOD_4; @ZOD_5; @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @ZAL_AINSTANCE; @v; @K]).
  apply (range_by_compute (fun k => Z.lxor k 63 = 63 - k) (fun k => Z.lxor k 63 =? 63 - k) 0 63); [| vm_compute; reflexivity].
  intros z Hz. apply Z.eqb_eq. exact Hz.
Qed.

Definition large_tail_post (sp0 : Z) (vra v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 s10v s11v gp tp a0 : word) (F : bvmap 5 word) (fc : bv 32)
    (a ms size PA nres' nsec lo : Z) (fj : list byte) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR vra (Z_to_bv 64 sp0) gp tp t0 t1 t2 v0 v1 a0 a1 a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 v6 v7 v8 v9 s10v s11v t3 t4 t5 t6)
             F (ret_pc vra) fc None m' (seg_rom segs)
    /\ munch [(sp0 - 96, sp0); (a + 24, a + 32); ((AINSTANCE + 0x70), (AINSTANCE + 0x2d0)); (PA + 8 * nsec, PA + 8 * nsec + 8)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m' /\ stk segs m' lo sp0
    /\ rw_cells segs m' a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 nsec)]
    /\ rw_cells segs m' (AINSTANCE + 0x70) [C8 (Z_to_bv 64 nres'); C8 (Z_to_bv 64 (nsec + 1))]
    /\ rw_cells segs m' (AINSTANCE + 0x80) [C1 (Z_to_bv 8 0)]
    /\ junk_at m' (AINSTANCE + 0x88) 32 /\ junk_at m' (AINSTANCE + 0xa8) 512
    /\ rw_cells segs m' (AINSTANCE + 0x2a8) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ junk_at m' (AINSTANCE + 0x2c0) 16
    /\ rw_cells segs m' (PA + 8 * nsec) [C8 (Z_to_bv 64 a)].

Lemma large_tail_spec : forall RNG (sp0 : Z) (vra v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 s10v s11v : word)
    ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s4 s6 s7 s8 s9 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (a ms size PA nres' nsec k lo : Z) (srt : byte) (fj jstats jbsl jglob jslot : list byte),
  stk segs m lo (sp0 - 96) -> ATOP <= lo -> lo <= sp0 - 96 -> sp0 < 2^64 ->
  mem_inv segs m ->
  rw_cells segs m (sp0 + -96) [CB 8 fj; C8 v9; C8 v8; C8 v7; C8 v6; C8 v5; C8 v4; C8 v3; C8 v2; C8 v1; C8 v0; C8 vra] ->
  rw_cells segs m (AINSTANCE + 0x40) [C8 (Z_to_bv 64 4096); C8 (Z_to_bv 64 PA); C8 (Z_to_bv 64 PA)] ->
  rw_cells segs m a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 0)] ->
  rw_cells segs m (AINSTANCE + 0x70) [C8 (Z_to_bv 64 nres'); C8 (Z_to_bv 64 nsec)] ->
  rw_cells segs m (AINSTANCE + 0x80) [C1 srt] ->
  rw_cells segs m (AINSTANCE + 0x88) [CB 32 jstats] -> rw_cells segs m (AINSTANCE + 0xa8) [CB 512 jbsl] ->
  rw_cells segs m (AINSTANCE + 0x2a8) [C4 (Z_to_bv 64 1)] ->
  rw_cells segs m (AINSTANCE + 0x2c0) [CB 16 jglob] ->
  rw_cells segs m (PA + 8 * nsec) [CB 8 jslot] ->
  ablk a (a + ms) -> a + ms <= ATOP -> (a + ms <= PA \/ PA + 8388608 <= a) ->
  ablk PA (PA + 8388608) -> PA + 8388608 <= ATOP -> 0 <= nsec -> 8 * nsec + 8 <= 8388608 -> 0 <= nres' < 2^64 ->
  73728 <= ms <= 536821760 -> 34 <= k <= 47 ->
  rng_aimg RNG -> rng RNG lo (sp0 - lo) -> rng RNG a ms -> rng RNG (PA + 8 * nsec) 8 ->
  evtF segs RNG (large_tail_post sp0 vra v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 s10v s11v gp tp a0 F fc a ms size PA nres' nsec lo fj m)
    (MS (mkR ra (Z_to_bv 64 (sp0 + -96)) gp tp t0 t1 t2 (Z_to_bv 64 (AINSTANCE + 0x2b0)) (Z_to_bv 64 (AINSTANCE + 0x40)) a0 a1 a2 (Z_to_bv 64 nsec) a4 a5 a6 a7
             (Z_to_bv 64 ms) (Z_to_bv 64 k) s4 (Z_to_bv 64 a) s6 s7 s8 s9 s10v s11v t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x264)) fc None m (seg_rom segs)).
Proof using segs za d_140 s__ZN11__sanitizer6ReportEPKcz s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc
  s__ZN6__asan12PoisonShadowEmmh s__ZN6__asan21GetCurrentThreadStatsEv d_784 d_788
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_816 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv d_836 d_868
  d_900 d_932 d_964 d_992 d_996 s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv d_1056
  s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc L_92ab8 L_92ebc L_99768 L_9b5e0 AINSTANCE L_9f1f8 L_a0c00
  L_a125c L_a19f8 L_a26e0 L_1314a0 L_133528 ATP88 ATSD ZCA ZOK ZRG_L_92ab8 ZRG_L_92ebc ZRG_L_99768 ZRG_L_9b5e0
  ZRG_AINSTANCE ZRG_L_9f1f8 ZRG_L_a0c00 ZRG_L_a125c ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_1314a0 ZRG_L_133528 ZRG_ATP88 ZRG_ATSD
  ZOD_0 ZOD_2 ZOD_9 ZAL_AINSTANCE rc ZHB. ltac2:(PinC.pin_clear [@segs; @za; @d_140; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv; @d_784; @d_788; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_836; @d_868; @d_900; @d_932; @d_964; @d_992; @d_996;
  @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056; @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc;
  @L_92ab8; @L_92ebc; @L_99768; @L_9b5e0; @AINSTANCE; @L_9f1f8; @L_a0c00; @L_a125c; @L_a19f8; @L_a26e0; @L_1314a0;
  @L_133528; @ATP88; @ATSD; @ZCA; @ZOK; @ZRG_L_92ab8; @ZRG_L_92ebc; @ZRG_L_99768; @ZRG_L_9b5e0; @ZRG_AINSTANCE;
  @ZRG_L_9f1f8; @ZRG_L_a0c00; @ZRG_L_a125c; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_1314a0; @ZRG_L_133528; @ZRG_ATP88;
  @ZRG_ATSD; @ZOD_0; @ZOD_2; @ZOD_9; @ZAL_AINSTANCE; @rc; @ZHB; @m; @k; @ZNR; @ZOD_1; @ZOD_3; @ZOD_4; @ZOD_5; @ZOD_6;
  @ZOD_7; @ZOD_8; @v; @K]).
  intros until jslot. intros ST CEIL LO SP64 MI FR I64 ZH INS SRT JST JBS MTX JGL JSL AHI ACE DAP PA0 PA1 NS0 NS1 NR MSB KB RIMG RSTK RCH RPS.
  pose proof AHI as AHI0. pose proof PA0 as PA00. clear AHI PA0. destruct (ablk_int _ _ AHI0) as (kA & AHI & AHIa & AHIb & AHIc & AHId). destruct (ablk_int _ _ PA00) as (kP & PA0 & PA0a & PA0b & PA0c & PA0d).
  atop_facts.
  pose proof (munch_refl [(sp0 - 96, sp0); (a + 24, a + 32); ((AINSTANCE + 0x70), (AINSTANCE + 0x2d0)); (PA + 8 * nsec, PA + 8 * nsec + 8)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  box DAP.
  destruct (ZH_c8_of_junk m (PA + 8 * nsec) (ex_intro _ jslot JSL)) as [wj PAS]. clear JSL.
  step.
  zstep. rewrite (lxor63 k) by (zrg_clear ltac:(clear -KB); lia).
  box PAS. snapshot [(a + 24, a + 32)]%Z MUh WMh.
  step.
  carry PAS MUh WMh ltac:(ub DAP; zrg_clear ltac:(clear -Y NS0 NS1 AHI AHIa AHIb AHIc AHId MSB); p4_dlia).
    clear MUh WMh.
  zstep. zstep.
  setreg 12 (Z_to_bv 64 (PA + 8 * nsec)) ltac:(f_equal; rewrite Z.shiftl_mul_pow2 by (clear; zlia); zrg_clear
    ltac:(clear -NS0 NS1); lia).
  box ZH. snapshot [(PA + 8 * nsec, PA + 8 * nsec + 8)]%Z MUp WMp.
  remember (PA + 8 * nsec) as PS eqn:HPS.
  step.
  subst PS.
  carry ZH MUp WMp ltac:(ub DAP; zrg_clear ltac:(clear -Y NS0 NS1 AHI AHIa AHIb AHIc AHId MSB); p4_dlia). clear MUp WMp.
  destruct (c8x4_of_junk _ (AINSTANCE + 0x88) (ex_intro _ jstats JST)) as (w1 & w2 & w3 & w4 & AST). clear JST.
  step. step.
  zstep.
  step.
  zstep. zstep.
  step.
  step.
  step. step.
  destruct (ZH_junk_split _ (AINSTANCE + 0xa8) (8 * (63 - k)) (512 - 8 * (63 - k)) ltac:(replace (8 * (63 - k) + (512 - 8 * (63 - k))) with 512 by (clear; lia); exists jbsl; exact JBS)
              ltac:(zrg_clear ltac:(clear -KB); lia) ltac:(zrg_clear ltac:(clear -KB); lia)) as [JB1 JB2].
  destruct (ZH_junk_split _ ((AINSTANCE + 0xa8) + 8 * (63 - k)) 8 (512 - 8 * (63 - k) - 8) ltac:(replace (8 + (512 - 8 * (63 - k) - 8)) with (512 - 8 * (63 - k)) by (clear; lia); exact JB2)
              ltac:(clear; zlia) ltac:(zrg_clear ltac:(clear -KB); lia)) as [JBW JB3]. clear JB2 JBS.
  destruct (ZH_c8_of_junk _ _ JBW) as [wb BSL]. clear JBW. destruct JB1 as [bs1 JB1]. destruct JB3 as [bs3 JB3].
  remember ((AINSTANCE + 0x40) + 8 * (63 - k)) as BSB eqn:HBSB.
  replace ((AINSTANCE + 0xa8) + 8 * (63 - k)) with (BSB + 104) in BSL by (subst BSB; clear; lia).
  replace ((AINSTANCE + 0xa8) + 8 * (63 - k) + 8) with (BSB + 112) in JB3 by (subst BSB; clear; lia).
  step. if_cases KM; zify_cond KM.
  all: try lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 (za + 0x2a8)) _ _ _ _) => step end.
  all: zstep; zstep.
  all: setreg 11 (Z_to_bv 64 BSB) ltac:(f_equal; rewrite Z.shiftl_mul_pow2 by (clear; zlia); subst BSB; zrg_clear
    ltac:(clear -KB); lia).
  all: step.
  all: zstep.
  all: step; step.
  all: destruct (ZH_c8c8_of_junk _ (AINSTANCE + 0x2c0) (ex_intro _ jglob JGL)) as (g0 & g1 & GL); clear JGL.
  all: zstep.
  all: assert (AMO1 : amo_aligned AD (Z_to_bv 64 (AINSTANCE + 0x2c0)) = true) by (apply amo_alignedD_intro; [lia| zmod_al]).
  all: amo_stepA AMO1.
  all: zstep.
  all: assert (AMO2 : amo_aligned AD (Z_to_bv 64 (AINSTANCE + 0x2c8)) = true) by (apply amo_alignedD_intro; [lia| zmod_al]).
  all: amo_stepA AMO2.
  all: step.
  all: apply (mtx_of_C4 _ 1 ltac:(clear; zlia)) in MTX.
  all: step.
  all: do 13 step.
  all: lazymatch goal with FRM : rw_cells segs ?mm (?spz + -96) (CB 8 _ :: _) |- _ => lazymatch goal with STK : stk segs mm ?loz _ |- _ => release_frame FRM STK spz end end.
  all: apply evtF_done; unfold large_tail_post; do 15 eexists; split; [reflexivity|].
  all: split; [assumption|]. all: split; [assumption|]. all: split; [assumption|]. all: split; [assumption|].
  all: split; [exact ZH|]. all: split; [assumption|]. all: split; [assumption|].
  all: split; [exact (ZH_junk_of_cells _ _ _ AST)|].
  all: split.
  1,3: subst BSB; replace 512 with (8 * (63 - k) + (512 - 8 * (63 - k))) by (clear; lia);
       apply ZH_junk_merge; [exists bs1; exact JB1 | | zrg_clear ltac:(clear -KB); lia| zrg_clear ltac:(clear -KB); lia];
       replace (512 - 8 * (63 - k)) with (8 + (512 - 8 * (63 - k) - 8)) by (clear; lia);
       apply ZH_junk_merge; [ | | clear; zlia | zrg_clear ltac:(clear -KB); lia];
       [ replace ((AINSTANCE + 0xa8) + 8 * (63 - k)) with ((AINSTANCE + 0x40) + 8 * (63 - k) + 104) by (clear; lia); exact (ZH_junk_of_cells _ _ _ BSL)
       | replace ((AINSTANCE + 0xa8) + 8 * (63 - k) + 8) with ((AINSTANCE + 0x40) + 8 * (63 - k) + 112) by (clear; lia); exists bs3; exact JB3 ].
  all: split; [assumption|]. all: split; [| assumption].
  all: exact (ZH_junk_of_cells _ _ _ GL).
  Unshelve. all: try (apply ZNR; right; lia).
Qed.

Lemma slog_smear_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (ms : Z),
  73728 <= ms <= 536821760 -> ms mod 4096 = 0 ->
  rng_aimg RNG ->
  evtF segs RNG (fun ms' => exists a6',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (cb_sm ms)) (Z_to_bv 64 6148914691236517205) a3 (Z_to_bv 64 3689348814741910323)
                    (Z_to_bv 64 1085102592571150095) a6' a7 (Z_to_bv 64 ms) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 (za + 0x21c)) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 ms) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x1b8)) fc None m (seg_rom segs)).
Proof using segs za d_140 s__ZN11__sanitizer6ReportEPKcz s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc
  s__ZN6__asan12PoisonShadowEmmh s__ZN6__asan21GetCurrentThreadStatsEv d_784 d_788
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_816 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv d_836 d_868
  d_900 d_932 d_964 d_992 d_996 s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv d_1056
  s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc L_99768 AINSTANCE ZCA ZOK rc. ltac2:(PinC.pin_clear [@segs;
  @za; @d_140; @s__ZN11__sanitizer6ReportEPKcz; @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc;
  @s__ZN6__asan12PoisonShadowEmmh; @s__ZN6__asan21GetCurrentThreadStatsEv; @d_784; @d_788;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv;
  @d_836; @d_868; @d_900; @d_932; @d_964; @d_992; @d_996; @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056;
  @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc; @L_99768; @AINSTANCE; @ZCA; @ZOK; @rc; @m; @L_92ab8;
  @L_92ebc; @L_9b5e0; @L_9f1f8; @L_a0c00; @L_a125c; @L_a19f8; @L_a26e0; @L_1314a0; @L_133528; @ATP88; @ATSD; @ZNR;
  @ZRG_L_92ab8; @ZRG_L_92ebc; @ZRG_L_99768; @ZRG_L_9b5e0; @ZRG_AINSTANCE; @ZRG_L_9f1f8; @ZRG_L_a0c00; @ZRG_L_a125c;
  @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_1314a0; @ZRG_L_133528; @ZRG_ATP88; @ZRG_ATSD; @ZOD_0; @ZOD_1; @ZOD_2; @ZOD_3;
  @ZOD_4; @ZOD_5; @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @ZAL_AINSTANCE; @v; @K]).
  intros until ms. intros MSB M4 RIMG. pose proof (slog_facts ms MSB M4) as [CSR CLZ].
  do 25 zstep. setreg 11 (Z_to_bv 64 (cb_sm ms)) ltac:(reflexivity).
  apply evtF_done. eexists. reflexivity.
Qed.

Lemma large_spec : forall RNG {R} (K : Z -> itree node (exc R)) (K2 : Z -> Z -> itree node (exc R))
    (Q : R -> footprint -> machine_state -> Prop) (FRESH : Z -> bool)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n ctx t PA nres nsec lo : Z) (sj : list word) (sorted : Z) (jstats jbsl jglob jslot : list byte),
  let size := needed_size n in let ms := sec_map_size n in
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - LARGE_STACK ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (ATP88 + 0x58) ->
  a0 = Z_to_bv 64 (AINSTANCE + 0x40) -> a1 = Z_to_bv 64 (AINSTANCE + 0x2b0) -> a2 = Z_to_bv 64 size -> a3 = Z_to_bv 64 8 ->
  1 <= n <= AREQMAX -> is_primary n = false ->
  large_cells ctx t PA m ->
  sclr ctx 65536 -> ctx + 4096 <= ATOP -> sclr t 4096 -> t + 4096 <= ATOP -> (ctx + 4096 <= t \/ t + 4096 <= ctx) ->
  u64arr segs m (t + 2800) sj -> length sj = 46%nat ->
  rw_cells segs m (AINSTANCE + 0x70) [C8 (Z_to_bv 64 nres); C8 (Z_to_bv 64 nsec)] ->
  rw_cells segs m (AINSTANCE + 0x80) [C1 (Z_to_bv 8 sorted)] ->
  rw_cells segs m (AINSTANCE + 0x88) [CB 32 jstats] ->
  rw_cells segs m (AINSTANCE + 0xa8) [CB 512 jbsl] ->
  rw_cells segs m (AINSTANCE + 0x2a8) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  rw_cells segs m (AINSTANCE + 0x2c0) [CB 16 jglob] ->
  ablk PA (PA + 8388608) -> PA + 8388608 <= ATOP -> PA mod 4096 = 0 ->
  0 <= nsec <= nres -> nres mod 16384 = 0 -> nres <= 1048576 ->
  (nsec < nres -> rw_cells segs m (PA + 8 * nsec) [CB 8 jslot]) ->
  (PA + 8388608 <= t \/ t + 4096 <= PA) -> (PA + 8388608 <= ctx \/ ctx + 4096 <= PA) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 -> rng RNG PA (8 * nres) ->
  AIMG_HI <= ctx -> iclr t 4096 ->
  (forall a, FRESH a = true ->
        ablk a (a + ms)
     /\ (a + ms <= t \/ t + 4096 <= a) /\ (a + ms <= ctx \/ ctx + 4096 <= a) /\ (a + ms <= PA \/ PA + 8388608 <= a)
     /\ fill_at m (shad a) (ms / 8) 0) ->
  (forall a RNG' ms', FRESH a = false -> 0 < a -> a mod 4096 = 0 -> a + ms <= ATOP -> fp_le RNG RNG' ->
      implS segs RNG' (K a) (epostF Q) ms') ->
  (forall a RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      FRESH a = true -> nsec <> nres -> large_post RNG sp a n ctx t PA nres nsec nres lo m RNG' m' ->
      implS segs RNG' (K a) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (a + 4096)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  (forall a, FRESH a = true -> nsec = nres -> nres + 16384 <= 1048576 ->
      K a = ebind (enode (NMmap (PA + 8 * nres) 131072 3 50) (adec_mmap ATOP 131072 3)) (K2 a)) ->
  (forall a RNG' ms', FRESH a = true -> nsec = nres -> 1048576 < nres + 16384 -> implS segs RNG' (K a) (epostF Q) ms') ->
  (forall a r RNG' ms', r <> PA + 8 * nres -> 0 < r -> r + 131072 <= ATOP -> implS segs RNG' (K2 a r) (epostF Q) ms') ->
  (forall a RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      FRESH a = true -> nsec = nres -> large_post RNG sp a n ctx t PA nres nsec (nres + 16384) lo m RNG' m' ->
      implS segs RNG' (K2 a (PA + 8 * nres)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (a + 4096)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (ebind (enode (NMmap 0 ms 3 34) (adec_mmap ATOP ms 3)) K) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 large_entry) fc None m (seg_rom segs)).
Proof using segs za d_140 s__ZN11__sanitizer6ReportEPKcz s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc
  s__ZN6__asan12PoisonShadowEmmh s__ZN6__asan21GetCurrentThreadStatsEv d_784 d_788
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_816 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv d_836 d_868
  d_900 d_932 d_964 d_992 d_996 s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv d_1056
  s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc L_92ab8 L_92ebc L_99768 L_9b5e0 AINSTANCE L_9f1f8 L_a0c00
  L_a125c L_a19f8 L_a26e0 L_1314a0 L_133528 ATP88 ATSD ZCA ZOK ZNR ZRG_L_92ab8 ZRG_L_92ebc ZRG_L_99768 ZRG_L_9b5e0
  ZRG_AINSTANCE ZRG_L_9f1f8 ZRG_L_a0c00 ZRG_L_a125c ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_1314a0 ZRG_L_133528 ZRG_ATP88 ZRG_ATSD
  ZOD_0 ZOD_1 ZOD_2 ZOD_3 ZOD_4 ZOD_5 ZOD_6 ZOD_7 ZOD_8 ZOD_9 ZAL_AINSTANCE rc ZHB. ltac2:(PinC.pin_clear [@segs; @za;
  @d_140; @s__ZN11__sanitizer6ReportEPKcz; @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc;
  @s__ZN6__asan12PoisonShadowEmmh; @s__ZN6__asan21GetCurrentThreadStatsEv; @d_784; @d_788;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv;
  @d_836; @d_868; @d_900; @d_932; @d_964; @d_992; @d_996; @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056;
  @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc; @L_92ab8; @L_92ebc; @L_99768; @L_9b5e0; @AINSTANCE;
  @L_9f1f8; @L_a0c00; @L_a125c; @L_a19f8; @L_a26e0; @L_1314a0; @L_133528; @ATP88; @ATSD; @ZCA; @ZOK; @ZNR; @ZRG_L_92ab8;
  @ZRG_L_92ebc; @ZRG_L_99768; @ZRG_L_9b5e0; @ZRG_AINSTANCE; @ZRG_L_9f1f8; @ZRG_L_a0c00; @ZRG_L_a125c; @ZRG_L_a19f8;
  @ZRG_L_a26e0; @ZRG_L_1314a0; @ZRG_L_133528; @ZRG_ATP88; @ZRG_ATSD; @ZOD_0; @ZOD_1; @ZOD_2; @ZOD_3; @ZOD_4; @ZOD_5;
  @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @ZAL_AINSTANCE; @rc; @ZHB; @m; @size; @ctx; @t; @K; @Q; @FRESH; @F; @lo; @v]).
  zport_use.
  intros until jslot. cbv zeta.
  intros ST CEIL LO MI TP -> -> -> -> N PRIM LC CX0 CX1 T0 T1 CT2 STATS LSJ INS SRT JST JBS MTX JGL
         PA0 PA1 PAL NSR NRM NRB0 JSL DPT DPC RIMG RSTK RCTX RT RPA CXI TIC FROK UNR KONT1 SHAPE2 UNR3 UNR2 KONT2. band_lin.
  pose proof PA0 as PA00. clear PA0. destruct (ablk_int _ _ PA00) as (kP & PA0 & PA0a & PA0b & PA0c & PA0d).
  pose proof (sec_facts n N PRIM) as (NB & RZ & RSE & RSR & RSM & NSE & MSE & MSR & MSM & MSB).
  unfold AIMG_HI, AREQMAX, large_entry in *.
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  set (size := needed_size n) in *. set (ms := sec_map_size n) in *.
  box STATS. box INS. box SRT. box JST. box JBS. box MTX. box JGL.
  assert (MS4 : exists q, ms = 4096 * q) by (exists (ms / 4096); zrg_clear ltac:(clear -MSM MSB); Z.div_mod_to_equations; lia).
  clear RSE. box MSE. box RSM. box MSM. box NRM. box PAL. box CT2. box DPT. box DPC.
  iprefix.
  carve_frame 96%nat ST.
  do 12 step.
  assert (HWL : Forall (fun iv => ((snd iv <= AIMG_LO \/ AIMG_HI <= fst iv) /\ (snd iv <= ctx + 152 \/ ctx + 160 <= fst iv)) \/ ((AINSTANCE + 0x58) <= fst iv /\ snd iv <= L_a0c00))
                       [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp)]%Z)
    by (apply Forall_cons; [cbn; left; unfold AIMG_HI, AIMG_LO; zrg_clear ltac:(clear -SPR CEIL LO CX1 CXI); lia | apply Forall_nil]).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (large_cells_frame ctx t PA m mm _ LC MU WM ltac:(exact CXI) HWL) as LC1 end.
  destruct LC1 as (RC & PC & GNM & NAME & TI & TK & T88 & TSD & CT & I64). idtac.
  step. zstep. zstep. step. if_lit.
  step. step.
  zstep. zstep. step. if_lit.
  step.
  zstep. zstep. zstep. zstep.
  setreg 11 (Z_to_bv 64 (ms - 4096)) ltac:(rewrite land_align4096 by (zrg_clear ltac:(clear -MSB MSR); lia); f_equal; unbox MSE; rewrite MSE; zrg_clear ltac:(clear -MSB); Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. zstep. zstep.
  change (Z.land ((0 - Z.b2z (4096 <? 8)) mod 18446744073709551616) 8) with 0.
  setreg 18 (Z_to_bv 64 ms) ltac:(f_equal; clear; lia).
  step. if_cases K0; zify_cond K0. 2: { exfalso. zrg_clear ltac:(clear -K0 MSR MSB NSE RSR N). subst size. lia. }
  step.
  step. step. step.
  step.
  step.
  apply evtF_done.
  lazymatch goal with |- implS _ _ _ _ (MS _ _ _ _ _ ?mm _) =>
  eapply (ZH_mmapz_spec RNG K Q FRESH _ _ gp tp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mm ms lo) end.
  all: try lazymatch goal with
       | |- stk _ _ _ _ => rewrite unsigned_lit by (zrg_clear ltac:(clear -SPR CEIL LO); lia); exact ST
       | |- mem_inv _ _ => assumption
       | |- rmap_cells _ => exact RC
       | |- rng_aimg _ => exact RIMG
       | |- @eq word _ _ => reflexivity
       | |- _ mod 4096 = 0 => unboxed MSM
       | |- bv_unsigned _ <> 0 => rewrite unsigned_lit by (clear; zlia); clear; zlia
       | |- rng _ _ (_ - _) => rewrite unsigned_lit by (zrg_clear ltac:(clear -SPR CEIL LO); lia); eapply rng_sub'; [exact RSTK|]; zrg_clear ltac:(clear -SPR CEIL LO); lia
       end.
  all: try (atop_facts; rewrite ?unsigned_lit by (zrg_clear ltac:(clear -SPR CEIL LO); lia); zrg_clear ltac:(clear -SPR CEIL LO MSB); lia).
  {
    intros a HFR A0 ACE. destruct (FROK a HFR) as (AH & _). unfold ablk, KLS, AIMG_HI in *. rewrite unsigned_lit by (zrg_clear ltac:(clear -SPR CEIL LO); lia). zrg_clear ltac:(clear -AH ACE CEIL LO SPR). lia. }
  {
    intros a RNG' ms' HFR A0 AAL ACE LE. eapply UNR; eass_fast. }
  intros a RNG' m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' HFR PO.
  destruct PO as (FPLE & BW & AAL & A0 & ACE & MU2 & WM2 & MI2 & ST2 & ZCH & RCH & RSCH & RC2).
  destruct (FROK a HFR) as (AHI & DAT & DAC & DAP & SH0). box DAT. box DAC. box DAP.
  pose proof AHI as AHI0. clear AHI. destruct (ablk_int _ _ AHI0) as (kA & AHI & AHIa & AHIb & AHIc & AHId).
  rewrite unsigned_lit in MU2, ST2 by (zrg_clear ltac:(clear -SPR CEIL LO); lia).
  destruct (Z_lt_le_dec nsec 1048576) as [NSB|NSB].
  2: { eapply UNR3; [exact HFR | zrg_clear ltac:(clear -NSB NSR NRB0); lia | zrg_clear ltac:(clear -NSB NSR NRB0); lia]. }
  set (CW := if nsec =? nres then 131072 else 0).
  assert (ECW : CW = (if nsec =? nres then 131072 else 0)) by reflexivity.
  assert (CWF : 0 <= CW <= 131072 /\ 8 * nres + CW <= 8388608).
  { rewrite ECW. ub NRM. destruct (Z.eqb_spec nsec nres) as [E|E]; zrg_clear ltac:(clear -NSB NSR NRB0 Y E); Z.div_mod_to_equations; lia. }
  clearbody CW. box ECW.
  atop_facts.
  assert (SZ8 : size mod 8 = 0) by (rewrite NSE; ub RSM; zrg_clear ltac:(clear -Y); Z.div_mod_to_equations; lia).
  assert (SZP : 0 < size) by (rewrite NSE; zrg_clear ltac:(clear -RSR N); lia).
  assert (SHR : 0x800b6e00 <= shad a /\ shad a + ms / 8 <= 0x10007fff8000 /\ shlen ms = ms / 8 /\ shlen 4096 = 512
                /\ shad (a + 4096 + size) = shad a + 512 + size / 8 /\ shlen (ms - 4096 - size) = ms / 8 - 512 - size / 8).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by (clear; zlia). change (2^3) with 8. ub MSM. zrg_clear
    ltac:(clear -AHI AHIa AHIb AHIc AHId ACE MSB AAL SZ8 K0 Y). Z.div_mod_to_equations. lia. }
  destruct SHR as (SH1 & SH2 & SH3 & SH4 & SH5 & SH6). rewrite SH3 in RSCH.
  destruct (ablk_shad_int _ _ AHI0 ltac:(zrg_clear ltac:(clear -AAL); Z.div_mod_to_equations; lia) ltac:(zrg_clear ltac:(clear -MSB); lia)) as (kS & ASD & ASDa & ASDb & _ & _).
  destruct (sclr_int _ _ T0 ltac:(zrg_clear ltac:(clear -TIC); lia) ltac:(zrg_clear ltac:(clear -T1); lia)) as (kT & TBND & TBNDa & TBNDb). destruct (sclr_int _ _ CX0 ltac:(zrg_clear ltac:(clear -CXI); lia) ltac:(zrg_clear ltac:(clear -CX1); lia)) as (kC & CBND & CBNDa & CBNDb).
  assert (MU02 : munch [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp + -96); (a, a + ms)]%Z m0 m2)
    by (eapply munch_weaken; [| exact MU2]; unfold sub_fp; cbn [outside]; clear; intros q Hq; lia).
  assert (MUA : munch [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp); (a, a + ms)]%Z m m2).
  { eapply munch_trans; [eapply munch_weaken; [| exact MU] | eapply munch_weaken; [| exact MU2]]; unfold sub_fp; cbn [outside]; clear; intros q Hq; lia. }
  assert (WMA : wmono segs m m2) by (eapply wmono_trans; [exact WM | exact WM2]).
  clear MU WM MU2.
  xport FR MU02 WM2 ltac:(zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE); p4_dlia).
  xport I64 MU02 WM2 ltac:(zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE); p4_dlia).
  xport GNM MU02 WM2 ltac:(zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE); p4_dlia).
    xport NAME MU02 WM2 ltac:(zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE); p4_dlia).
  xport TI MU02 WM2 ltac:(zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE); p4_dlia).
    xport TK MU02 WM2 ltac:(zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE); p4_dlia).
  xport T88 MU02 WM2 ltac:(zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE); p4_dlia).
    xport TSD MU02 WM2 ltac:(zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE); p4_dlia).
  xport CT MU02 WM2 ltac:(ub DAC; zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE CX0 CX1 Y CXI);
    p4_dlia).
  assert (PC2 : poison_cells m2).
  { eapply ZH_poison_cells_frame; [exact PC | exact MU02 | exact WM2 |]. unfold AIMG_HI.
    apply Forall_cons; [cbn; zrg_clear ltac:(clear -SPR CEIL LO); lia|]. apply Forall_cons; [cbn; zrg_clear ltac:(clear -AHI AHIa AHIb AHIc AHId); lia| apply Forall_nil]. }
  clear PC RC ST.
  unfold fill_at in SH0. xport SH0 MUA WMA ltac:(zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE SH1 SH2
    MSB); p4_dlia).
  unbox STATS. xport STATS MUA WMA ltac:(ub DAT; rewrite LSJ; zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId
    ACE T0 T1 Y TIC); p4_dlia).
  unbox INS. xport INS MUA WMA ltac:(zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE); p4_dlia).
  unbox SRT. xport SRT MUA WMA ltac:(zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE); p4_dlia).
  unbox JST. xport JST MUA WMA ltac:(zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE); p4_dlia).
  unbox JBS. xport JBS MUA WMA ltac:(zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE); p4_dlia).
  unbox MTX. xport MTX MUA WMA ltac:(zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE); p4_dlia).
  unbox JGL. xport JGL MUA WMA ltac:(zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE); p4_dlia).
  assert (JSL2 : nsec < nres -> rw_cells segs m2 (PA + 8 * nsec) [CB 8 jslot]).
  { intros LT. specialize (JSL LT). xport JSL MUA WMA ltac:(ub DAP; zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb
    AHIc AHId ACE PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF LT Y); p4_dlia). exact JSL. }
  clear JSL.
  change (rw_cells segs m2 (shad a) [CB (Z.to_nat (ms / 8)) (repeat (Z_to_bv 8 0) (Z.to_nat (ms / 8)))]) with (fill_at m2 (shad a) (ms / 8) 0) in SH0.
  destruct (ZH_fill_split m2 (shad a) 512 (ms / 8 - 512) 0 ltac:(replace (512 + (ms / 8 - 512)) with (ms / 8) by (clear;
    lia); exact SH0) ltac:(clear; zlia) ltac:(zrg_clear ltac:(clear -MSB); Z.div_mod_to_equations; lia))
    as [SHH SHR0].
  destruct (ZH_fill_split m2 (shad a + 512) (size / 8) (ms / 8 - 512 - size / 8) 0 ltac:(replace (size / 8 + (ms / 8 - 512 - size / 8)) with (ms / 8 - 512) by (clear; lia); exact SHR0)
              ltac:(zrg_clear ltac:(clear -SZP); Z.div_mod_to_equations; lia) ltac:(ub MSM; zrg_clear ltac:(clear -MSB K0 SZ8 Y MSR); Z.div_mod_to_equations; lia))
    as [SHU SHT]. clear SHR0.
  clear SH0.
  apply (rng_fp_le _ _ _ _ FPLE) in RIMG. apply (rng_fp_le _ _ _ _ FPLE) in RSTK. apply (rng_fp_le _ _ _ _ FPLE) in RCTX.
  apply (rng_fp_le _ _ _ _ FPLE) in RT. apply (rng_fp_le _ _ _ _ FPLE) in RPA.
  iprefix.
  ret_norm.
  step. if_cases K1; zify_cond K1. { exfalso. zrg_clear ltac:(clear -K1 A0 ACE). lia. }
  step. step.
  zstep. zstep.
  setreg 11 (Z_to_bv 64 0) ltac:(f_equal; rewrite (Z.land_comm 4095 a); change 4095 with (Z.ones 12); rewrite
    Z.land_ones by (zrg_clear ltac:(clear -A0); zlia); change (2^12) with 4096; symmetry; exact AAL).
  step. if_lit.
  zstep. zstep. zstep.
  setreg 11 (Z_to_bv 64 0) ltac:(f_equal; change 7 with (Z.ones 3); rewrite Z.land_ones by (zrg_clear ltac:(clear -A0);
    zlia); change (2^3) with 8; zrg_clear ltac:(clear -AAL A0); Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. zstep. zstep.
  change ((Z.b2z (0 <? 1) + -1) mod 18446744073709551616) with 0. change (Z.land 0 8) with 0.
  setreg 25 (Z_to_bv 64 (a + 4096)) ltac:(f_equal; clear; lia).
  zstep. zstep. zstep. zstep.
  setreg 23 (Z_to_bv 64 (a + 4096 + size))
    ltac:(f_equal; change 18446744073709551608 with (2^64 - 2^3); rewrite land_align_down by (zrg_clear ltac:(clear -A0
      ACE K0 SZP); zlia);
          change (2^3) with 8; zrg_clear ltac:(clear -AAL SZ8 A0); Z.div_mod_to_equations; lia).
  setreg 10 (Z_to_bv 64 (a + 4096))
    ltac:(f_equal; change 18446744073709551608 with (2^64 - 2^3); rewrite land_align_down by (zrg_clear ltac:(clear -A0
      ACE K0 MSB); zlia);
          change (2^3) with 8; zrg_clear ltac:(clear -AAL A0); Z.div_mod_to_equations; lia).
  zstep. step. step.
  setreg 11 (Z_to_bv 64 4096) ltac:(f_equal; clear; lia).
  clear MU02.
  apply (munch_weaken _ [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp); (a, a + ms); (shad a, shad a + ms / 8);
                          ((AINSTANCE + 0x70), (AINSTANCE + 0x2d0)); (t + 2800, t + 3168);
                          (PA + 8 * nsec, PA + 8 * nsec + 8); (PA + 8 * nres, PA + 8 * nres + CW)]%Z) in MUA.
  2: { unfold sub_fp. cbn [outside]. clear. intros q Hq. tauto. }
  unfold fill_at in SHH, SHU, SHT.
  pose proof PC2 as PCx. destruct PCx as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  pose proof RC2 as RCx. destruct RCx as (Q1 & Q2 & Q3 & Q4 & Q5). clear PC2 RC2 Q3.
  Local Ltac pcells := unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end); assumption.
  assert (RSH1 : rng RNG' (shad a) 512) by (eapply rng_sub'; [exact RSCH|]; zrg_clear ltac:(clear -MSB); Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(bv_unsigned sp + -96 - 64, bv_unsigned sp + -96); (shad a, shad a + 512)]%Z m2) as MUS. pose proof (wmono_refl segs m2) as WMS.
  step. call_sp (ZH_poison_shadow_spec_k RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a 4096 512 250 lo).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- stk _ _ _ _ => eass_fast
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => pcells
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => exact SHH
       | |- rng _ (shad _) _ => exact RSH1
       | |- rng_aimg _ => exact RIMG
       | |- shlen _ = _ => exact SH4
       | |- rng _ _ _ => solve_rng
       end.
  all: try (eapply ablk_sub; [exact AHI0 | clear; lia | zrg_clear ltac:(clear -MSB); lia]).
  all: try (atop_facts; zrg_clear ltac:(clear -AAL A0 AHI AHIa AHIb AHIc AHId ACE MSB SPR CEIL LO); first [zlia |
    Z.div_mod_to_equations; lia]).
  lazymatch goal with M : munch _ m2 ?mm, W : wmono segs m2 _ |- _ =>
    assert (JSL3 : nsec < nres -> rw_cells segs mm (PA + 8 * nsec) [CB 8 jslot])
      by (intros LT; specialize (JSL2 LT); xport JSL2 M W ltac:(zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc
        AHId ACE PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF LT SH1 SH2 MSB); p4_dlia); exact JSL2);
    clear JSL2 M W; rename JSL3 into JSL2 end.
  zstep. step. step.
  setreg 11 (Z_to_bv 64 (ms - 4096 - size)) ltac:(f_equal; clear; lia).
  assert (RSH2 : rng RNG' (shad (a + 4096 + size)) (ms / 8 - 512 - size / 8))
    by (rewrite SH5; eapply rng_sub'; [exact RSCH|]; ub MSM; zrg_clear ltac:(clear -MSB MSR SZP SZ8 K0 Y); Z.div_mod_to_equations; lia).
  rewrite <- SH5 in SHT.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(bv_unsigned sp + -96 - 64, bv_unsigned sp + -96); (shad (a + 4096 + size), shad (a + 4096 + size) + (ms / 8 - 512 - size / 8))]%Z mm) as MUS;
    pose proof (wmono_refl segs mm) as WMS end.
  step. call_sp (ZH_poison_shadow_spec0_k RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a + 4096 + size) (ms - 4096 - size) (ms / 8 - 512 - size / 8) 250 lo).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- stk _ _ _ _ => eass_fast
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => pcells
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => exact SHT
       | |- rng _ (shad _) _ => exact RSH2
       | |- rng_aimg _ => exact RIMG
       | |- shlen _ = _ => exact SH6
       | |- rng _ _ _ => solve_rng
       end.
  all: try (eapply ablk_sub; [exact AHI0 | zrg_clear ltac:(clear -SZP); lia | clear; lia]).
  all: try (atop_facts; ub MSM; zrg_clear ltac:(clear -AAL A0 AHI AHIa AHIb AHIc AHId ACE MSB MSR SPR CEIL LO SZ8 SZP K0
    Y); first [zlia | Z.div_mod_to_equations; lia]).
  lazymatch goal with M : munch _ ?mo ?mm, W : wmono segs ?mo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (JSL3 : nsec < nres -> rw_cells segs mm (PA + 8 * nsec) [CB 8 jslot])
      by (intros LT; specialize (JSL2 LT); xport JSL2 M W ltac:(ub MSM; zrg_clear ltac:(clear -SPR CEIL LO AHI AHIa AHIb
        AHIc AHId ACE PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF LT SH1 SH2 SH5 MSB MSR SZP SZ8 K0 Y);
        Z.div_mod_to_equations; p4_dlia); exact JSL2);
    clear JSL2 M W; rename JSL3 into JSL2 end.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(bv_unsigned sp + -96 - 32, bv_unsigned sp + -96)]%Z mm) as MUS; pose proof (wmono_refl segs mm) as WMS end.
  pose proof CT as CT0. box CT0. box ZCH. box POST. box POST0. box SHU.
  step. call_sp (ZH_thread_stats_spec RNG' ctx t lo).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- stk _ _ _ _ => eass_fast
       | |- mem_inv _ _ => assumption
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- rw_cells _ _ _ _ => assumption
       | |- rng_aimg _ => exact RIMG
       | |- rng _ _ _ => solve_rng
       end.
  all: try (unfold AIMG_HI; zrg_clear ltac:(clear -CEIL LO CX0 CX1 T0 T1 SPR CXI TIC); lia).
  lazymatch goal with M : munch _ ?mo ?mm, W : wmono segs ?mo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (JSL3 : nsec < nres -> rw_cells segs mm (PA + 8 * nsec) [CB 8 jslot])
      by (intros LT; specialize (JSL2 LT); xport JSL2 M W ltac:(zrg_clear ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c
        PA0d PA1 NSR NRB0 CWF LT); p4_dlia); exact JSL2);
    clear JSL2; rename JSL3 into JSL2;
    apply (munch_weaken _ [(bv_unsigned sp + -96 - 32, bv_unsigned sp + -96); (t + 2872, t + 2888)]%Z) in M;
    [ rename M into MUS2; rename W into WMS2 | unfold sub_fp; cbn [outside]; clear; intros q Hq; tauto ] end.
  clear CT.
  snapshot [(t + 2872, t + 2888); (a, a + 32); ((AINSTANCE + 0x2a8), (AINSTANCE + 0x2ac))]%Z MUz WMz.
  aload STATS 9 (t + 2800 + 72).
  aload STATS 10 (t + 2800 + 80).
  zstep.
  setreg 14 (Z_to_bv 64 0) ltac:(f_equal; change 7 with (Z.ones 3); rewrite Z.land_ones by (zrg_clear ltac:(clear -A0);
    zlia); change (2^3) with 8; zrg_clear ltac:(clear -AAL A0); Z.div_mod_to_equations; lia).
  zstep. zstep.
  astore STATS 9.
  astore STATS 10.
  carry ZCH MUS2 WMS2 ltac:(ub DAT; zrg_clear ltac:(clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB T1 TIC);
    p4_dlia).
  carry POST MUS2 WMS2 ltac:(zrg_clear ltac:(clear -SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB SH1 SH2 SH4 T1 TBND
    TBNDa TBNDb); p4_dlia).
  carry SHU MUS2 WMS2 ltac:(zrg_clear ltac:(clear -SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB MSR SH1 SH2 SH4 SZP K0 T1
    TBND TBNDa TBNDb); Z.div_mod_to_equations; p4_dlia).
  carry POST0 MUS2 WMS2 ltac:(rewrite SH5; ub MSM; zrg_clear ltac:(clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB
    MSR SH1 SH2 SH4 SZP SZ8 K0 T1 TBND TBNDa TBNDb); Z.div_mod_to_equations; p4_dlia).
  clear MUS2 WMS2.
  step. if_lit.
  step. step.
  zstep. zstep.
  setreg 12 (Z_to_bv 64 0) ltac:(f_equal; try rewrite (Z.land_comm 4095); change 4095 with (Z.ones 12); rewrite
    Z.land_ones by (zrg_clear ltac:(clear -A0); zlia); change (2^12) with 4096; zrg_clear ltac:(clear -AAL A0);
    Z.div_mod_to_equations; lia).
  step. if_lit.
  step. if_cases K5; zify_cond K5. { exfalso. zrg_clear ltac:(clear -K5 A0 SZP ACE MSR). lia. }
  step. if_cases K6; zify_cond K6. { exfalso. zrg_clear ltac:(clear -K6 A0 SZP ACE MSR). lia. }
  zstep.
  setreg 21 (Z_to_bv 64 a) ltac:(f_equal; clear; lia).
  lazymatch type of ZCH with rw_cells _ ?mq _ _ =>
    change (fill_at mq a ms 0) in ZCH;
    destruct (ZH_fill_split mq a 32 (ms - 32) 0 ltac:(replace (32 + (ms - 32)) with ms by (clear; lia); exact ZCH)
      ltac:(clear; zlia) ltac:(zrg_clear ltac:(clear -MSB); lia)) as [ZH ZR];
    destruct (ZH_fill_split mq (a + 32) (4096 - 32) (ms - 4096) 0 ltac:(replace (4096 - 32 + (ms - 4096)) with (ms - 32)
      by (clear; lia); exact ZR) ltac:(clear; zlia) ltac:(zrg_clear ltac:(clear -MSB); lia)) as [ZP ZU]
  end.
  clear ZCH ZR. apply zeros32_hdr in ZH. unfold fill_at in ZP, ZU. replace (a + 32 + (4096 - 32)) with (a + 4096) in ZU by (clear; lia).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (JSL3 : nsec < nres -> rw_cells segs mm (PA + 8 * nsec) [CB 8 jslot])
      by (intros LT; specialize (JSL2 LT); xport JSL2 MUz WMz ltac:(ub DPT; ub DAP; zrg_clear ltac:(clear -Y Y0 SPR CEIL
        LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF LT T1 AHI AHIa AHIb AHIc AHId ACE MSB TIC); p4_dlia); exact JSL2);
    clear JSL2 MUz WMz; rename JSL3 into JSL2 end.
  box STATS. box ZP. box ZU. box POST. box POST0. box SHU.
  snapshot [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp); (a, a + 32); ((AINSTANCE + 0x70), (AINSTANCE + 0x2d0));
            (PA + 8 * nsec, PA + 8 * nsec + 8); (PA + 8 * nres, PA + 8 * nres + CW)]%Z MUr WMr.
  snapshot [(a, a + 32); ((AINSTANCE + 0x2a8), (AINSTANCE + 0x2ac))]%Z MUq WMq.
  step. step. step.
  step. if_cases K7; zify_cond K7. { exfalso. zrg_clear ltac:(clear -K7 MSB). lia. }
  zstep. step. zstep. step.
  apply (mtx_to_C4 _ 0 ltac:(clear; zlia)) in MTX.
  assert (AMO : amo_aligned AW (Z_to_bv 64 (AINSTANCE + 0x2a8)) = true) by (apply amo_alignedW_intro; [lia| zmod_al]).
  amo_stepA AMO.
  step. zstep. zstep. zstep.
  amo_stepA AMO.
  step. if_lit.
  zstep. step. if_lit.
  step.
  zstep.
  setreg 11 (Z_to_bv 64 0) ltac:(f_equal; rewrite Z.shiftr_div_pow2 by (clear; zlia); zrg_clear ltac:(clear -NSR NSB);
    Z.div_mod_to_equations; lia).
  step. if_lit.
  pose proof (slog_facts ms MSB ltac:(ub MSM; exact Y)) as [CSR CLZ].
  eapply evtF_cut; [eapply slog_smear_spec; [exact MSB | ub MSM; exact Y | exact RIMG] |].
  cbv beta; intros msB PB; destruct PB as (a6b & ->).
  do 7 zstep. step. do 9 zstep.
  setreg 19 (Z_to_bv 64 (cb_clz (cb_sm ms))) ltac:(reflexivity).
  step. if_cases KQ; zify_cond KQ.
  -
    clear MUq WMq JSL2. subst nsec.
    assert (NRB : nres + 16384 <= 1048576) by (ub NRM; zrg_clear ltac:(clear -NSB Y NSR); Z.div_mod_to_equations; lia).
    assert (ECW1 : CW = 131072) by (ub ECW; rewrite Z.eqb_refl in Y; exact Y).
    clear CWF. assert (CWF : CW = 131072 /\ nres + 16384 <= 1048576) by (split; [exact ECW1| exact NRB]).
    step.
    zstep. zstep. zstep.
    setreg 11 (Z_to_bv 64 (PA + 8 * nres)) ltac:(f_equal; rewrite Z.shiftl_mul_pow2 by (clear; zlia); zrg_clear
      ltac:(clear -NSR); lia).
    step. step. step. step.
    step.
    apply evtF_done. rewrite (SHAPE2 a HFR eq_refl NRB).
    lazymatch goal with |- implS _ _ _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (ZH_rmapd_spec RNG' (K2 a) Q _ _ gp tp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mm (PA + 8 * nres) 131072 lo) end.
    all: try lazymatch goal with
         | |- stk _ _ _ _ => rewrite unsigned_lit by (zrg_clear ltac:(clear -SPR CEIL LO); lia); eass_fast
         | |- mem_inv _ _ => assumption
         | |- rmap_cells _ => unfold rmap_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end); assumption
         | |- rng_aimg _ => exact RIMG
         | |- @eq word _ _ => reflexivity
         | |- rng _ _ (_ - _) => rewrite unsigned_lit by (zrg_clear ltac:(clear -SPR CEIL LO); lia); eapply rng_sub'; [exact RSTK|]; zrg_clear ltac:(clear -SPR CEIL LO); lia
         | |- (_ + 8 * _) mod 4096 = 0 => ub NRM; ub PAL; zrg_clear ltac:(clear -Y Y0 NSR); Z.div_mod_to_equations; lia
         end.
    all: try (unfold AIMG_HI; rewrite ?unsigned_lit by (zrg_clear ltac:(clear -SPR CEIL LO); lia); zrg_clear ltac:(clear
      -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF); zlia).
    { intros r RNG'' ms' NE R0 RCE. eapply UNR2; [exact NE | exact R0 | exact RCE]. }
    intros RNG'' mc q0 q1 q2 b1 b2 b3 b4 b5 b6 b7 q3 q4 q5 q6 PM.
    destruct PM as (FPLE2 & PCE & MUc & WMc & MIc & STc & ZC & RPC & RSPC & BW2 & RCc).
    rewrite unsigned_lit in MUc, STc by (zrg_clear ltac:(clear -SPR CEIL LO); lia).
    xport FR MUc WMc ltac:(zrg_clear ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb
      AHIc AHId ACE MSB SH1 SH2); p4_dlia).
    xport I64 MUc WMc ltac:(zrg_clear ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb
      AHIc AHId ACE MSB SH1 SH2); p4_dlia).
    xport INS MUc WMc ltac:(zrg_clear ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb
      AHIc AHId ACE MSB SH1 SH2); p4_dlia).
    xport SRT MUc WMc ltac:(zrg_clear ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb
      AHIc AHId ACE MSB SH1 SH2); p4_dlia).
    xport JST MUc WMc ltac:(zrg_clear ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb
      AHIc AHId ACE MSB SH1 SH2); p4_dlia).
    xport JBS MUc WMc ltac:(zrg_clear ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb
      AHIc AHId ACE MSB SH1 SH2); p4_dlia).
    xport MTX MUc WMc ltac:(zrg_clear ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb
      AHIc AHId ACE MSB SH1 SH2); p4_dlia).
    xport JGL MUc WMc ltac:(zrg_clear ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb
      AHIc AHId ACE MSB SH1 SH2); p4_dlia).
    xport ZH MUc WMc ltac:(ub DAP; zrg_clear ltac:(clear -Y SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI
      AHIa AHIb AHIc AHId ACE MSB); p4_dlia).
    lazymatch type of MUr with munch ?Wr ?ma ?mb =>
      assert (MUr2 : munch Wr ma mc) by (eapply munch_trans; [exact MUr | eapply munch_weaken; [| exact MUc]; unfold sub_fp; cbn [outside]; zrg_clear ltac:(clear -CWF); intros q Hq; lia]);
      assert (WMr2 : wmono segs ma mc) by (eapply wmono_trans; [exact WMr | exact WMc]) end.
    clear MUr WMr. rename MUr2 into MUr. rename WMr2 into WMr.
    lazymatch type of MUA with munch ?Wa ?ma ?mb =>
      assert (MUA2 : munch Wa ma mc) by (eapply munch_trans; [exact MUA | eapply munch_weaken; [| exact MUc]; unfold sub_fp; cbn [outside]; zrg_clear ltac:(clear -CWF); intros q Hq; lia]);
      assert (WMA2 : wmono segs ma mc) by (eapply wmono_trans; [exact WMA | exact WMc]) end.
    clear MUA WMA MUc WMc. rename MUA2 into MUA. rename WMA2 into WMA.
    apply (rng_fp_le _ _ _ _ FPLE2) in RIMG. apply (rng_fp_le _ _ _ _ FPLE2) in RSTK. apply (rng_fp_le _ _ _ _ FPLE2) in RCH.
    apply (rng_fp_le _ _ _ _ FPLE2) in RSCH. apply (rng_fp_le _ _ _ _ FPLE2) in RPA.
    iprefix.
    ret_norm.
    step.
    step. step.
    step. zstep.
    step.
    step.
    lazymatch type of ZC with rw_cells _ ?mq _ _ =>
      change (fill_at mq (PA + 8 * nres) 131072 0) in ZC;
      destruct (ZH_fill_split mq (PA + 8 * nres) 8 (131072 - 8) 0 ZC ltac:(clear; zlia) ltac:(clear; zlia)) as [ZC8 ZCR]
        end.
    clear ZC. unfold fill_at in ZC8, ZCR.
    assert (RPS : rng RNG'' (PA + 8 * nres) 8) by (eapply rng_sub'; [exact RPC|]; clear; lia).
    eapply evtF_cut.
    { eapply (large_tail_spec RNG'' (bv_unsigned sp)); try eass_fast.
      all: try reflexivity.
      all: try (ub DAP; atop_facts; zrg_clear ltac:(clear -Y CEIL LO SPR NSR NRB0 CWF PCE); lia). }
    cbv beta. intros ms9 PT. unfold large_tail_post in PT.
    destruct PT as (u0 & u1 & u2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m9 & -> & MU9 & WM9 & MI9 & ST9 & ZH9 & INS9 & SRT9 & JST9 & JBS9 & MTX9 & JGL9 & PAS9).
    apply evtF_done. rewrite Z_to_bv_bv_unsigned.
    lazymatch type of MUr with munch ?Wr ?ma ?mb =>
      assert (MUr9 : munch Wr ma m9) by (eapply munch_trans; [exact MUr | eapply munch_weaken; [| exact MU9]; unfold sub_fp; cbn [outside]; zrg_clear ltac:(clear -CWF); intros q Hq; lia]);
      assert (WMr9 : wmono segs ma m9) by (eapply wmono_trans; [exact WMr | exact WM9]) end.
    clear MUr WMr. rename MUr9 into MUr. rename WMr9 into WMr.
    carry ZP MUr WMr ltac:(ub DAP; zrg_clear ltac:(clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB NSR NRB0 CWF);
      p4_dlia).
    carry ZU MUr WMr ltac:(ub DAP; zrg_clear ltac:(clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB NSR NRB0 CWF);
      p4_dlia).
    carry STATS MUr WMr ltac:(ub DAT; ub DPT; rewrite ?upd_length, ?LSJ; zrg_clear ltac:(clear -Y Y0 SPR CEIL LO ACE AHI
      AHIa AHIb AHIc AHId MSB NSR NRB0 CWF T0 T1 PA0 PA0a PA0b PA0c PA0d PA1 TIC); p4_dlia).
    carry POST MUr WMr ltac:(zrg_clear ltac:(clear -SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB SH1 SH2 SH4 NSR NRB0 CWF
      PA0 PA0a PA0b PA0c PA0d ASD ASDa ASDb); p4_dlia).
    carry SHU MUr WMr ltac:(zrg_clear ltac:(clear -SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB MSR SH1 SH2 SH4 NSR NRB0
      CWF PA0 PA0a PA0b PA0c PA0d SZP K0 ASD ASDa ASDb); Z.div_mod_to_equations; p4_dlia).
    carry POST0 MUr WMr ltac:(rewrite SH5; ub MSM; zrg_clear ltac:(clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB
      MSR SH1 SH2 SH4 NSR NRB0 CWF PA0 PA0a PA0b PA0c PA0d SZP SZ8 K0 ASD ASDa ASDb); Z.div_mod_to_equations; p4_dlia).
    xport ZCR MU9 WM9 ltac:(ub DAP; zrg_clear ltac:(clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB NSR NRB0 CWF
      PA0 PA0a PA0b PA0c PA0d PA1); p4_dlia).
    assert (MUF : munch [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp); (a, a + ms); (shad a, shad a + ms / 8);
                         ((AINSTANCE + 0x70), (AINSTANCE + 0x2d0)); (t + 2800, t + 3168);
                         (PA + 8 * nres, PA + 8 * nres + 8); (PA + 8 * nres, PA + 8 * nres + CW)]%Z m m9).
    { eapply munch_trans; [exact MUA|]. eapply munch_weaken; [| exact MU9]. unfold sub_fp. cbn [outside]. zrg_clear ltac:(clear -MSB CWF). intros q Hq. lia. }
    assert (WMF : wmono segs m m9) by (eapply wmono_trans; [exact WMA | exact WM9]).
    eapply (KONT2 a RNG'' m9); [exact HFR | reflexivity |].
    unfold large_post. cbv zeta. change (needed_size n) with size. change (sec_map_size n) with ms.
    split; [eapply fp_le_trans; [exact FPLE| exact FPLE2]|]. split; [exact BW2|]. split; [exact AAL|]. split; [exact AHI0|]. split; [atop_facts; exact ACE|].
    split; [eapply munch_weaken; [| exact MUF]; unfold sub_fp; cbn [outside]; zrg_clear ltac:(clear -CWF); intros q Hq; lia|]. split; [exact WMF|]. split; [exact MI9|]. split; [exact ST9|].
    split. { apply (proj2 (rw_cells_app segs m9 a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 nres)] [CB _ _])).
             split; [exact ZH9|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. exact ZP. }
    split; [exact ZU|].
    split; [exact POST|]. split; [exact SHU|]. split; [unfold fill_at; rewrite <- SH5; exact POST0|].
    split; [exact RCH|]. split; [exact RSCH|].
    split; [exact INS9|]. split; [exact SRT9|]. split; [exact JST9|]. split; [exact JBS9|]. split; [exact MTX9|]. split; [exact JGL9|].
    split; [eexists; split; [exact STATS| rewrite !upd_length; exact LSJ]|].
    split; [exact PAS9|].
    split; [right; split; [reflexivity|]; split; [reflexivity|]; split; [exact ZCR| exact RPC]|].
    split; [zrg_clear ltac:(clear -CWF); lia|].
    eapply (large_cells_frame ctx t PA m m9); [exact LC | exact MUF | exact WMF | exact CXI |].
    ub DAC. ub DPC. ub CT2. unfold AIMG_HI, AIMG_LO. zrg_clear ltac:(clear -Y Y0 Y1 SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE CX0 CX1 PA0 PA0a PA0b PA0c PA0d PA1 SH1 SH2 MSB T0 T1 NSR NRB0 CWF CXI TIC CBND CBNDa CBNDb TBND TBNDa TBNDb ZOD_0 ZOD_1 ZOD_2 ZOD_3 ZOD_4 ZOD_5 ZOD_6 ZOD_7 ZOD_8 ZOD_9).
    repeat (apply Forall_cons; [cbn [fst snd]; first [right; lia | left; lia] |]). apply Forall_nil.
  -
    assert (ECW0 : CW = 0) by (ub ECW; destruct (Z.eqb_spec nsec nres) as [E|E]; [exfalso; exact (KQ E) | exact Y]).
    clear CWF. assert (CWF : CW = 0 /\ nres <= 1048576) by (split; [exact ECW0| exact NRB0]).
    specialize (JSL2 ltac:(zrg_clear ltac:(clear -KQ NSR); lia)).
    xport JSL2 MUq WMq ltac:(ub DAP; zrg_clear ltac:(clear -Y SPR CEIL LO NSR NRB0 CWF PA0 PA0a PA0b PA0c PA0d PA1 AHI
      AHIa AHIb AHIc AHId ACE MSB KQ); p4_dlia). clear MUq WMq.
    assert (RPS : rng RNG' (PA + 8 * nsec) 8) by (eapply rng_sub'; [exact RPA|]; zrg_clear ltac:(clear -KQ NSR); lia).
    eapply evtF_cut.
    { eapply (large_tail_spec RNG' (bv_unsigned sp)); try eass_fast.
      all: try reflexivity.
      all: try (ub DAP; zrg_clear ltac:(clear -Y CEIL LO SPR NSR NRB0 CWF KQ); lia). }
    cbv beta. intros ms9 PT. unfold large_tail_post in PT.
    destruct PT as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m9 & -> & MU9 & WM9 & MI9 & ST9 & ZH9 & INS9 & SRT9 & JST9 & JBS9 & MTX9 & JGL9 & PAS9).
    apply evtF_done. rewrite Z_to_bv_bv_unsigned.
    lazymatch type of MUr with munch ?Wr ?ma ?mb =>
      assert (MUr9 : munch Wr ma m9) by (eapply munch_trans; [exact MUr | eapply munch_weaken; [| exact MU9]; unfold sub_fp; cbn [outside]; zrg_clear ltac:(clear -CWF); intros q Hq; lia]);
      assert (WMr9 : wmono segs ma m9) by (eapply wmono_trans; [exact WMr | exact WM9]) end.
    clear MUr WMr. rename MUr9 into MUr. rename WMr9 into WMr.
    carry ZP MUr WMr ltac:(ub DAP; zrg_clear ltac:(clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB NSR NRB0 CWF);
      p4_dlia).
    carry ZU MUr WMr ltac:(ub DAP; zrg_clear ltac:(clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB NSR NRB0 CWF);
      p4_dlia).
    carry STATS MUr WMr ltac:(ub DAT; ub DPT; rewrite ?upd_length, ?LSJ; zrg_clear ltac:(clear -Y Y0 SPR CEIL LO ACE AHI
      AHIa AHIb AHIc AHId MSB NSR NRB0 CWF T0 T1 PA0 PA0a PA0b PA0c PA0d PA1 TIC); p4_dlia).
    carry POST MUr WMr ltac:(zrg_clear ltac:(clear -SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB SH1 SH2 SH4 NSR NRB0 CWF
      PA0 PA0a PA0b PA0c PA0d ASD ASDa ASDb); p4_dlia).
    carry SHU MUr WMr ltac:(zrg_clear ltac:(clear -SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB MSR SH1 SH2 SH4 NSR NRB0
      CWF PA0 PA0a PA0b PA0c PA0d SZP K0 ASD ASDa ASDb); Z.div_mod_to_equations; p4_dlia).
    carry POST0 MUr WMr ltac:(rewrite SH5; ub MSM; zrg_clear ltac:(clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB
      MSR SH1 SH2 SH4 NSR NRB0 CWF PA0 PA0a PA0b PA0c PA0d SZP SZ8 K0 ASD ASDa ASDb); Z.div_mod_to_equations; p4_dlia).
    assert (MUF : munch [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp); (a, a + ms); (shad a, shad a + ms / 8);
                         ((AINSTANCE + 0x70), (AINSTANCE + 0x2d0)); (t + 2800, t + 3168);
                         (PA + 8 * nsec, PA + 8 * nsec + 8); (PA + 8 * nres, PA + 8 * nres + CW)]%Z m m9).
    { eapply munch_trans; [exact MUA|]. eapply munch_weaken; [| exact MU9]. unfold sub_fp. cbn [outside]. zrg_clear ltac:(clear -MSB CWF). intros q Hq. lia. }
    assert (WMF : wmono segs m m9) by (eapply wmono_trans; [exact WMA | exact WM9]).
    eapply (KONT1 a RNG' m9); [exact HFR | exact KQ |].
    unfold large_post. cbv zeta. change (needed_size n) with size. change (sec_map_size n) with ms.
    split; [exact FPLE|]. split; [exact BW|]. split; [exact AAL|]. split; [exact AHI0|]. split; [atop_facts; exact ACE|].
    split; [eapply munch_weaken; [| exact MUF]; unfold sub_fp; cbn [outside]; zrg_clear ltac:(clear -CWF); intros q Hq; lia|]. split; [exact WMF|]. split; [exact MI9|]. split; [exact ST9|].
    split. { apply (proj2 (rw_cells_app segs m9 a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 nsec)] [CB _ _])).
             split; [exact ZH9|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. exact ZP. }
    split; [exact ZU|].
    split; [exact POST|]. split; [exact SHU|]. split; [unfold fill_at; rewrite <- SH5; exact POST0|].
    split; [exact RCH|]. split; [exact RSCH|].
    split; [exact INS9|]. split; [exact SRT9|]. split; [exact JST9|]. split; [exact JBS9|]. split; [exact MTX9|]. split; [exact JGL9|].
    split; [eexists; split; [exact STATS| rewrite !upd_length; exact LSJ]|].
    split; [exact PAS9|].
    split; [left; split; [exact KQ| reflexivity]|].
    split; [exact NRB0|].
    eapply (large_cells_frame ctx t PA m m9); [exact LC | exact MUF | exact WMF | exact CXI |].
    ub DAC. ub DPC. ub CT2. unfold AIMG_HI, AIMG_LO. zrg_clear ltac:(clear -Y Y0 Y1 SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE CX0 CX1 PA0 PA0a PA0b PA0c PA0d PA1 SH1 SH2 MSB T0 T1 NSR NRB0 CWF CXI TIC CBND CBNDa CBNDb TBND TBNDa TBNDb ZOD_0 ZOD_1 ZOD_2 ZOD_3 ZOD_4 ZOD_5 ZOD_6 ZOD_7 ZOD_8 ZOD_9).
    repeat (apply Forall_cons; [cbn [fst snd]; first [right; lia | left; lia] |]). apply Forall_nil.
  Unshelve. all: try (apply ZNR; right; lia).
Qed.
End CANSEC2.
End ZPORT.
