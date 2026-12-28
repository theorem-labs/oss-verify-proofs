(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: uchain named from its one definition in lib/A/Prog/AGen.v; asan_inited_spec,
   get_current_thread_spec, stack_top_spec, stack_bottom_spec, uwf_loop, unwind_fast_spec, unwind_impl_spec,
   unwind_fast_spec0, unwind_impl_spec0 of F_aunwind.v, F_aunwind2.v restated for any image and code address (9
   functions stepped by the shared step from code hypotheses; 15 per-build addresses as section variables with range
   facts); uchain_frame copied over the image variable; asan_inited_spec in a section of its own, over the code and
   range facts of AsanInited only (other walks call it), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aunwind.v (lines 17-463: its
   definitions, tactics and lemmas, asan_inited_spec, get_current_thread_spec, stack_top_spec, stack_bottom_spec,
   uwf_loop, unwind_fast_spec, unwind_impl_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aunwind2.v (lines 17-153: its
   definitions, tactics and lemmas, unwind_fast_spec0, unwind_impl_spec0 among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v (lines 153-170: uchain_frame),
   at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that load the ASan image (AsanW/AImg,
   AsanW/AProto, AsanW/ABase, AsanW/AKit) dropped, so that this file loads no image; imported at their places: the
   modules AImg, AProto, ABase, AKit of AsanW/KitCore; the module ZAKit of zshared/KitCore (which hold the names this
   file used from them) and Spec/AsanEmbed, Prog/ATypes (which they exported); required there: LibA/SysStepF, Prog/AGen
   (which they loaded, for the same effects); after the imports, a Local redefinition of zify_pre_extra as atop_facts,
   as the global one of AsanW/AImg (no longer loaded here) did; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section
   variables on 11 section lemmas; closing theorems asan_inited_c_w, get_current_thread_c_w, stack_top_c_w,
   stack_bottom_c_w, unwind_fast_spec_c_w, unwind_fast_spec0_c_w, unwind_impl_spec_c_w, unwind_impl_spec0_c_w (the
   contracts over the family's symbol record). *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega
   and from asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same
   tactic bodies as before; the redefinition of zify_pre_extra in AsanW/AImg.v is Local now. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* UnwQShared.v (shared walk): the proofs hold for any image [segs] and base addresses [za_inited] to [za_tss], one for
   each function, where the code hypotheses hold; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Import AsanW.KitCore.AImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import AsanEmbed.
Import AsanW.KitCore.AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require AGen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import ATypes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require _ZN6__asan10AsanInitedEv_c
  _ZN6__asan16GetCurrentThreadEv_c _ZN6__asan10AsanThread9stack_topEv_c _ZN6__asan10AsanThread12stack_bottomEv_c
  _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_c _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_c.
Import AsanW.KitCore.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import AsanW.KitCore.AKit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require KitCore.
Import zshared.KitCore.ZAKitQ zshared.KitCore.ZAKit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import SymTab SymCall SymRet SymAcc SymStore.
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
Local Ltac zify_pre_extra ::= atop_facts.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition _ZN6__asan10AsanInitedEv_items (d_0 : Z) : list item := [IA 10 d_0; IL (load_word 0 10 10) d_0 4; IW 0x0230000f; IW 0xfff50513; IW 0x00153513; IW 0x00008067].
Definition _ZN6__asan16GetCurrentThreadEv_items (s__ZN6__asan10AsanTSDGetEv : Z) : list item := [IW 0xff010113; IW 0x00113423; IJ 1 s__ZN6__asan10AsanTSDGetEv; IW 0x00050463; IW 0x09853503; IW 0x00813083;
   IW 0x01010113; IW 0x00008067].
Definition _ZN6__asan10AsanThread9stack_topEv_items : list item := [IW 0x02850583; IW 0x0230000f; IW 0x02058c63; IW 0xff010113; IW 0x02053603; IW 0x01853583; IW 0x00f10693;
   IW 0x00c6b633; IW 0xfff64613; IW 0x00b6b6b3; IW 0x00d67633; IW 0x01010113; IW 0x00061463; IW 0x00853583;
   IW 0x00058513; IW 0x00008067; IW 0x00853583; IW 0x01053503; IW 0x00b53533; IW 0x40a00533; IW 0x00b57533;
   IW 0x00008067].
Definition _ZN6__asan10AsanThread12stack_bottomEv_items : list item := [IW 0x02850583; IW 0x0230000f; IW 0x02058c63; IW 0xff010113; IW 0x02053583; IW 0x01853603; IW 0x00f10693;
   IW 0x00b6b733; IW 0xfff74713; IW 0x00c6b633; IW 0x00c77633; IW 0x01010113; IW 0x00061463; IW 0x01053583;
   IW 0x00058513; IW 0x00008067; IW 0x00853583; IW 0x01053503; IW 0x00b535b3; IW 0x40b005b3; IW 0x00a5f533;
   IW 0x00008067].
Definition _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_items (d_56 c_112 d_292 d_296 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_328 : Z) : list item := [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
   IW 0x01513423; IW 0x01613023; IW 0x00068493; IW 0x02079413; IW 0x00100693; IW 0x02045413; IW 0x0ef6f863;
   IA 13 d_56; IL (load_word 3 18 13) d_56 4; IW 0x00093683; IW 0x00068e63; IW 0x00100793; IW 0x00c4d813;
   IW 0x00f52423; IW 0x00b53823; IW 0x04081463; IW 0x0a00006f; IW 0x00058a13; IW 0x00050993; IW 0x00060a93;
   IW 0x00070b13; IJ 1 c_112; IW 0x000b0713; IW 0x000a8613; IW 0x000a0593; IW 0x00050693; IW 0x00098513;
   IW 0x00d93023; IW 0x00100793; IW 0x00c4d813; IW 0x00f9a423; IW 0x0149b823; IW 0x06080063; IW 0x0a977263;
   IW 0x04c77c63; IW 0xff048493; IW 0x04967863; IW 0x00767713; IW 0x04071463; IW 0x01050713; IW 0x00100793;
   IW 0x0287fe63; IW 0xff863803; IW 0x02d86a63; IW 0x00b80c63; IW 0x00379893; IW 0x00178793; IW 0x011708b3;
   IW 0x00f52423; IW 0x0108b023; IW 0xff063803; IW 0x01067a63; IW 0x00987863; IW 0x00787893; IW 0x00080613;
   IW 0xfc0884e3; IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03;
   IW 0x00813a83; IW 0x00013b03; IW 0x04010113; IW 0x00008067; IA 10 d_292; IA 12 d_296; IW 0x06400593;
   IL (addi_word 10 10) d_292 12; IL (addi_word 12 12) d_296 12; IW 0x00200713; IW 0x00040693;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_292; IA 11 d_328; IL (addi_word 10 10) d_292 8;
   IL (addi_word 12 11) d_328 8; IW 0x04e00593; IW 0x00048693; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy].
Definition _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_items (s__ZN6__asan10AsanInitedEv s__ZN6__asan16GetCurrentThreadEv s__ZN6__asan10AsanThread9stack_topEv s__ZN6__asan10AsanThread12stack_bottomEv s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb : Z) : list item := [IW 0xfb010113; IW 0x04113423; IW 0x04813023; IW 0x02913c23; IW 0x03213823; IW 0x03313423; IW 0x03413023;
   IW 0x01513c23; IW 0x01613823; IW 0x01713423; IW 0x01813023; IW 0x00078493; IW 0x00070a93; IW 0x00068a13;
   IW 0x00060413; IW 0x00058913; IW 0x00050993; IW 0x00052423; IJ 1 s__ZN6__asan10AsanInitedEv; IW 0x0c050a63;
   IJ 1 s__ZN6__asan16GetCurrentThreadEv; IW 0x04050a63; IW 0x7ff50c13; IW 0x461c4583; IW 0x00100613;
   IW 0x46cc00a3; IW 0x0a059a63; IW 0x00050b93; IJ 1 s__ZN6__asan10AsanThread9stack_topEv; IW 0x00050b13;
   IW 0x000b8513; IJ 1 s__ZN6__asan10AsanThread12stack_bottomEv; IW 0x00050813; IW 0x060a8c63; IW 0x00100893;
   IW 0x00098513; IW 0x00048593; IW 0x00090613; IW 0x00040693; IW 0x00000713; IW 0x000b0793; IW 0x0740006f;
   IW 0x060a9c63; IW 0x00098513; IW 0x00048593; IW 0x00090613; IW 0x00040693; IW 0x000a0713; IW 0x00000793;
   IW 0x00000813; IW 0x00000893; IW 0x04813083; IW 0x04013403; IW 0x03813483; IW 0x03013903; IW 0x02813983;
   IW 0x02013a03; IW 0x01813a83; IW 0x01013b03; IW 0x00813b83; IW 0x00013c03; IW 0x05010113;
   IJ 0 s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb; IW 0x00098513; IW 0x00048593; IW 0x00090613;
   IW 0x00040693; IW 0x000a0713; IW 0x000b0793; IW 0x00000893;
   IJ 1 s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb; IW 0x460c00a3; IW 0x04813083; IW 0x04013403;
   IW 0x03813483; IW 0x03013903; IW 0x02813983; IW 0x02013a03; IW 0x01813a83; IW 0x01013b03; IW 0x00813b83;
   IW 0x00013c03; IW 0x05010113; IW 0x00008067].
Definition _ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_items (s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj : Z) : list item := [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
   IW 0x01513423; IW 0x00058413; IW 0x0015b593; IW 0x7ff50293; IW 0xfff58593; IW 0x00d5f333; IW 0x00100593;
   IW 0x0062b4a3; IW 0x00b40863; IW 0x02041c63; IW 0x00052423; IW 0x00c0006f; IW 0x00b52423; IW 0x00c53823;
   IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x00813a83;
   IW 0x04010113; IW 0x00008067; IW 0x06089463; IW 0x00068493; IW 0x00078913; IW 0x00080993; IW 0x00050a93;
   IW 0x00060a13; IW 0x00060593; IW 0x02070063; IW 0x00070613; IW 0x00040693;
   IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj; IW 0x008aa583; IW 0x00200713; IW 0x00b77e63;
   IW 0xfa5ff06f; IW 0x00040613; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj; IW 0x008aa583;
   IW 0x00200713; IW 0xf8b768e3; IW 0x000a8513; IW 0x00098813; IW 0x00090793; IW 0x000a0613; IW 0x00048693;
   IW 0xf685fce3; IW 0x00060593; IW 0x00068613; IW 0x00078693; IW 0x00080713; IW 0x00040793; IW 0x03813083;
   IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x00813a83; IW 0x04010113;
   IJ 0 s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj].
Definition _ZN6__asan10AsanTSDGetEv_items (d_0 s_tss_get d_32 d_36 s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z) : list item := [IA 10 d_0; IL (addi_word 10 10) d_0 4; IW 0x00054583; IW 0x00058663; IW 0x00452503; IJ 0 s_tss_get;
   IW 0xff010113; IW 0x00113423; IA 10 d_32; IA 11 d_36; IL (addi_word 10 10) d_32 8; IL (addi_word 12 11) d_36 8;
   IW 0x08600593; IW 0x00000693; IW 0x00000713; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy].
Definition tss_get_items : list item := [IW 0x00020593; IW 0xfa85b583; IW 0x02051513; IW 0x01d55513; IW 0x00a58533; IW 0x00053503; IW 0x00008067].
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section INITED.
Variable segs : list Segment.
Variable za_inited : Z.
Variable AINITED : Z.
Hypothesis ZCA_inited : code_at segs za_inited (fill za_inited (_ZN6__asan10AsanInitedEv_items AINITED)).
Hypothesis ZOK_inited : items_okb za_inited 0 (_ZN6__asan10AsanInitedEv_items AINITED) = true.
Hypothesis ZRG_AINITED : (0x10000 <= AINITED /\ AINITED + 0x1000 <= 0x5f7000)%Z.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za_inited, AINITED, ZCA_inited, ZOK_inited,
  ZRG_AINITED) as ZU; clear ZU.
Local Ltac StepF.step ::= mpc; pcnorm; with_code ltac:(fun CA OK => pcnorm; first [ sstep8_1 CA OK | zswap; sstep8_1 CA
  OK ]).
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN6__asan10AsanInitedEv_items : simpl never.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
Lemma asan_inited_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  rw_cells segs m AINITED [C1 (Z_to_bv 8 1)] ->
  rng_aimg RNG ->
  evtF segs RNG (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_inited + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_inited AINITED ZCA_inited ZOK_inited ZRG_AINITED. ltac2:(PinC.pin_clear [@segs; @za_inited;
  @AINITED; @ZCA_inited; @ZOK_inited; @ZRG_AINITED; @za_gct; @za_stop; @za_sbot; @za_ufast; @za_uimpl; @za_unw; @za_tsd;
  @za_tss; @c_112_ufast; @d_292_ufast; @d_296_ufast; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast; @d_328_ufast;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw; @d_32_tsd; @d_36_tsd; @GOT_PGSZ; @ATSDI; @APGSZ; @ATP88;
  @ATSD; @ZCA_gct; @ZOK_gct; @ZCA_stop; @ZOK_stop; @ZCA_sbot; @ZOK_sbot; @ZCA_ufast; @ZOK_ufast; @ZCA_uimpl; @ZOK_uimpl;
  @ZCA_unw; @ZOK_unw; @ZCA_tsd; @ZOK_tsd; @ZCA_tss; @ZOK_tss; @ZRG_GOT_PGSZ; @ZRG_ATSDI; @ZRG_APGSZ; @ZRG_ATP88;
  @ZRG_ATSD]). zport_use.
  intros until m. intros INI RIMG.
  do 6 step. apply evtF_done. reflexivity.
Qed.
End CANSEC1.
End INITED.

Section ZPORT.
Variable segs : list Segment.
Variable za_inited : Z.
Variable za_gct : Z.
Variable za_stop : Z.
Variable za_sbot : Z.
Variable za_ufast : Z.
Variable za_uimpl : Z.
Variable za_unw : Z.
Variable za_tsd : Z.
Variable za_tss : Z.
Variable c_112_ufast : Z.
Variable d_292_ufast : Z.
Variable d_296_ufast : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast : Z.
Variable d_328_ufast : Z.
Variable s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw : Z.
Variable s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw : Z.
Variable d_32_tsd : Z.
Variable d_36_tsd : Z.
Variable GOT_PGSZ : Z.
Variable ATSDI : Z.
Variable AINITED : Z.
Variable APGSZ : Z.
Variable ATP88 : Z.
Variable ATSD : Z.
Hypothesis ZCA_inited : code_at segs za_inited (fill za_inited (_ZN6__asan10AsanInitedEv_items AINITED)).
Hypothesis ZOK_inited : items_okb za_inited 0 (_ZN6__asan10AsanInitedEv_items AINITED) = true.
Hypothesis ZCA_gct : code_at segs za_gct (fill za_gct (_ZN6__asan16GetCurrentThreadEv_items za_tsd)).
Hypothesis ZOK_gct : items_okb za_gct 0 (_ZN6__asan16GetCurrentThreadEv_items za_tsd) = true.
Hypothesis ZCA_stop : code_at segs za_stop (fill za_stop _ZN6__asan10AsanThread9stack_topEv_items).
Hypothesis ZOK_stop : items_okb za_stop 0 _ZN6__asan10AsanThread9stack_topEv_items = true.
Hypothesis ZCA_sbot : code_at segs za_sbot (fill za_sbot _ZN6__asan10AsanThread12stack_bottomEv_items).
Hypothesis ZOK_sbot : items_okb za_sbot 0 _ZN6__asan10AsanThread12stack_bottomEv_items = true.
Hypothesis ZCA_ufast : code_at segs za_ufast (fill za_ufast (_ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_items GOT_PGSZ c_112_ufast d_292_ufast d_296_ufast s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast d_328_ufast)).
Hypothesis ZOK_ufast : items_okb za_ufast 0 (_ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_items GOT_PGSZ c_112_ufast d_292_ufast d_296_ufast s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast d_328_ufast) = true.
Hypothesis ZCA_uimpl : code_at segs za_uimpl (fill za_uimpl (_ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_items za_inited za_gct za_stop za_sbot za_unw)).
Hypothesis ZOK_uimpl : items_okb za_uimpl 0 (_ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_items za_inited za_gct za_stop za_sbot za_unw) = true.
Hypothesis ZCA_unw : code_at segs za_unw (fill za_unw (_ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_items s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw za_ufast)).
Hypothesis ZOK_unw : items_okb za_unw 0 (_ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_items s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw za_ufast) = true.
Hypothesis ZCA_tsd : code_at segs za_tsd (fill za_tsd (_ZN6__asan10AsanTSDGetEv_items ATSDI za_tss d_32_tsd d_36_tsd s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast)).
Hypothesis ZOK_tsd : items_okb za_tsd 0 (_ZN6__asan10AsanTSDGetEv_items ATSDI za_tss d_32_tsd d_36_tsd s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast) = true.
Hypothesis ZCA_tss : code_at segs za_tss (fill za_tss tss_get_items).
Hypothesis ZOK_tss : items_okb za_tss 0 tss_get_items = true.
Hypothesis ZRG_GOT_PGSZ : (0x10000 <= GOT_PGSZ /\ GOT_PGSZ + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_ATSDI : (0x10000 <= ATSDI /\ ATSDI + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_AINITED : (0x10000 <= AINITED /\ AINITED + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_APGSZ : (0x10000 <= APGSZ /\ APGSZ + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_ATP88 : (0x10000 <= ATP88 /\ ATP88 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_ATSD : (0x10000 <= ATSD /\ ATSD + 0x1000 <= 0x5f7000)%Z.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za_inited, za_gct, za_stop, za_sbot, za_ufast, za_uimpl, za_unw, za_tsd, za_tss, c_112_ufast, d_292_ufast, d_296_ufast, s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast, d_328_ufast, s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw, s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw, d_32_tsd, d_36_tsd, GOT_PGSZ, ATSDI, AINITED, APGSZ, ATP88, ATSD, ZCA_inited, ZOK_inited, ZCA_gct, ZOK_gct, ZCA_stop, ZOK_stop, ZCA_sbot, ZOK_sbot, ZCA_ufast, ZOK_ufast, ZCA_uimpl, ZOK_uimpl, ZCA_unw, ZOK_unw, ZCA_tsd, ZOK_tsd, ZCA_tss, ZOK_tss, ZRG_GOT_PGSZ, ZRG_ATSDI, ZRG_AINITED, ZRG_APGSZ, ZRG_ATP88, ZRG_ATSD) as ZU; clear ZU.
Local Ltac zstep ::= mpc; pcnorm; with_code ltac:(fun CA OK => first [ sstep8c CA OK | zswap; sstep8c CA OK ]).
Local Ltac StrwF.cur_mem_addr ::= with_code ltac:(fun CA OK => sym_cur_mem_addr CA).
Local Ltac StepF.step ::= mpc; pcnorm; with_code ltac:(fun CA OK => pcnorm; first [ sstep8_1 CA OK | zswap; sstep8_1 CA OK ]).
Local Ltac if_lit ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ assert_fails (idtac; match c with context [?x] => is_var x end);
            let v := eval vm_compute in c in replace c with v by (vm_compute; reflexivity); cbv iota; pcnorm
          | let K := fresh "ZK" in destruct c eqn:K; zify_cond K; try (exfalso; lia); pcnorm ]
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => idtac
  end.
Local Ltac if_false ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    replace c with false; [cbv iota | symmetry; solve_cond ..] end.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN6__asan10AsanInitedEv_items : simpl never.
Local Arguments _ZN6__asan16GetCurrentThreadEv_items : simpl never.
Local Arguments _ZN6__asan10AsanThread9stack_topEv_items : simpl never.
Local Arguments _ZN6__asan10AsanThread12stack_bottomEv_items : simpl never.
Local Arguments _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_items : simpl never.
Local Arguments _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_items : simpl never.
Local Arguments _ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_items : simpl never.
Local Arguments _ZN6__asan10AsanTSDGetEv_items : simpl never.
Local Arguments tss_get_items : simpl never.
Local Notation uchain := (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AGen.T_uchain.uchain segs).
Local Notation uc_stop := (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AGen.T_uchain.uc_stop segs).
Local Notation uc_lowpc := (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AGen.T_uchain.uc_lowpc segs).
Local Notation uc_step := (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AGen.T_uchain.uc_step segs).

Lemma uchain_frame : forall m m' top pc prev frame k tr,
  uchain m top pc prev frame k tr ->
  (forall a, frame - 16 <= a < top -> m' (wa a) = m (wa a)) ->
  uchain m' top pc prev frame k tr.
Proof using segs. ltac2:(PinC.pin_clear [@segs; @za_inited; @AINITED; @ZCA_inited; @ZOK_inited; @ZRG_AINITED; @za_gct;
  @za_stop; @za_sbot; @za_ufast; @za_uimpl; @za_unw; @za_tsd; @za_tss; @c_112_ufast; @d_292_ufast; @d_296_ufast;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast; @d_328_ufast;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw; @d_32_tsd; @d_36_tsd; @GOT_PGSZ; @ATSDI; @APGSZ; @ATP88;
  @ATSD; @ZCA_gct; @ZOK_gct; @ZCA_stop; @ZOK_stop; @ZCA_sbot; @ZOK_sbot; @ZCA_ufast; @ZOK_ufast; @ZCA_uimpl; @ZOK_uimpl;
  @ZCA_unw; @ZOK_unw; @ZCA_tsd; @ZOK_tsd; @ZCA_tss; @ZOK_tss; @ZRG_GOT_PGSZ; @ZRG_ATSDI; @ZRG_APGSZ; @ZRG_ATP88;
  @ZRG_ATSD]).
  intros m m' top pc prev frame k tr H. induction H as [prev frame k Hn | prev frame k fp ra H1 H2 H3 H4 B1 B2 Hra | prev frame k fp ra tr H1 H2 H3 H4 B1 B2 Hra Hfp HC IH]; intros HM.
  - apply uc_stop. exact Hn.
  - eapply uc_lowpc; eauto.
    + destruct B1 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi). unfold mrd. rewrite HM; [reflexivity|]. rewrite length_le8 in Hi. lia.
    + destruct B2 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi). unfold mrd. rewrite HM; [reflexivity|]. rewrite length_le8 in Hi. lia.
  - eapply uc_step; eauto.
    + destruct B1 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi). unfold mrd. rewrite HM; [reflexivity|]. rewrite length_le8 in Hi. lia.
    + destruct B2 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi). unfold mrd. rewrite HM; [reflexivity|]. rewrite length_le8 in Hi. lia.
    + destruct (Z_lt_le_dec frame fp) as [LT|GE].
      * apply IH. intros a Ha. apply HM. lia.
      *
        inversion HC; subst; [apply uc_stop; assumption | exfalso; lia | exfalso; lia].
Qed.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.



Section CANSEC1. Context {rc : runConstT}.
Lemma get_current_thread_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (ctx t lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 16 ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (ATP88 + 0x58) ->
  rw_cells segs m ATSDI [C1 (Z_to_bv 8 1)] ->
  rw_cells segs m (ATSDI + 0x4) [C4 (Z_to_bv 64 0)] ->
  rw_cells segs m ATP88 [C8 (Z_to_bv 64 ATSD)] ->
  rw_cells segs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  0 < ctx -> ctx + 4096 <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 ->
  evtF segs RNG (fun ms' => exists a1' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 t) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_gct + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_inited za_gct za_stop za_sbot za_ufast za_uimpl za_unw za_tsd za_tss c_112_ufast d_292_ufast
  d_296_ufast s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast d_328_ufast
  s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw
  d_32_tsd d_36_tsd GOT_PGSZ ATSDI AINITED APGSZ ATP88 ATSD ZCA_inited ZOK_inited ZCA_gct ZOK_gct ZCA_stop ZOK_stop
  ZCA_sbot ZOK_sbot ZCA_ufast ZOK_ufast ZCA_uimpl ZOK_uimpl ZCA_unw ZOK_unw ZCA_tsd ZOK_tsd ZCA_tss ZOK_tss ZRG_GOT_PGSZ
  ZRG_ATSDI ZRG_AINITED ZRG_APGSZ ZRG_ATP88 ZRG_ATSD rc. ltac2:(PinC.pin_clear [@segs; @za_inited; @za_gct; @za_stop;
  @za_sbot; @za_ufast; @za_uimpl; @za_unw; @za_tsd; @za_tss; @c_112_ufast; @d_292_ufast; @d_296_ufast;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast; @d_328_ufast;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw; @d_32_tsd; @d_36_tsd; @GOT_PGSZ; @ATSDI; @AINITED; @APGSZ;
  @ATP88; @ATSD; @ZCA_inited; @ZOK_inited; @ZCA_gct; @ZOK_gct; @ZCA_stop; @ZOK_stop; @ZCA_sbot; @ZOK_sbot; @ZCA_ufast;
  @ZOK_ufast; @ZCA_uimpl; @ZOK_uimpl; @ZCA_unw; @ZOK_unw; @ZCA_tsd; @ZOK_tsd; @ZCA_tss; @ZOK_tss; @ZRG_GOT_PGSZ;
  @ZRG_ATSDI; @ZRG_AINITED; @ZRG_APGSZ; @ZRG_ATP88; @ZRG_ATSD; @rc]). zport_use.
  intros until lo. intros ST CEIL LO MI -> TI TK T88 TSD CT C0 C1 RIMG RSTK RCTX.
  idtac.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU. pose proof (wmono_refl segs m) as WM.
  carve_frame 16%nat ST.
  do 3 step.
  do 4 step. if_false.
  lstep. step.
  do 7 lstep.
  step. if_cases K; zify_cond K; [exfalso; lia|]. step.
  do 3 step.
  release_frame FR ST (bv_unsigned sp). finish.
Qed.

Lemma stack_top_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (t top bot : Z),
  mem_inv segs m ->
  a0 = Z_to_bv 64 t ->
  rw_cells segs m (t + 8) [C8 (Z_to_bv 64 top); C8 (Z_to_bv 64 bot)] ->
  rw_cells segs m (t + 40) [C1 (Z_to_bv 8 0)] ->
  0 <= bot -> bot < top -> top <= 2^47 -> 0 <= t -> t + 4096 <= ATOP ->
  rng RNG t 4096 ->
  evtF segs RNG (fun ms' => exists a1', ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 top) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_stop + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_inited za_gct za_stop za_sbot za_ufast za_uimpl za_unw za_tsd za_tss c_112_ufast d_292_ufast
  d_296_ufast s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast d_328_ufast
  s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw
  d_32_tsd d_36_tsd GOT_PGSZ ATSDI AINITED APGSZ ATP88 ATSD ZCA_inited ZOK_inited ZCA_gct ZOK_gct ZCA_stop ZOK_stop
  ZCA_sbot ZOK_sbot ZCA_ufast ZOK_ufast ZCA_uimpl ZOK_uimpl ZCA_unw ZOK_unw ZCA_tsd ZOK_tsd ZCA_tss ZOK_tss ZRG_GOT_PGSZ
  ZRG_ATSDI ZRG_AINITED ZRG_APGSZ ZRG_ATP88 ZRG_ATSD rc. ltac2:(PinC.pin_clear [@segs; @za_inited; @za_gct; @za_stop;
  @za_sbot; @za_ufast; @za_uimpl; @za_unw; @za_tsd; @za_tss; @c_112_ufast; @d_292_ufast; @d_296_ufast;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast; @d_328_ufast;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw; @d_32_tsd; @d_36_tsd; @GOT_PGSZ; @ATSDI; @AINITED; @APGSZ;
  @ATP88; @ATSD; @ZCA_inited; @ZOK_inited; @ZCA_gct; @ZOK_gct; @ZCA_stop; @ZOK_stop; @ZCA_sbot; @ZOK_sbot; @ZCA_ufast;
  @ZOK_ufast; @ZCA_uimpl; @ZOK_uimpl; @ZCA_unw; @ZOK_unw; @ZCA_tsd; @ZOK_tsd; @ZCA_tss; @ZOK_tss; @ZRG_GOT_PGSZ;
  @ZRG_ATSDI; @ZRG_AINITED; @ZRG_APGSZ; @ZRG_ATP88; @ZRG_ATSD; @rc]). zport_use.
  intros until bot. intros MI -> TB SW B0 BT TT T0 TC RT. atop_facts.
  lstep. step. step. if_lit.
  do 2 step.
  do 3 zstep.
  rewrite (sel_mask_true (bot <? top) top) by (first [apply Z.ltb_lt; lia | lia]).
  step. apply evtF_done. eexists. reflexivity.
Qed.

Lemma stack_bottom_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (t top bot : Z),
  mem_inv segs m ->
  a0 = Z_to_bv 64 t ->
  rw_cells segs m (t + 8) [C8 (Z_to_bv 64 top); C8 (Z_to_bv 64 bot)] ->
  rw_cells segs m (t + 40) [C1 (Z_to_bv 8 0)] ->
  0 <= bot -> bot < top -> top <= 2^47 -> 0 <= t -> t + 4096 <= ATOP ->
  rng RNG t 4096 ->
  evtF segs RNG (fun ms' => exists a1', ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 bot) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_sbot + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_inited za_gct za_stop za_sbot za_ufast za_uimpl za_unw za_tsd za_tss c_112_ufast d_292_ufast
  d_296_ufast s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast d_328_ufast
  s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw
  d_32_tsd d_36_tsd GOT_PGSZ ATSDI AINITED APGSZ ATP88 ATSD ZCA_inited ZOK_inited ZCA_gct ZOK_gct ZCA_stop ZOK_stop
  ZCA_sbot ZOK_sbot ZCA_ufast ZOK_ufast ZCA_uimpl ZOK_uimpl ZCA_unw ZOK_unw ZCA_tsd ZOK_tsd ZCA_tss ZOK_tss ZRG_GOT_PGSZ
  ZRG_ATSDI ZRG_AINITED ZRG_APGSZ ZRG_ATP88 ZRG_ATSD rc. ltac2:(PinC.pin_clear [@segs; @za_inited; @za_gct; @za_stop;
  @za_sbot; @za_ufast; @za_uimpl; @za_unw; @za_tsd; @za_tss; @c_112_ufast; @d_292_ufast; @d_296_ufast;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast; @d_328_ufast;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw; @d_32_tsd; @d_36_tsd; @GOT_PGSZ; @ATSDI; @AINITED; @APGSZ;
  @ATP88; @ATSD; @ZCA_inited; @ZOK_inited; @ZCA_gct; @ZOK_gct; @ZCA_stop; @ZOK_stop; @ZCA_sbot; @ZOK_sbot; @ZCA_ufast;
  @ZOK_ufast; @ZCA_uimpl; @ZOK_uimpl; @ZCA_unw; @ZOK_unw; @ZCA_tsd; @ZOK_tsd; @ZCA_tss; @ZOK_tss; @ZRG_GOT_PGSZ;
  @ZRG_ATSDI; @ZRG_AINITED; @ZRG_APGSZ; @ZRG_ATP88; @ZRG_ATSD; @rc]). zport_use.
  intros until bot. intros MI -> TB SW B0 BT TT T0 TC RT. atop_facts.
  lstep. step. step. if_lit.
  do 2 step.
  do 3 zstep.
  rewrite (sel_mask_true (bot <? top) bot) by (first [apply Z.ltb_lt; lia | lia]).
  step. apply evtF_done. eexists. reflexivity.
Qed.



Lemma uchain_invalid_nil : forall m top pc p f k tr,
  uchain m top pc p f k tr -> ~ (p < f /\ f < top - 16 /\ f mod 8 = 0 /\ (0 < k)%nat) -> tr = [].
Proof using segs. ltac2:(PinC.pin_clear [@segs; @za_inited; @AINITED; @ZCA_inited; @ZOK_inited; @ZRG_AINITED; @za_gct;
  @za_stop; @za_sbot; @za_ufast; @za_uimpl; @za_unw; @za_tsd; @za_tss; @c_112_ufast; @d_292_ufast; @d_296_ufast;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast; @d_328_ufast;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw; @d_32_tsd; @d_36_tsd; @GOT_PGSZ; @ATSDI; @APGSZ; @ATP88;
  @ATSD; @ZCA_gct; @ZOK_gct; @ZCA_stop; @ZOK_stop; @ZCA_sbot; @ZOK_sbot; @ZCA_ufast; @ZOK_ufast; @ZCA_uimpl; @ZOK_uimpl;
  @ZCA_unw; @ZOK_unw; @ZCA_tsd; @ZOK_tsd; @ZCA_tss; @ZOK_tss; @ZRG_GOT_PGSZ; @ZRG_ATSDI; @ZRG_APGSZ; @ZRG_ATP88;
  @ZRG_ATSD]). intros m top pc p f k tr H Hn. destruct H; [reflexivity| exfalso; apply Hn; auto | exfalso; apply Hn;
  auto]. Qed.

Definition uwf_post (S pc top spf : Z) (raf s0f s1f s2f s3f s4f s5f s6f : word)
    (gp tp t0 t1 t2 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (size : nat) (tb : list word) (tr : list Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists a2' a5' a6' a7' m' tb',
    ms' = MS (mkR raf (Z_to_bv 64 (spf + 64)) gp tp t0 t1 t2 s0f s1f
                  (Z_to_bv 64 S) (Z_to_bv 64 pc) a2' (Z_to_bv 64 4096) (Z_to_bv 64 (S + 16)) a5' a6' a7'
                  s2f s3f s4f s5f s6f s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc raf) fc None m' (seg_rom segs)
    /\ munch [(S + 8, S + 12); (S + 16, S + 2056)] m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ rw_cells segs m' (S + 8) [C4 (Z_to_bv 64 (Z.of_nat size + Z.of_nat (length tr)))]
    /\ u64arr segs m' (S + 16) tb' /\ length tb' = 255%nat
    /\ (forall i, (i < size)%nat -> nth_error tb' i = nth_error tb i)
    /\ map bv_unsigned (firstn (length tr) (skipn size tb')) = tr.

End CANSEC1.
Local Ltac uwf_epilogue := do 10 step.

Local Ltac uwf_tail IH HC size tb :=
  let K3 := fresh "K3" in let K4 := fresh "K4" in let K5 := fresh "K5" in let Etr := fresh "Etr" in
  let AL2 := fresh "AL2" in let NA2 := fresh "NA2" in
  step; if_cases K3; zify_cond K3;
  [ pose proof (uchain_invalid_nil _ _ _ _ _ _ _ HC ltac:(lia)) as Etr; rewrite Etr in *; uwf_epilogue
  | step; if_cases K4; zify_cond K4;
    [ pose proof (uchain_invalid_nil _ _ _ _ _ _ _ HC ltac:(lia)) as Etr; rewrite Etr in *; uwf_epilogue
    | do 2 zstep; step; if_cases K5; zify_cond K5;
      [
        assert (AL2 : _ mod 8 = 0) by (change 7 with (Z.ones 3) in K5; rewrite Z.land_ones in K5 by lia; exact K5)
      | assert (NA2 : _ mod 8 <> 0) by (change 7 with (Z.ones 3) in K5; rewrite Z.land_ones in K5 by lia; exact K5);
        pose proof (uchain_invalid_nil _ _ _ _ _ _ _ HC ltac:(lia)) as Etr; rewrite Etr in *; uwf_epilogue ] ] ].

Local Ltac all_exits_post MU WM SZC TB LTB :=
  apply evtF_done; unfold uwf_post; do 6 eexists; split; [reflexivity|];
  split; [exact MU|]; split; [exact WM|]; split; [assumption|];
  split; [cbn [length app]; rewrite ?Z.add_0_r; exact SZC|]; split; [exact TB|]; split; [exact LTB|];
  split; [intros; reflexivity| reflexivity].

Local Ltac push_exits_post MU WM SZC TB LTB size :=
  apply evtF_done; unfold uwf_post; do 6 eexists; split; [reflexivity|];
  split; [exact MU|]; split; [exact WM|]; split; [assumption|];
  split; [cbn [length app]; replace (Z.of_nat size + Z.of_nat 1) with (Z.of_nat (Datatypes.S size)) by lia; exact SZC |];
  split; [exact TB|]; split; [rewrite upd_length; exact LTB|];
  split; [let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi; apply nth_error_upd_other; lia|];
  cbn [length app]; rewrite skipn_upd_here by lia; cbn [firstn map]; rewrite unsigned_lit by lia; reflexivity.

Section CANSEC2. Context {rc : runConstT}.
Lemma uwf_loop : forall m0 top pc prev frame k tr,
  uchain m0 top pc prev frame k tr ->
  forall RNG (gp tp t0 t1 t2 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) fc (m : amem)
         (S spf lo : Z) (raf s0f s1f s2f s3f s4f s5f s6f : word) (size : nat) (tb : list word),
  (forall i, frame - 16 <= i < top -> m (wa i) = m0 (wa i)) ->
  mem_inv segs m ->
  prev < frame -> frame < top - 16 -> frame mod 8 = 0 ->
  Z.of_nat size + Z.of_nat k = 30 -> length tb = 255%nat ->
  rw_cells segs m (S + 8) [C4 (Z_to_bv 64 (Z.of_nat size))] ->
  u64arr segs m (S + 16) tb ->
  rw_cells segs m spf [C8 s6f; C8 s5f; C8 s4f; C8 s3f; C8 s2f; C8 s1f; C8 s0f; C8 raf] ->
  ATOP <= lo -> lo <= spf -> spf + 64 <= S -> S + 2072 <= frame -> top <= 2^47 -> 0 <= pc < 2^64 ->
  rng RNG lo (top - lo) ->
  evtF segs RNG (uwf_post S pc top spf raf s0f s1f s2f s3f s4f s5f s6f gp tp t0 t1 t2 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc size tb tr m)
    (MS (mkR raf (Z_to_bv 64 spf) gp tp t0 t1 t2 (Z_to_bv 64 30) (Z_to_bv 64 (top - 16))
             (Z_to_bv 64 S) (Z_to_bv 64 pc) (Z_to_bv 64 frame) (Z_to_bv 64 4096) (Z_to_bv 64 (S + 16)) (Z_to_bv 64 (Z.of_nat size)) a6 a7
             (Z_to_bv 64 APGSZ) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_ufast + 0xc0)) fc None m (seg_rom segs)).
Proof using segs za_inited za_gct za_stop za_sbot za_ufast za_uimpl za_unw za_tsd za_tss c_112_ufast d_292_ufast
  d_296_ufast s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast d_328_ufast
  s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw
  d_32_tsd d_36_tsd GOT_PGSZ ATSDI AINITED APGSZ ATP88 ATSD ZCA_inited ZOK_inited ZCA_gct ZOK_gct ZCA_stop ZOK_stop
  ZCA_sbot ZOK_sbot ZCA_ufast ZOK_ufast ZCA_uimpl ZOK_uimpl ZCA_unw ZOK_unw ZCA_tsd ZOK_tsd ZCA_tss ZOK_tss ZRG_GOT_PGSZ
  ZRG_ATSDI ZRG_AINITED ZRG_APGSZ ZRG_ATP88 ZRG_ATSD rc. ltac2:(PinC.pin_clear [@segs; @za_inited; @za_gct; @za_stop;
  @za_sbot; @za_ufast; @za_uimpl; @za_unw; @za_tsd; @za_tss; @c_112_ufast; @d_292_ufast; @d_296_ufast;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast; @d_328_ufast;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw; @d_32_tsd; @d_36_tsd; @GOT_PGSZ; @ATSDI; @AINITED; @APGSZ;
  @ATP88; @ATSD; @ZCA_inited; @ZOK_inited; @ZCA_gct; @ZOK_gct; @ZCA_stop; @ZOK_stop; @ZCA_sbot; @ZOK_sbot; @ZCA_ufast;
  @ZOK_ufast; @ZCA_uimpl; @ZOK_uimpl; @ZCA_unw; @ZOK_unw; @ZCA_tsd; @ZOK_tsd; @ZCA_tss; @ZOK_tss; @ZRG_GOT_PGSZ;
  @ZRG_ATSDI; @ZRG_AINITED; @ZRG_APGSZ; @ZRG_ATP88; @ZRG_ATSD; @rc]). zport_use.
  intros m0 top pc prev frame k tr H.
  induction H as [prev frame k Hn | prev frame k fp rav H1 H2 H3 H4 B1 B2 Hra
                | prev frame k fp rav tr H1 H2 H3 H4 B1 B2 Hra Hfp HC IH];
    intros until tb; intros AG MI PF FT AL SK LTB SZC TB FR CEIL LOS SPS SPV TOP PC RR; idtac.
  -
    assert (K0 : k = 0%nat) by (destruct k; [reflexivity| exfalso; apply Hn; repeat split; auto; lia]). subst k.
    pose proof (munch_refl [(S + 8, S + 12); (S + 16, S + 2056)] m) as MU. pose proof (wmono_refl segs m) as WM.
    step. if_cases K; zify_cond K; [| exfalso; lia].
    uwf_epilogue.
    apply evtF_done. unfold uwf_post. do 6 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [cbn [length]; rewrite Z.add_0_r; exact SZC|]. split; [exact TB|]. split; [exact LTB|].
    split; [intros; reflexivity| reflexivity].
  -
    pose proof (munch_refl [(S + 8, S + 12); (S + 16, S + 2056)] m) as MU. pose proof (wmono_refl segs m) as WM.
    step. if_cases K; zify_cond K; [exfalso; lia|].
    assert (B2' : bytes_at segs m (frame + -8) (le8 (Z_to_bv 64 rav))).
    { eapply bytes_at_agree; [replace (frame + -8) with (frame - 8) by lia; exact B2|].
      intros i Hi. rewrite length_le8 in Hi. apply AG. lia. }
    pose proof (bytes_at_read8 _ _ _ B2') as R2.
    step. clear R2 B2'.
    step. if_cases K1; zify_cond K1; [| exfalso; lia].
    uwf_epilogue.
    apply evtF_done. unfold uwf_post. do 6 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [cbn [length]; rewrite Z.add_0_r; exact SZC|]. split; [exact TB|]. split; [exact LTB|].
    split; [intros; reflexivity| reflexivity].
  -
    pose proof (munch_refl [(S + 8, S + 12); (S + 16, S + 2056)] m) as MU. pose proof (wmono_refl segs m) as WM.
    step. if_cases K; zify_cond K; [exfalso; lia|].
    assert (B2' : bytes_at segs m (frame + -8) (le8 (Z_to_bv 64 rav))).
    { eapply bytes_at_agree; [replace (frame + -8) with (frame - 8) by lia; exact B2|].
      intros i Hi. rewrite length_le8 in Hi. apply AG. lia. }
    assert (B1' : bytes_at segs m (frame + -16) (le8 (Z_to_bv 64 fp))).
    { eapply bytes_at_agree; [replace (frame + -16) with (frame - 16) by lia; exact B1|].
      intros i Hi. rewrite length_le8 in Hi. apply AG. lia. }
    pose proof (bytes_at_read8 _ _ _ B2') as R2.
    step. clear R2 B2'.
    step. if_cases K1; zify_cond K1; [exfalso; lia|].
    step. if_cases K2; zify_cond K2.
    +
      replace (rav =? pc) with true in * by (symmetry; apply Z.eqb_eq; lia).
      pose proof (bytes_at_read8 _ _ _ B1') as R1.
      step. clear R1 B1'.
      uwf_tail IH HC size tb.
      *
        all_exits_post MU WM SZC TB LTB.
      * all_exits_post MU WM SZC TB LTB.
      *
        eapply evtF_mono.
        { lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
            eapply (IH RNG gp tp t0 t1 t2 _ _ s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc mm S spf lo raf s0f s1f s2f s3f s4f s5f s6f
                       size tb) end.
          all: try eassumption; try lia.
          intros i Hi. transitivity (m (wa i)); [apply MU; unfold wa; rewrite unsigned_lit by lia; cbn; lia | apply AG; lia]. }
        intros ms' PO. cbn [app] in *. exact PO.
      * all_exits_post MU WM SZC TB LTB.
    +
      replace (rav =? pc) with false in * by (symmetry; apply Z.eqb_neq; lia).
      do 3 zstep.
      step.
      rewrite (Z.shiftl_mul_pow2 (Z.of_nat size) 3) by lia. change (2^3) with 8.
      replace (S + 16 + Z.of_nat size * 8) with (S + 16 + 8 * Z.of_nat size) by lia.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
        pose proof (u64arr_store_ok segs mm (S + 16) tb (Z.of_nat size) (wa (S + 16 + 8 * Z.of_nat size)) TB ltac:(lia) eq_refl) as SOK end.
      step.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mm _ _) _) =>
        pose proof (u64arr_write segs mm (S + 16) tb (Z.of_nat size) (Z_to_bv 64 rav) TB ltac:(lia)) as TB2 end.
      clear TB. store_done. rename TB2 into TB.
      pose proof (bytes_at_read8 _ _ _ B1') as R1.
      step. clear R1 B1'.
      replace (Z.of_nat size + 1) with (Z.of_nat (Datatypes.S size)) in * by lia.
      replace (Z.to_nat (Z.of_nat size)) with size in TB by lia.
      uwf_tail IH HC (Datatypes.S size) (upd tb size (Z_to_bv 64 rav)).
      * push_exits_post MU WM SZC TB LTB size.
      * push_exits_post MU WM SZC TB LTB size.
      * eapply evtF_mono.
        { lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
            eapply (IH RNG gp tp t0 t1 t2 _ _ s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc mm S spf lo raf s0f s1f s2f s3f s4f s5f s6f
                       (Datatypes.S size) (upd tb size (Z_to_bv 64 rav))) end.
          all: try eassumption; try lia.
          - intros i Hi. transitivity (m (wa i)); [apply MU; unfold wa; rewrite unsigned_lit by lia; cbn; lia | apply AG; lia].
          - rewrite upd_length. exact LTB. }
        intros ms' PO. unfold uwf_post in PO |- *.
        destruct PO as (a2' & a5' & a6' & a7' & m' & tb' & -> & MU' & WM' & MI' & SZ' & TB' & LTB' & OLD & NEW).
        exists a2', a5', a6', a7', m', tb'. split; [reflexivity|].
        split; [eapply munch_trans; [exact MU| exact MU']|]. split; [eapply wmono_trans; [exact WM| exact WM']|]. split; [exact MI'|].
        split; [cbn [length app]; replace (Z.of_nat size + Z.of_nat (Datatypes.S (length tr))) with (Z.of_nat (Datatypes.S size) + Z.of_nat (length tr)) by lia; exact SZ'|].
        split; [exact TB'|]. split; [exact LTB'|]. split.
        { intros i Hi. rewrite (OLD i) by lia. apply nth_error_upd_other. lia. }
        cbn [length app]. rewrite (skipn_S_nth tb' size (Z_to_bv 64 rav)).
        2:{ rewrite (OLD size) by lia. apply nth_error_upd_here. lia. }
        cbn [firstn map]. rewrite unsigned_lit by lia. f_equal. exact NEW.
      * push_exits_post MU WM SZC TB LTB size.
Qed.

Definition unwind_fast_post (S pc top : Z) (sp : word) (raf s0f s1f s2f s3f s4f s5f s6f : word)
    (gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (lo : Z)
    (tb : list word) (tr : list Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists a2' a3' a4' a5' a6' a7' m' tb',
    ms' = MS (mkR raf sp gp tp t0 t1 t2 s0f s1f
                  (Z_to_bv 64 S) (Z_to_bv 64 pc) a2' a3' a4' a5' a6' a7'
                  s2f s3f s4f s5f s6f s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc raf) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (S + 8, S + 12); (S + 16, S + 2056)] m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (S + 8) [C4 (Z_to_bv 64 (1 + Z.of_nat (length tr)))]
    /\ u64arr segs m' (S + 16) tb' /\ length tb' = 255%nat
    /\ map bv_unsigned (firstn (Datatypes.S (length tr)) tb') = pc :: tr.

Lemma unwind_fast_spec : forall RNG (raf sp gp tp t0 t1 t2 s0f s1f a0 a1 a2 a3 a4 a5 a6 a7 s2f s3f s4f s5f s6f s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : amem) (S pc bp top bot lo : Z) (tb : list word) (tr : list Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp <= S ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 pc -> a2 = Z_to_bv 64 bp -> a3 = Z_to_bv 64 top -> a4 = Z_to_bv 64 bot -> a5 = Z_to_bv 64 30 ->
  rw_cells segs m GOT_PGSZ [C8 (Z_to_bv 64 APGSZ)] -> rw_cells segs m APGSZ [C8 (Z_to_bv 64 4096)] ->
  (exists szj, rw_cells segs m (S + 8) [C4 szj]) -> u64arr segs m (S + 16) tb -> length tb = 255%nat ->
  uchain m top pc bot bp 29%nat tr ->
  0 <= bot -> bot < bp -> bp < top - 16 -> bp mod 8 = 0 -> top <= 2^47 -> S + 2072 <= bp -> 0 <= pc < 2^64 ->
  rng_aimg RNG -> rng RNG lo (top - lo) ->
  evtF segs RNG (unwind_fast_post S pc top sp raf s0f s1f s2f s3f s4f s5f s6f gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo tb tr m)
    (MS (mkR raf sp gp tp t0 t1 t2 s0f s1f a0 a1 a2 a3 a4 a5 a6 a7 s2f s3f s4f s5f s6f s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_ufast + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_inited za_gct za_stop za_sbot za_ufast za_uimpl za_unw za_tsd za_tss c_112_ufast d_292_ufast
  d_296_ufast s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast d_328_ufast
  s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw
  d_32_tsd d_36_tsd GOT_PGSZ ATSDI AINITED APGSZ ATP88 ATSD ZCA_inited ZOK_inited ZCA_gct ZOK_gct ZCA_stop ZOK_stop
  ZCA_sbot ZOK_sbot ZCA_ufast ZOK_ufast ZCA_uimpl ZOK_uimpl ZCA_unw ZOK_unw ZCA_tsd ZOK_tsd ZCA_tss ZOK_tss ZRG_GOT_PGSZ
  ZRG_ATSDI ZRG_AINITED ZRG_APGSZ ZRG_ATP88 ZRG_ATSD rc. ltac2:(PinC.pin_clear [@segs; @za_inited; @za_gct; @za_stop;
  @za_sbot; @za_ufast; @za_uimpl; @za_unw; @za_tsd; @za_tss; @c_112_ufast; @d_292_ufast; @d_296_ufast;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast; @d_328_ufast;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw; @d_32_tsd; @d_36_tsd; @GOT_PGSZ; @ATSDI; @AINITED; @APGSZ;
  @ATP88; @ATSD; @ZCA_inited; @ZOK_inited; @ZCA_gct; @ZOK_gct; @ZCA_stop; @ZOK_stop; @ZCA_sbot; @ZOK_sbot; @ZCA_ufast;
  @ZOK_ufast; @ZCA_uimpl; @ZOK_uimpl; @ZCA_unw; @ZOK_unw; @ZCA_tsd; @ZOK_tsd; @ZCA_tss; @ZOK_tss; @ZRG_GOT_PGSZ;
  @ZRG_ATSDI; @ZRG_AINITED; @ZRG_APGSZ; @ZRG_ATP88; @ZRG_ATSD; @rc]). zport_use.
  intros until tr. intros ST CEIL LO SPS MI -> -> -> -> -> -> GPG PG [szj SZC] TB LTB UC B0 BB BT BA TOP SB PC RIMG RR.
  idtac.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (S + 8, S + 12); (S + 16, S + 2056)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  carve_frame 64%nat ST.
  do 9 step.
  step. do 3 zstep.
  step. if_lit.
  do 3 step.
  step. if_lit.
  step. zstep.
  step.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (u64arr_store_ok segs mm (S + 16) tb 0 (wa (S + 16)) TB ltac:(lia) ltac:(f_equal; lia)) as SOK end.
  step.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mm _ _) _) =>
    pose proof (u64arr_write segs mm (S + 16) tb 0 (Z_to_bv 64 pc) TB ltac:(lia)) as TB2;
    rewrite Z.mul_0_r, Z.add_0_r in TB2 end.
  clear TB. store_done. rename TB2 into TB. cbn [Z.to_nat upd] in TB.
  step. if_cases K0; zify_cond K0. 2:{ exfalso. rewrite Z.shiftr_div_pow2 in K0 by lia. Z.div_mod_to_equations. lia. }
  step. if_cases K1; zify_cond K1. { exfalso. lia. }
  step. if_cases K2; zify_cond K2. { exfalso. lia. }
  zstep. step. if_cases K3; zify_cond K3. { exfalso. lia. }
  zstep. step. if_cases K4; zify_cond K4.
  { exfalso. apply K4. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2^3) with 8. exact BA. }
  zstep. step.
  replace (top + -16) with (top - 16) by lia.
  change (Z_to_bv 64 1) with (Z_to_bv 64 (Z.of_nat 1)).
  eapply evtF_mono.
  { lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (uwf_loop m top pc bot bp 29 tr UC RNG gp tp t0 t1 t2 _ _ _ _ _ _ s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc mm
                S (bv_unsigned sp + -64) lo raf s0f s1f s2f s3f s4f s5f s6f 1%nat (upd tb 0 (Z_to_bv 64 pc))) end.
    all: try eassumption; try lia.
    - intros i Hi. apply MU. unfold wa. rewrite unsigned_lit by lia. cbn. lia.
    - rewrite upd_length. exact LTB. }
  intros ms' PO. unfold uwf_post in PO. unfold unwind_fast_post.
  destruct PO as (a2' & a5' & a6' & a7' & m' & tb' & -> & MU' & WM' & MI' & SZ' & TB' & LTB' & OLD & NEW).
  exists a2', (Z_to_bv 64 4096), (Z_to_bv 64 (S + 16)), a5', a6', a7', m', tb'.
  split. { replace (bv_unsigned sp + -64 + 64) with (bv_unsigned sp) by lia. rewrite Z_to_bv_bv_unsigned. reflexivity. }
  split. { eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. intros x Hx. cbn in Hx |- *. tauto. }
  split; [eapply wmono_trans; [exact WM| exact WM']|]. split; [exact MI'|].
  split. {
    match goal with FRH : rw_cells segs ?mx (bv_unsigned sp + -64) ?cs, STH : stk segs ?mx' lo _ |- _ =>
      constr_eq mx mx';
      pose proof (rw_cells_transport segs _ _ _ _ cs FRH MU' WM' ltac:(cbn [disjoint_from cells_size csize]; lia)) as FR';
      pose proof (stk_transport_disjoint segs _ _ _ _ _ STH MU' WM' ltac:(cbn [disjoint_from]; lia)) as ST'
    end.
    eapply stk_release in FR'; [| exact ST' | lia]. cbn [cells_size csize Nat.add] in FR'.
    replace (bv_unsigned sp + -64 + Z.of_nat 64) with (bv_unsigned sp) in FR' by lia. exact FR'. }
  split; [exact SZ'|]. split; [exact TB'|]. split; [exact LTB'|].
  destruct tb' as [|w tb'']; [cbn in LTB'; lia|].
  specialize (OLD 0%nat ltac:(lia)). cbn [nth_error] in OLD.
  destruct tb as [|w0 tb0]; [cbn in LTB; lia|]. cbn in OLD. injection OLD as ->.
  cbn [firstn map skipn] in NEW |- *. rewrite unsigned_lit by lia. f_equal. exact NEW.
Qed.

End CANSEC2.
Notation unwind_impl_W sp S t :=
  ([(bv_unsigned sp - 160, bv_unsigned sp); (S + 8, S + 12); (S + 16, S + 2056); (S + 2056, S + 2064); (t + 3168, t + 3169)]%Z) (only parsing).

Section CANSEC3. Context {rc : runConstT}.
Definition unwind_impl_post (S pc bp t : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (tr : list Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' tb',
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch (unwind_impl_W sp S t) m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (S + 8) [C4 (Z_to_bv 64 (1 + Z.of_nat (length tr)))]
    /\ u64arr segs m' (S + 16) tb' /\ length tb' = 255%nat
    /\ map bv_unsigned (firstn (Datatypes.S (length tr)) tb') = pc :: tr
    /\ rw_cells segs m' (S + 2056) [C8 (Z_to_bv 64 bp)]
    /\ rw_cells segs m' (t + 3168) [C1 (Z_to_bv 8 0)].

Lemma unwind_impl_spec : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : amem) (S pc bp ctx t top bot lo : Z) (tb : list word) (tr : list Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 160 -> bv_unsigned sp <= S ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (ATP88 + 0x58) ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 pc -> a2 = Z_to_bv 64 bp -> a3 = Z_to_bv 64 0 -> a4 = Z_to_bv 64 1 -> a5 = Z_to_bv 64 30 ->
  rw_cells segs m AINITED [C1 (Z_to_bv 8 1)] ->
  rw_cells segs m ATSDI [C1 (Z_to_bv 8 1)] -> rw_cells segs m (ATSDI + 0x4) [C4 (Z_to_bv 64 0)] ->
  rw_cells segs m ATP88 [C8 (Z_to_bv 64 ATSD)] -> rw_cells segs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  rw_cells segs m GOT_PGSZ [C8 (Z_to_bv 64 APGSZ)] -> rw_cells segs m APGSZ [C8 (Z_to_bv 64 4096)] ->
  rw_cells segs m (t + 8) [C8 (Z_to_bv 64 top); C8 (Z_to_bv 64 bot)] ->
  rw_cells segs m (t + 40) [C1 (Z_to_bv 8 0)] ->
  rw_cells segs m (t + 3168) [C1 (Z_to_bv 8 0)] ->
  (exists szj, rw_cells segs m (S + 8) [C4 szj]) -> u64arr segs m (S + 16) tb -> length tb = 255%nat ->
  (exists bpj, rw_cells segs m (S + 2056) [C8 bpj]) ->
  uchain m top pc bot bp 29%nat tr ->
  AIMG_HI <= ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP -> (ctx + 4096 <= t \/ t + 4096 <= ctx) ->
  0 <= bot -> bot < bp -> bp < top - 16 -> bp mod 8 = 0 -> top <= 2^47 -> S + 2080 <= bp -> 0 <= pc < 2^64 ->
  rng_aimg RNG -> rng RNG lo (top - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 ->
  evtF segs RNG (unwind_impl_post S pc bp t ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo tr m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_uimpl + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_inited za_gct za_stop za_sbot za_ufast za_uimpl za_unw za_tsd za_tss c_112_ufast d_292_ufast
  d_296_ufast s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast d_328_ufast
  s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw
  d_32_tsd d_36_tsd GOT_PGSZ ATSDI AINITED APGSZ ATP88 ATSD ZCA_inited ZOK_inited ZCA_gct ZOK_gct ZCA_stop ZOK_stop
  ZCA_sbot ZOK_sbot ZCA_ufast ZOK_ufast ZCA_uimpl ZOK_uimpl ZCA_unw ZOK_unw ZCA_tsd ZOK_tsd ZCA_tss ZOK_tss ZRG_GOT_PGSZ
  ZRG_ATSDI ZRG_AINITED ZRG_APGSZ ZRG_ATP88 ZRG_ATSD rc. ltac2:(PinC.pin_clear [@segs; @za_inited; @za_gct; @za_stop;
  @za_sbot; @za_ufast; @za_uimpl; @za_unw; @za_tsd; @za_tss; @c_112_ufast; @d_292_ufast; @d_296_ufast;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast; @d_328_ufast;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw; @d_32_tsd; @d_36_tsd; @GOT_PGSZ; @ATSDI; @AINITED; @APGSZ;
  @ATP88; @ATSD; @ZCA_inited; @ZOK_inited; @ZCA_gct; @ZOK_gct; @ZCA_stop; @ZOK_stop; @ZCA_sbot; @ZOK_sbot; @ZCA_ufast;
  @ZOK_ufast; @ZCA_uimpl; @ZOK_uimpl; @ZCA_unw; @ZOK_unw; @ZCA_tsd; @ZOK_tsd; @ZCA_tss; @ZOK_tss; @ZRG_GOT_PGSZ;
  @ZRG_ATSDI; @ZRG_AINITED; @ZRG_APGSZ; @ZRG_ATP88; @ZRG_ATSD; @rc]). zport_use.
  intros until tr. intros ST CEIL LO SPS MI TP -> -> -> -> -> -> INI TI TK T88 TSD CT GPG PG TT SW UW [szj SZC] TB LTB [bpj BPJ] UC
         C0 C1 T0 T1 CT2 B0 BB BT BA TOP SB PC RIMG RR RCTX RT. unfold sclr, iclr, KLS, AIMG_LO in *.
  unfold AIMG_HI in *.
  pose proof (munch_refl (unwind_impl_W sp S t) m) as MU. pose proof (wmono_refl segs m) as WM.
  carve_frame 80%nat ST.
  do 11 step.
  do 6 step.
  step.
  step. call_entry ZCA_inited; callp (asan_inited_spec segs za_inited AINITED ZCA_inited ZOK_inited ZRG_AINITED); [exact
    INI|]. step. if_lit.
  box RT.
  step. call_entry ZCA_gct; call_sp get_current_thread_spec;
    [exact ST | exact CEIL | lia | exact MI | exact TP | exact TI | exact TK | exact T88 | exact TSD | exact CT | lia | exact C1 | solve_rng | ].
  unbox RT. rename POST into ST. try rename MI0 into MI.
  lazymatch goal with H : mem_inv segs _ |- _ => rename H into MI end.
  step. if_cases K; zify_cond K; [exfalso; lia|].
  zstep. lstep. step. step.
  step. if_lit.
  step. step. call_entry ZCA_stop; callp stack_top_spec; [exact MI | reflexivity | exact TT | exact SW | lia | lia | lia | lia | exact T1 |].
  do 3 step. call_entry ZCA_sbot; callp stack_bottom_spec; [exact MI | reflexivity | exact TT | exact SW | lia | lia | lia | lia | exact T1 |].
  step. step. if_lit.
  do 8 step.
  step.
  carve_frame 64%nat ST.
  do 8 step.
  do 6 zstep.
  change ((Z.b2z (30 <? 1) + -1) mod 18446744073709551616) with 18446744073709551615.
  rewrite (land_ones_l bp) by lia.
  step.
  step. if_lit. step. if_lit. step. if_lit.
  do 5 step.
  do 8 step.
  release_frame FR0 ST (bv_unsigned sp + -80).
  step.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (UC' : uchain mm top pc bot bp 29 tr)
      by (eapply uchain_frame; [exact UC|]; intros a Ha; apply MU; unfold wa; rewrite unsigned_lit by lia; cbn; lia) end.
  name_sp sp (-80). rewrite <- Hsp in ST.
  eapply evtF_cut.
  { call_entry ZCA_ufast; eapply unwind_fast_spec;
    [ exact ST | exact CEIL | | | exact MI | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | exact GPG | exact PG | eexists; exact SZC | exact TB | exact LTB | exact UC' | | | | exact BA | | | exact PC
    | exact RIMG | exact RR ].
    all: lia. }
  cbv beta. unfold unwind_fast_post.
  lazymatch goal with |- forall ms', _ -> evtF _ _ _ _ => idtac end.
  lazymatch type of MU with munch _ _ ?mcur => post_call segs mcur end.
  unname_sp.
  clear UC'. rename PC0 into ST. rename PC1 into SZ'. rename PC2 into TB'. rename PC3 into LTB'. rename POST into TR'.
  lazymatch goal with H : mem_inv segs _ |- _ => rename H into MI' end.
  step.
  do 12 step.
  release_frame FR ST (bv_unsigned sp).
  apply evtF_done. unfold unwind_impl_post. do 17 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [exact SZ'|]. split; [exact TB'|]. split; [exact LTB'|]. split; [exact TR'|].
  split; assumption.
Qed.
End CANSEC3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Stdlib.micromega.Lia.lia ::= gdisp ltac:(first [
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.LiaTuning.zify_prune_relevant;
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.LiaTuning.zify_noeuclid_nosat;
  Z.euclidean_division_equations_cleanup; xlia zchecker | Zify.zify; xlia zchecker ]).


Section CANSEC1. Context {rc : runConstT}.
Lemma unwind_fast_spec0 : forall RNG (raf sp gp tp t0 t1 t2 s0f s1f a0 a1 a2 a3 a4 a5 a6 a7 s2f s3f s4f s5f s6f s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : amem) (S pc bp top bot lo : Z) (tb : list word),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp <= S ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 pc -> a2 = Z_to_bv 64 bp -> a3 = Z_to_bv 64 top -> a4 = Z_to_bv 64 bot -> a5 = Z_to_bv 64 30 ->
  rw_cells segs m GOT_PGSZ [C8 (Z_to_bv 64 APGSZ)] -> rw_cells segs m APGSZ [C8 (Z_to_bv 64 4096)] ->
  (exists szj, rw_cells segs m (S + 8) [C4 szj]) -> u64arr segs m (S + 16) tb -> length tb = 255%nat ->
  0 <= bot -> bot < bp -> top - 16 <= bp -> bot < top -> 4096 <= top <= 2^47 -> bp < 2^47 -> S + 2072 <= bp -> 0 <= pc < 2^64 ->
  rng_aimg RNG -> rng RNG lo (bp - lo) ->
  evtF segs RNG (unwind_fast_post S pc top sp raf s0f s1f s2f s3f s4f s5f s6f gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo tb [] m)
    (MS (mkR raf sp gp tp t0 t1 t2 s0f s1f a0 a1 a2 a3 a4 a5 a6 a7 s2f s3f s4f s5f s6f s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_ufast + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_inited za_gct za_stop za_sbot za_ufast za_uimpl za_unw za_tsd za_tss c_112_ufast d_292_ufast
  d_296_ufast s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast d_328_ufast
  s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw
  d_32_tsd d_36_tsd GOT_PGSZ ATSDI AINITED APGSZ ATP88 ATSD ZCA_inited ZOK_inited ZCA_gct ZOK_gct ZCA_stop ZOK_stop
  ZCA_sbot ZOK_sbot ZCA_ufast ZOK_ufast ZCA_uimpl ZOK_uimpl ZCA_unw ZOK_unw ZCA_tsd ZOK_tsd ZCA_tss ZOK_tss ZRG_GOT_PGSZ
  ZRG_ATSDI ZRG_AINITED ZRG_APGSZ ZRG_ATP88 ZRG_ATSD rc. ltac2:(PinC.pin_clear [@segs; @za_inited; @za_gct; @za_stop;
  @za_sbot; @za_ufast; @za_uimpl; @za_unw; @za_tsd; @za_tss; @c_112_ufast; @d_292_ufast; @d_296_ufast;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast; @d_328_ufast;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw; @d_32_tsd; @d_36_tsd; @GOT_PGSZ; @ATSDI; @AINITED; @APGSZ;
  @ATP88; @ATSD; @ZCA_inited; @ZOK_inited; @ZCA_gct; @ZOK_gct; @ZCA_stop; @ZOK_stop; @ZCA_sbot; @ZOK_sbot; @ZCA_ufast;
  @ZOK_ufast; @ZCA_uimpl; @ZOK_uimpl; @ZCA_unw; @ZOK_unw; @ZCA_tsd; @ZOK_tsd; @ZCA_tss; @ZOK_tss; @ZRG_GOT_PGSZ;
  @ZRG_ATSDI; @ZRG_AINITED; @ZRG_APGSZ; @ZRG_ATP88; @ZRG_ATSD; @rc]). zport_use.
  intros until tb. intros ST CEIL LO SPS MI -> -> -> -> -> -> GPG PG [szj SZC] TB LTB B0 BB BT BT2 TOP BP47 SB PC RIMG RR.
  idtac.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (S + 8, S + 12); (S + 16, S + 2056)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  carve_frame 64%nat ST.
  do 9 step.
  step. do 3 zstep.
  step. if_lit.
  do 3 step.
  step. if_lit.
  step. zstep.
  step.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (u64arr_store_ok segs mm (S + 16) tb 0 (wa (S + 16)) TB ltac:(lia) ltac:(f_equal; lia)) as SOK end.
  step.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mm _ _) _) =>
    pose proof (u64arr_write segs mm (S + 16) tb 0 (Z_to_bv 64 pc) TB ltac:(lia)) as TB2;
    rewrite Z.mul_0_r, Z.add_0_r in TB2 end.
  clear TB. store_done. rename TB2 into TB. cbn [Z.to_nat upd] in TB.
  step. if_cases K0; zify_cond K0. 2:{ exfalso. rewrite Z.shiftr_div_pow2 in K0 by lia. Z.div_mod_to_equations. lia. }
  step. if_cases K1; zify_cond K1. { exfalso. lia. }
  step. if_cases K2; zify_cond K2. { exfalso. lia. }
  zstep. step. if_cases K3; zify_cond K3. 2: { exfalso. lia. }
  do 10 step.
  release_frame FR ST (bv_unsigned sp).
  apply evtF_done. unfold unwind_fast_post.
  do 6 eexists. eexists. exists (upd tb 0 (Z_to_bv 64 pc)). split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [cbn [length]; exact SZC|]. split; [exact TB|]. split; [rewrite upd_length; exact LTB|].
  destruct tb as [|w0 tb0]; [cbn in LTB; lia|]. cbn [upd firstn map length]. rewrite unsigned_lit by lia. reflexivity.
Qed.

Lemma unwind_impl_spec0 : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : amem) (S pc bp ctx t top bot lo : Z) (tb : list word),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 160 -> bv_unsigned sp <= S ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (ATP88 + 0x58) ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 pc -> a2 = Z_to_bv 64 bp -> a3 = Z_to_bv 64 0 -> a4 = Z_to_bv 64 1 -> a5 = Z_to_bv 64 30 ->
  rw_cells segs m AINITED [C1 (Z_to_bv 8 1)] ->
  rw_cells segs m ATSDI [C1 (Z_to_bv 8 1)] -> rw_cells segs m (ATSDI + 0x4) [C4 (Z_to_bv 64 0)] ->
  rw_cells segs m ATP88 [C8 (Z_to_bv 64 ATSD)] -> rw_cells segs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  rw_cells segs m GOT_PGSZ [C8 (Z_to_bv 64 APGSZ)] -> rw_cells segs m APGSZ [C8 (Z_to_bv 64 4096)] ->
  rw_cells segs m (t + 8) [C8 (Z_to_bv 64 top); C8 (Z_to_bv 64 bot)] ->
  rw_cells segs m (t + 40) [C1 (Z_to_bv 8 0)] ->
  rw_cells segs m (t + 3168) [C1 (Z_to_bv 8 0)] ->
  (exists szj, rw_cells segs m (S + 8) [C4 szj]) -> u64arr segs m (S + 16) tb -> length tb = 255%nat ->
  (exists bpj, rw_cells segs m (S + 2056) [C8 bpj]) ->
  AIMG_HI <= ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP -> (ctx + 4096 <= t \/ t + 4096 <= ctx) ->
  0 <= bot -> bot < bp -> top - 16 <= bp -> bot < top -> 4096 <= top <= 2^47 -> bp < 2^47 -> S + 2080 <= bp -> 0 <= pc < 2^64 ->
  rng_aimg RNG -> rng RNG lo (bp - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 ->
  evtF segs RNG (unwind_impl_post S pc bp t ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo [] m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_uimpl + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_inited za_gct za_stop za_sbot za_ufast za_uimpl za_unw za_tsd za_tss c_112_ufast d_292_ufast
  d_296_ufast s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast d_328_ufast
  s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw
  d_32_tsd d_36_tsd GOT_PGSZ ATSDI AINITED APGSZ ATP88 ATSD ZCA_inited ZOK_inited ZCA_gct ZOK_gct ZCA_stop ZOK_stop
  ZCA_sbot ZOK_sbot ZCA_ufast ZOK_ufast ZCA_uimpl ZOK_uimpl ZCA_unw ZOK_unw ZCA_tsd ZOK_tsd ZCA_tss ZOK_tss ZRG_GOT_PGSZ
  ZRG_ATSDI ZRG_AINITED ZRG_APGSZ ZRG_ATP88 ZRG_ATSD rc. ltac2:(PinC.pin_clear [@segs; @za_inited; @za_gct; @za_stop;
  @za_sbot; @za_ufast; @za_uimpl; @za_unw; @za_tsd; @za_tss; @c_112_ufast; @d_292_ufast; @d_296_ufast;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_ufast; @d_328_ufast;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_unw;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_unw; @d_32_tsd; @d_36_tsd; @GOT_PGSZ; @ATSDI; @AINITED; @APGSZ;
  @ATP88; @ATSD; @ZCA_inited; @ZOK_inited; @ZCA_gct; @ZOK_gct; @ZCA_stop; @ZOK_stop; @ZCA_sbot; @ZOK_sbot; @ZCA_ufast;
  @ZOK_ufast; @ZCA_uimpl; @ZOK_uimpl; @ZCA_unw; @ZOK_unw; @ZCA_tsd; @ZOK_tsd; @ZCA_tss; @ZOK_tss; @ZRG_GOT_PGSZ;
  @ZRG_ATSDI; @ZRG_AINITED; @ZRG_APGSZ; @ZRG_ATP88; @ZRG_ATSD; @rc]). zport_use.
  intros until tb. intros ST CEIL LO SPS MI TP -> -> -> -> -> -> INI TI TK T88 TSD CT GPG PG TT SW UW [szj SZC] TB LTB [bpj BPJ]
         C0 C1 T0 T1 CT2 B0 BB BT BT2 TOP BP47 SB PC RIMG RR RCTX RT. unfold sclr, iclr, KLS, AIMG_LO in *.
  unfold AIMG_HI in *.
  pose proof (munch_refl (unwind_impl_W sp S t) m) as MU. pose proof (wmono_refl segs m) as WM.
  carve_frame 80%nat ST.
  do 11 step.
  do 6 step.
  step.
  step. call_entry ZCA_inited; callp (asan_inited_spec segs za_inited AINITED ZCA_inited ZOK_inited ZRG_AINITED); [exact
    INI|]. step. if_lit.
  box RT.
  step. call_entry ZCA_gct; call_sp get_current_thread_spec;
    [exact ST | exact CEIL | lia | exact MI | exact TP | exact TI | exact TK | exact T88 | exact TSD | exact CT | lia | exact C1 | solve_rng | ].
  unbox RT. rename POST into ST. try rename MI0 into MI.
  lazymatch goal with H : mem_inv segs _ |- _ => rename H into MI end.
  step. if_cases K; zify_cond K; [exfalso; lia|].
  zstep. lstep. step. step.
  step. if_lit.
  step. step. call_entry ZCA_stop; callp stack_top_spec; [exact MI | reflexivity | exact TT | exact SW | lia | lia | lia | lia | exact T1 |].
  do 3 step. call_entry ZCA_sbot; callp stack_bottom_spec; [exact MI | reflexivity | exact TT | exact SW | lia | lia | lia | lia | exact T1 |].
  step. step. if_lit.
  do 8 step.
  step.
  carve_frame 64%nat ST.
  do 8 step.
  do 6 zstep.
  change ((Z.b2z (30 <? 1) + -1) mod 18446744073709551616) with 18446744073709551615.
  rewrite (land_ones_l bp) by lia.
  step.
  step. if_lit. step. if_lit. step. if_lit.
  do 5 step.
  do 8 step.
  release_frame FR0 ST (bv_unsigned sp + -80).
  step.
  name_sp sp (-80). rewrite <- Hsp in ST.
  eapply evtF_cut.
  { call_entry ZCA_ufast; eapply unwind_fast_spec0;
    [ exact ST | exact CEIL | | | exact MI | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | exact GPG | exact PG | eexists; exact SZC | exact TB | exact LTB | | | | | | | | exact PC
    | exact RIMG | ].
    all: try lia. exact RR. }
  cbv beta. unfold unwind_fast_post.
  lazymatch goal with |- forall ms', _ -> evtF _ _ _ _ => idtac end.
  lazymatch type of MU with munch _ _ ?mcur => post_call segs mcur end.
  unname_sp.
  rename PC0 into ST. rename PC1 into SZ'. rename PC2 into TB'. rename PC3 into LTB'. rename POST into TR'.
  lazymatch goal with H : mem_inv segs _ |- _ => rename H into MI' end.
  step.
  do 12 step.
  release_frame FR ST (bv_unsigned sp).
  apply evtF_done. unfold unwind_impl_post. do 17 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [exact SZ'|]. split; [exact TB'|]. split; [exact LTB'|]. split; [exact TR'|].
  split; assumption.
Qed.
End CANSEC1.
End ZPORT.

(** Closing theorems: the contracts of AsanInited, GetCurrentThread, stack_top, stack_bottom, UnwindFast (2 cases)
    and UnwindImpl (2 cases) over the family's symbol record [SY]: the walk with the record's fields, the image's
    extent 0x10000 .. 0x5f7000 (from [IMG]) and the code facts at the record's addresses. *)
Theorem asan_inited_c_w {rc : runConstT} (segs : list Segment) (SY : AsanS.t)
    (CODE : code_ok segs (AsanS.s__ZN6__asan10AsanInitedEv SY)
      (_ZN6__asan10AsanInitedEv_items (AsanS.s__ZN6__asanL11asan_initedE SY)))
    (IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? 0x5e7000)%Z = true) :
  _ZN6__asan10AsanInitedEv_c.asan_inited.asan_inited_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  unfold _ZN6__asan10AsanInitedEv_c.asan_inited.asan_inited_c. rewrite EI.
  rewrite <- (Z.add_0_r (AsanS.s__ZN6__asan10AsanInitedEv SY)).
  exact (asan_inited_spec segs (AsanS.s__ZN6__asan10AsanInitedEv SY) (AsanS.s__ZN6__asanL11asan_initedE SY)
    (proj1 CODE) (proj2 CODE) (AsanS.s__ZN6__asanL11asan_initedE_rng SY)).
Qed.

(** The other eight cases: the walk's lemmas take the code facts of all nine functions (their section's), so each
    theorem does; [a_tss] is the address of the TSD getter AsanTSDGet calls (no field of the record), [d_<n>] the
    read-only data the code loads. *)
Section CLOSE.
Context {rc : runConstT} (segs : list Segment) (SY : AsanS.t) (a_tss d_292 d_296 d_328 d_32 d_36 : Z).
Hypothesis CODE_inited : code_ok segs (AsanS.s__ZN6__asan10AsanInitedEv SY)
  (_ZN6__asan10AsanInitedEv_items (AsanS.s__ZN6__asanL11asan_initedE SY)).
Hypothesis CODE_gct : code_ok segs (AsanS.s__ZN6__asan16GetCurrentThreadEv SY)
  (_ZN6__asan16GetCurrentThreadEv_items (AsanS.s__ZN6__asan10AsanTSDGetEv SY)).
Hypothesis CODE_stop : code_ok segs (AsanS.s__ZN6__asan10AsanThread9stack_topEv SY)
  _ZN6__asan10AsanThread9stack_topEv_items.
Hypothesis CODE_sbot : code_ok segs (AsanS.s__ZN6__asan10AsanThread12stack_bottomEv SY)
  _ZN6__asan10AsanThread12stack_bottomEv_items.
Hypothesis CODE_ufast : code_ok segs (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj SY)
  (_ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_items (AsanS.g__ZN11__sanitizer14PageSizeCachedE SY)
     (AsanS.s__ZN11__sanitizer11GetPageSizeEv SY) d_292 d_296 (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY)
     d_328).
Hypothesis CODE_uimpl : code_ok segs (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj SY)
  (_ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_items (AsanS.s__ZN6__asan10AsanInitedEv SY)
     (AsanS.s__ZN6__asan16GetCurrentThreadEv SY) (AsanS.s__ZN6__asan10AsanThread9stack_topEv SY)
     (AsanS.s__ZN6__asan10AsanThread12stack_bottomEv SY)
     (AsanS.s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb SY)).
Hypothesis CODE_unw : code_ok segs (AsanS.s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb SY)
  (_ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_items
     (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj SY)
     (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj SY)
     (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj SY)).
Hypothesis CODE_tsd : code_ok segs (AsanS.s__ZN6__asan10AsanTSDGetEv SY)
  (_ZN6__asan10AsanTSDGetEv_items (AsanS.s__ZN6__asanL14tsd_key_initedE SY) a_tss d_32 d_36
     (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY)).
Hypothesis CODE_tss : code_ok segs a_tss tss_get_items.
Hypothesis IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? 0x5e7000)%Z = true.

Local Abbreviation unwq_walk L := (L segs (AsanS.s__ZN6__asan10AsanInitedEv SY)
  (AsanS.s__ZN6__asan16GetCurrentThreadEv SY) (AsanS.s__ZN6__asan10AsanThread9stack_topEv SY)
  (AsanS.s__ZN6__asan10AsanThread12stack_bottomEv SY)
  (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj SY)
  (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj SY)
  (AsanS.s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb SY) (AsanS.s__ZN6__asan10AsanTSDGetEv SY) a_tss
  (AsanS.s__ZN11__sanitizer11GetPageSizeEv SY) d_292 d_296 (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY) d_328
  (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj SY)
  (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj SY) d_32 d_36
  (AsanS.g__ZN11__sanitizer14PageSizeCachedE SY) (AsanS.s__ZN6__asanL14tsd_key_initedE SY)
  (AsanS.s__ZN6__asanL11asan_initedE SY) (AsanS.s__ZN11__sanitizer14PageSizeCachedE SY) (AsanS.ATP88 SY)
  (AsanS.s___pthread_tsd_main SY)
  (proj1 CODE_inited) (proj2 CODE_inited) (proj1 CODE_gct) (proj2 CODE_gct) (proj1 CODE_stop) (proj2 CODE_stop)
  (proj1 CODE_sbot) (proj2 CODE_sbot) (proj1 CODE_ufast) (proj2 CODE_ufast) (proj1 CODE_uimpl) (proj2 CODE_uimpl)
  (proj1 CODE_unw) (proj2 CODE_unw) (proj1 CODE_tsd) (proj2 CODE_tsd) (proj1 CODE_tss) (proj2 CODE_tss)
  (AsanS.g__ZN11__sanitizer14PageSizeCachedE_rng SY) (AsanS.s__ZN6__asanL14tsd_key_initedE_rng SY)
  (AsanS.s__ZN6__asanL11asan_initedE_rng SY) (AsanS.s__ZN11__sanitizer14PageSizeCachedE_rng SY)
  (AsanS.ATP88_rng SY) (AsanS.s___pthread_tsd_main_rng SY)) (only parsing).

Theorem get_current_thread_c_w : _ZN6__asan16GetCurrentThreadEv_c.get_current_thread.get_current_thread_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  assert (ETP : _ZN6__asan16GetCurrentThreadEv_c.get_current_thread.ATP SY = AsanS.ATP88 SY + 0x58)
    by (unfold _ZN6__asan16GetCurrentThreadEv_c.get_current_thread.ATP, AsanS.ATP88; lia).
  unfold _ZN6__asan16GetCurrentThreadEv_c.get_current_thread.get_current_thread_c. rewrite EI, ETP.
  rewrite <- (AsanS.s__ZN6__asanL14tsd_key_initedE_eq_s__ZN6__asanL7tsd_keyE SY).
  rewrite <- (Z.add_0_r (AsanS.s__ZN6__asan16GetCurrentThreadEv SY)).
  exact (unwq_walk get_current_thread_spec).
Qed.

Theorem stack_top_c_w : _ZN6__asan10AsanThread9stack_topEv_c.stack_top.stack_top_c segs SY.
Proof.
  unfold _ZN6__asan10AsanThread9stack_topEv_c.stack_top.stack_top_c.
  rewrite <- (Z.add_0_r (AsanS.s__ZN6__asan10AsanThread9stack_topEv SY)).
  exact (unwq_walk stack_top_spec).
Qed.

Theorem stack_bottom_c_w : _ZN6__asan10AsanThread12stack_bottomEv_c.stack_bottom.stack_bottom_c segs SY.
Proof.
  unfold _ZN6__asan10AsanThread12stack_bottomEv_c.stack_bottom.stack_bottom_c.
  rewrite <- (Z.add_0_r (AsanS.s__ZN6__asan10AsanThread12stack_bottomEv SY)).
  exact (unwq_walk stack_bottom_spec).
Qed.

Theorem unwind_fast_spec_c_w :
  _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_c.unwind_fast_spec.unwind_fast_spec_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  unfold _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_c.unwind_fast_spec.unwind_fast_spec_c. rewrite EI.
  rewrite <- (Z.add_0_r (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj SY)).
  exact (unwq_walk unwind_fast_spec).
Qed.

Theorem unwind_fast_spec0_c_w :
  _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_c.unwind_fast_spec0.unwind_fast_spec0_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  unfold _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_c.unwind_fast_spec0.unwind_fast_spec0_c. rewrite EI.
  rewrite <- (Z.add_0_r (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj SY)).
  exact (unwq_walk unwind_fast_spec0).
Qed.

Theorem unwind_impl_spec_c_w :
  _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_c.unwind_impl_spec.unwind_impl_spec_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  assert (ETP : AsanS.s____environ SY + 208 = AsanS.ATP88 SY + 0x58) by (unfold AsanS.ATP88; lia).
  unfold _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_c.unwind_impl_spec.unwind_impl_spec_c,
    _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_c.unwind_impl_spec.ATP,
    _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_c.unwind_impl_spec.ATSDK.
  rewrite EI, ETP. rewrite <- (AsanS.s__ZN6__asanL14tsd_key_initedE_eq_s__ZN6__asanL7tsd_keyE SY).
  rewrite <- (Z.add_0_r (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj SY)).
  exact (unwq_walk unwind_impl_spec).
Qed.

Theorem unwind_impl_spec0_c_w :
  _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_c.unwind_impl_spec0.unwind_impl_spec0_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  assert (ETP : AsanS.s____environ SY + 208 = AsanS.ATP88 SY + 0x58) by (unfold AsanS.ATP88; lia).
  unfold _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_c.unwind_impl_spec0.unwind_impl_spec0_c,
    _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_c.unwind_impl_spec0.ATP,
    _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_c.unwind_impl_spec0.ATSDK.
  rewrite EI, ETP. rewrite <- (AsanS.s__ZN6__asanL14tsd_key_initedE_eq_s__ZN6__asanL7tsd_keyE SY).
  rewrite <- (Z.add_0_r (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj SY)).
  exact (unwq_walk unwind_impl_spec0).
Qed.
End CLOSE.
