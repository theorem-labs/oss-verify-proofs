(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: rz2log16_spec, rz2log2048_spec, rss_spec, can_poison_spec, lsan_disabled_spec,
   run_malloc_hooks_spec of F_aalloc_s.v restated for any image and code address (6 functions stepped by the shared step
   from code hypotheses; 14 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aalloc_s.v (lines 16-147: its
   definitions, tactics and lemmas, rz2log16_spec, rz2log2048_spec, rss_spec, can_poison_spec, lsan_disabled_spec,
   run_malloc_hooks_spec among them), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that
   load the ASan image (AsanW/AImg, AsanW/AProto, AsanW/ABase, AsanW/AKit) dropped, so that this file loads no image;
   imported at their places: the modules AImg, AProto, ABase, AKit of AsanW/KitCore (which hold the names this file used
   from them) and Spec/AsanEmbed, Prog/ATypes (which they exported); required there: LibA/SysStepF, Prog/AGen (which
   they loaded, for the same effects); after the imports, a Local redefinition of zify_pre_extra as atop_facts, as the
   global one of AsanW/AImg (no longer loaded here) did; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 6
   section lemmas; closing theorems rz2log16_c_w, rz2log2048_c_w, rss_c_w, can_poison_c_w, lsan_disabled_c_w,
   run_malloc_hooks_c_w (the contracts over the family's symbol record). *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega
   and from asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same
   tactic bodies as before; the redefinition of zify_pre_extra in AsanW/AImg.v is Local now. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* AalsPShared.v (shared walk): the proofs hold for any image [segs] and base addresses [za_rz] to [za_mhs], one for
   each function, where the code hypotheses hold; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Import AsanW.KitCore.AImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import AsanEmbed.
Import AsanW.KitCore.AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require AGen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import ATypes.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import SymData SymTab SymCall SymRet SymAcc SymStore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require _ZN6__asanL10RZSize2LogEj_c
  _ZN11__sanitizer18IsRssLimitExceededEv_c _ZN6__asan15CanPoisonMemoryEv_c _ZN6__lsan20DisabledInThisThreadEv_c
  _ZN11__sanitizer14RunMallocHooksEPvm_c.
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
Definition _ZN6__asanL10RZSize2LogEj_items (d_52 d_60 d_128 d_132 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_160 d_192 d_232 d_260 : Z) : list item := [IW 0xff010113; IW 0x00113423; IW 0x02051693; IW 0x00f00593; IW 0x0206d693; IW 0x06a5f663; IW 0x000015b7;
   IW 0x8015859b; IW 0x06b57e63; IW 0xfff68593; IW 0x00b6f5b3; IW 0x08059863; IW 0x40d005b3; IA 12 d_52;
   IL (load_word 3 12 12) d_52 4; IA 14 d_60; IW 0x00b6f5b3; IL (addi_word 14 14) d_60 8; IW 0x02c585b3;
   IW 0x03a5d593; IW 0x00b705b3; IW 0x0005c603; IW 0xffc60593; IW 0x00800713; IW 0x06e5fe63; IW 0x00100713;
   IW 0x00c7173b; IW 0x08e51a63; IW 0x00058513; IW 0x00813083; IW 0x01010113; IW 0x00008067; IA 10 d_128;
   IA 12 d_132; IW 0x03000593; IL (addi_word 10 10) d_128 12; IL (addi_word 12 12) d_132 12; IW 0x01000713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_128; IA 11 d_160; IW 0x00100713;
   IL (addi_word 10 10) d_128 12; IL (addi_word 12 11) d_160 12; IW 0x00b71713; IW 0x03100593;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_128; IA 11 d_192; IL (addi_word 10 10) d_128 8;
   IL (addi_word 12 11) d_192 8; IW 0x03200593; IW 0x00000693; IW 0x00000713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IW 0x02059593; IW 0x0205d693; IA 10 d_128; IA 12 d_232;
   IW 0x02b00593; IL (addi_word 10 10) d_128 12; IL (addi_word 12 12) d_232 12; IW 0x00800713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_128; IA 11 d_260; IL (addi_word 10 10) d_128 8;
   IL (addi_word 12 11) d_260 8; IW 0x03400593; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy].
Definition rss_limit_exceeded_items (d_0 : Z) : list item := [IA 10 d_0; IL (load_word 0 10 10) d_0 4; IW 0x00a03533; IW 0x00008067].
Definition _ZN6__asan15CanPoisonMemoryEv_items (d_0 : Z) : list item := [IA 10 d_0; IL (load_word 0 10 10) d_0 4; IW 0x0230000f; IW 0x00a03533; IW 0x00008067].
Definition _ZN6__lsan20DisabledInThisThreadEv_items (d_0 : Z) : list item := [IA 10 d_0; IL (load_word 3 10 10) d_0 4; IW 0x00450533; IW 0x00052503; IW 0x00a02533; IW 0x00008067].
Definition _ZN11__sanitizer14RunMallocHooksEPvm_items (c_28 d_32 : Z) : list item := [IW 0xfe010113; IW 0x00113c23; IW 0x00813823; IW 0x00913423; IW 0x01213023; IW 0x00058413; IW 0x00050493;
   IJ 1 c_28; IA 10 d_32; IL (addi_word 18 10) d_32 4; IW 0x00093603; IW 0x06060a63; IW 0x00048513; IW 0x00040593;
   IW 0x000600e7; IW 0x01093603; IW 0x06060063; IW 0x00048513; IW 0x00040593; IW 0x000600e7; IW 0x02093603;
   IW 0x04060663; IW 0x00048513; IW 0x00040593; IW 0x000600e7; IW 0x03093603; IW 0x02060c63; IW 0x00048513;
   IW 0x00040593; IW 0x000600e7; IW 0x04093303; IW 0x02030263; IW 0x00048513; IW 0x00040593; IW 0x01813083;
   IW 0x01013403; IW 0x00813483; IW 0x00013903; IW 0x02010113; IW 0x00030067; IW 0x01813083; IW 0x01013403;
   IW 0x00813483; IW 0x00013903; IW 0x02010113; IW 0x00008067].
Definition malloc_hook_stub_items : list item := [IW 0x00008067].
Definition ZT_d_60_rz : list (bv 8) := [Z_to_bv 8 0x0; Z_to_bv 8 0x1; Z_to_bv 8 0x2; Z_to_bv 8 0x7; Z_to_bv 8 0x3; Z_to_bv 8 0xd; Z_to_bv 8 0x8; Z_to_bv 8 0x13; Z_to_bv 8 0x4; Z_to_bv 8 0x19; Z_to_bv 8 0xe; Z_to_bv 8 0x1c; Z_to_bv 8 0x9; Z_to_bv 8 0x22; Z_to_bv 8 0x14; Z_to_bv 8 0x28; Z_to_bv 8 0x5; Z_to_bv 8 0x11; Z_to_bv 8 0x1a; Z_to_bv 8 0x26; Z_to_bv 8 0xf; Z_to_bv 8 0x2e; Z_to_bv 8 0x1d; Z_to_bv 8 0x30; Z_to_bv 8 0xa; Z_to_bv 8 0x1f; Z_to_bv 8 0x23; Z_to_bv 8 0x36; Z_to_bv 8 0x15; Z_to_bv 8 0x32; Z_to_bv 8 0x29; Z_to_bv 8 0x39; Z_to_bv 8 0x3f; Z_to_bv 8 0x6; Z_to_bv 8 0xc; Z_to_bv 8 0x12; Z_to_bv 8 0x18; Z_to_bv 8 0x1b; Z_to_bv 8 0x21; Z_to_bv 8 0x27; Z_to_bv 8 0x10; Z_to_bv 8 0x25; Z_to_bv 8 0x2d; Z_to_bv 8 0x2f; Z_to_bv 8 0x1e; Z_to_bv 8 0x35; Z_to_bv 8 0x31; Z_to_bv 8 0x38; Z_to_bv 8 0x3e; Z_to_bv 8 0xb; Z_to_bv 8 0x17; Z_to_bv 8 0x20; Z_to_bv 8 0x24; Z_to_bv 8 0x2c; Z_to_bv 8 0x34; Z_to_bv 8 0x37; Z_to_bv 8 0x3d; Z_to_bv 8 0x16; Z_to_bv 8 0x2b; Z_to_bv 8 0x33; Z_to_bv 8 0x3c; Z_to_bv 8 0x2a; Z_to_bv 8 0x3b; Z_to_bv 8 0x3a].
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section ZPORT.
Variable segs : list Segment.
Variable za_rz : Z.
Variable za_rss : Z.
Variable za_cp : Z.
Variable za_lsan : Z.
Variable za_hooks : Z.
Variable za_mhs : Z.
Variable d_52_rz : Z.
Variable d_60_rz : Z.
Variable d_128_rz : Z.
Variable d_132_rz : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rz : Z.
Variable d_160_rz : Z.
Variable d_192_rz : Z.
Variable d_232_rz : Z.
Variable d_260_rz : Z.
Variable ALSAN_TLSOFF : Z.
Variable ACANPOISON : Z.
Variable ARSSLIM : Z.
Variable AMHOOKS : Z.
Variable ATP : Z.
Hypothesis ZCA_rz : code_at segs za_rz (fill za_rz (_ZN6__asanL10RZSize2LogEj_items d_52_rz d_60_rz d_128_rz d_132_rz s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rz d_160_rz d_192_rz d_232_rz d_260_rz)).
Hypothesis ZOK_rz : items_okb za_rz 0 (_ZN6__asanL10RZSize2LogEj_items d_52_rz d_60_rz d_128_rz d_132_rz s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rz d_160_rz d_192_rz d_232_rz d_260_rz) = true.
Hypothesis ZCA_rss : code_at segs za_rss (fill za_rss (rss_limit_exceeded_items ARSSLIM)).
Hypothesis ZOK_rss : items_okb za_rss 0 (rss_limit_exceeded_items ARSSLIM) = true.
Hypothesis ZCA_cp : code_at segs za_cp (fill za_cp (_ZN6__asan15CanPoisonMemoryEv_items ACANPOISON)).
Hypothesis ZOK_cp : items_okb za_cp 0 (_ZN6__asan15CanPoisonMemoryEv_items ACANPOISON) = true.
Hypothesis ZCA_lsan : code_at segs za_lsan (fill za_lsan (_ZN6__lsan20DisabledInThisThreadEv_items ALSAN_TLSOFF)).
Hypothesis ZOK_lsan : items_okb za_lsan 0 (_ZN6__lsan20DisabledInThisThreadEv_items ALSAN_TLSOFF) = true.
Hypothesis ZCA_hooks : code_at segs za_hooks (fill za_hooks (_ZN11__sanitizer14RunMallocHooksEPvm_items za_mhs AMHOOKS)).
Hypothesis ZOK_hooks : items_okb za_hooks 0 (_ZN11__sanitizer14RunMallocHooksEPvm_items za_mhs AMHOOKS) = true.
Hypothesis ZCA_mhs : code_at segs za_mhs (fill za_mhs malloc_hook_stub_items).
Hypothesis ZOK_mhs : items_okb za_mhs 0 malloc_hook_stub_items = true.
Hypothesis ZRO_d_52_rz : ro_bytes_b segs d_52_rz (cbytes (C8 (Z_to_bv 64 0x218a392cd3d5dbf%Z))) = true.
Hypothesis ZRG_d_52_rz : (0x10000 <= d_52_rz /\ d_52_rz + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_ALSAN_TLSOFF : (0x10000 <= ALSAN_TLSOFF /\ ALSAN_TLSOFF + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_ACANPOISON : (0x10000 <= ACANPOISON /\ ACANPOISON + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_ARSSLIM : (0x10000 <= ARSSLIM /\ ARSSLIM + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_AMHOOKS : (0x10000 <= AMHOOKS /\ AMHOOKS + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_ATP : (0x10000 <= ATP /\ ATP + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRT_d_60_rz : ro_bytes_b segs d_60_rz ZT_d_60_rz = true.
Hypothesis ZRG_d_60_rz : (0x10000 <= d_60_rz /\ d_60_rz + 0x1000 <= 0x5f7000)%Z.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za_rz, za_rss, za_cp, za_lsan, za_hooks, za_mhs, d_52_rz, d_60_rz, d_128_rz, d_132_rz, s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rz, d_160_rz, d_192_rz, d_232_rz, d_260_rz, ALSAN_TLSOFF, ACANPOISON, ARSSLIM, AMHOOKS, ATP, ZCA_rz, ZOK_rz, ZCA_rss, ZOK_rss, ZCA_cp, ZOK_cp, ZCA_lsan, ZOK_lsan, ZCA_hooks, ZOK_hooks, ZCA_mhs, ZOK_mhs, ZRO_d_52_rz, ZRG_d_52_rz, ZRG_ALSAN_TLSOFF, ZRG_ACANPOISON, ZRG_ARSSLIM, ZRG_AMHOOKS, ZRG_ATP, ZRT_d_60_rz, ZRG_d_60_rz) as ZU; clear ZU.
Local Ltac zstep ::= mpc; pcnorm; with_code ltac:(fun CA OK => first [ sstep8c CA OK | sym_ro d_52_rz 0x218a392cd3d5dbf%Z ZRO_d_52_rz; sym_rob d_60_rz 64%nat ZT_d_60_rz ZRT_d_60_rz ltac:(fun H => cbv beta iota delta [map ZT_d_60_rz] in H); sstep8c CA OK | zswap; sym_ro d_52_rz 0x218a392cd3d5dbf%Z ZRO_d_52_rz; sym_rob d_60_rz 64%nat ZT_d_60_rz ZRT_d_60_rz ltac:(fun H => cbv beta iota delta [map ZT_d_60_rz] in H); sstep8c CA OK ]).
Local Ltac StrwF.cur_mem_addr ::= with_code ltac:(fun CA OK => sym_cur_mem_addr CA).
Local Ltac StepF.step ::= mpc; pcnorm; with_code ltac:(fun CA OK => pcnorm; first [ sstep8_1 CA OK | sym_ro d_52_rz 0x218a392cd3d5dbf%Z ZRO_d_52_rz; sym_rob d_60_rz 64%nat ZT_d_60_rz ZRT_d_60_rz ltac:(fun H => cbv beta iota delta [map ZT_d_60_rz] in H); sstep8_1 CA OK | zswap; sym_ro d_52_rz 0x218a392cd3d5dbf%Z ZRO_d_52_rz; sym_rob d_60_rz 64%nat ZT_d_60_rz ZRT_d_60_rz ltac:(fun H => cbv beta iota delta [map ZT_d_60_rz] in H); sstep8_1 CA OK ]).
Local Ltac if_lit ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ assert_fails (idtac; match c with context [?x] => is_var x end);
            let v := eval vm_compute in c in replace c with v by (vm_compute; reflexivity); cbv iota; pcnorm
          | let K := fresh "ZK" in destruct c eqn:K; zify_cond K; try (exfalso; lia); pcnorm ]
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => idtac
  end.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN6__asanL10RZSize2LogEj_items : simpl never.
Local Arguments rss_limit_exceeded_items : simpl never.
Local Arguments _ZN6__asan15CanPoisonMemoryEv_items : simpl never.
Local Arguments _ZN6__lsan20DisabledInThisThreadEv_items : simpl never.
Local Arguments _ZN11__sanitizer14RunMallocHooksEPvm_items : simpl never.
Local Arguments malloc_hook_stub_items : simpl never.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
Definition rz2log_post (res : Z) (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists a1 a2 a3 a4 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp).

Lemma rz2log16_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 16 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 16 ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF segs RNG (rz2log_post 0 ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_rz + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_rz za_rss za_cp za_lsan za_hooks za_mhs d_52_rz d_60_rz d_128_rz d_132_rz
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rz d_160_rz d_192_rz d_232_rz d_260_rz ALSAN_TLSOFF ACANPOISON ARSSLIM
  AMHOOKS ATP ZCA_rz ZOK_rz ZCA_rss ZOK_rss ZCA_cp ZOK_cp ZCA_lsan ZOK_lsan ZCA_hooks ZOK_hooks ZCA_mhs ZOK_mhs
  ZRO_d_52_rz ZRG_d_52_rz ZRG_ALSAN_TLSOFF ZRG_ACANPOISON ZRG_ARSSLIM ZRG_AMHOOKS ZRG_ATP ZRT_d_60_rz ZRG_d_60_rz rc.
  ltac2:(PinC.pin_clear [@segs; @za_rz; @za_rss; @za_cp; @za_lsan; @za_hooks; @za_mhs; @d_52_rz; @d_60_rz; @d_128_rz;
  @d_132_rz; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rz; @d_160_rz; @d_192_rz; @d_232_rz; @d_260_rz; @ALSAN_TLSOFF;
  @ACANPOISON; @ARSSLIM; @AMHOOKS; @ATP; @ZCA_rz; @ZOK_rz; @ZCA_rss; @ZOK_rss; @ZCA_cp; @ZOK_cp; @ZCA_lsan; @ZOK_lsan;
  @ZCA_hooks; @ZOK_hooks; @ZCA_mhs; @ZOK_mhs; @ZRO_d_52_rz; @ZRG_d_52_rz; @ZRG_ALSAN_TLSOFF; @ZRG_ACANPOISON;
  @ZRG_ARSSLIM; @ZRG_AMHOOKS; @ZRG_ATP; @ZRT_d_60_rz; @ZRG_d_60_rz; @rc]). zport_use.
  intros until lo. intros ST CEIL LO MI -> RIMG RSTK. atop_facts.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  word_range sp SPR.
  carve_frame 16%nat ST.
  do 2 step.
  zstep. step. zstep. step. if_lit.
  step. zstep. step. if_lit.
  zstep. zstep. step. if_lit.
  zstep. step. step. step. zstep. zstep. zstep. zstep. zstep.
  lstep. zstep. step. step. if_lit.
  step. zstep. step. if_lit.
  do 4 step.
  release_frame FR ST (bv_unsigned sp). finish.
Qed.

Lemma rz2log2048_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 16 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 2048 ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF segs RNG (rz2log_post 7 ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_rz + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_rz za_rss za_cp za_lsan za_hooks za_mhs d_52_rz d_60_rz d_128_rz d_132_rz
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rz d_160_rz d_192_rz d_232_rz d_260_rz ALSAN_TLSOFF ACANPOISON ARSSLIM
  AMHOOKS ATP ZCA_rz ZOK_rz ZCA_rss ZOK_rss ZCA_cp ZOK_cp ZCA_lsan ZOK_lsan ZCA_hooks ZOK_hooks ZCA_mhs ZOK_mhs
  ZRO_d_52_rz ZRG_d_52_rz ZRG_ALSAN_TLSOFF ZRG_ACANPOISON ZRG_ARSSLIM ZRG_AMHOOKS ZRG_ATP ZRT_d_60_rz ZRG_d_60_rz rc.
  ltac2:(PinC.pin_clear [@segs; @za_rz; @za_rss; @za_cp; @za_lsan; @za_hooks; @za_mhs; @d_52_rz; @d_60_rz; @d_128_rz;
  @d_132_rz; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rz; @d_160_rz; @d_192_rz; @d_232_rz; @d_260_rz; @ALSAN_TLSOFF;
  @ACANPOISON; @ARSSLIM; @AMHOOKS; @ATP; @ZCA_rz; @ZOK_rz; @ZCA_rss; @ZOK_rss; @ZCA_cp; @ZOK_cp; @ZCA_lsan; @ZOK_lsan;
  @ZCA_hooks; @ZOK_hooks; @ZCA_mhs; @ZOK_mhs; @ZRO_d_52_rz; @ZRG_d_52_rz; @ZRG_ALSAN_TLSOFF; @ZRG_ACANPOISON;
  @ZRG_ARSSLIM; @ZRG_AMHOOKS; @ZRG_ATP; @ZRT_d_60_rz; @ZRG_d_60_rz; @rc]). zport_use.
  intros until lo. intros ST CEIL LO MI -> RIMG RSTK. atop_facts.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  word_range sp SPR.
  carve_frame 16%nat ST.
  do 2 step.
  zstep. step. zstep. step. if_lit.
  step. zstep. step. if_lit.
  zstep. zstep. step. if_lit.
  zstep. step. step. step. zstep. zstep. zstep. zstep. zstep.
  lstep. zstep. step. step. if_lit.
  step. zstep. step. if_lit.
  do 4 step.
  release_frame FR ST (bv_unsigned sp). finish.
Qed.


Lemma rss_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  rw_cells segs m ARSSLIM [C1 (Z_to_bv 8 0)] ->
  rng_aimg RNG ->
  evtF segs RNG (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_rss + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_rz za_rss za_cp za_lsan za_hooks za_mhs d_52_rz d_60_rz d_128_rz d_132_rz
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rz d_160_rz d_192_rz d_232_rz d_260_rz ALSAN_TLSOFF ACANPOISON ARSSLIM
  AMHOOKS ATP ZCA_rz ZOK_rz ZCA_rss ZOK_rss ZCA_cp ZOK_cp ZCA_lsan ZOK_lsan ZCA_hooks ZOK_hooks ZCA_mhs ZOK_mhs
  ZRO_d_52_rz ZRG_d_52_rz ZRG_ALSAN_TLSOFF ZRG_ACANPOISON ZRG_ARSSLIM ZRG_AMHOOKS ZRG_ATP ZRT_d_60_rz ZRG_d_60_rz.
  ltac2:(PinC.pin_clear [@segs; @za_rz; @za_rss; @za_cp; @za_lsan; @za_hooks; @za_mhs; @d_52_rz; @d_60_rz; @d_128_rz;
  @d_132_rz; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rz; @d_160_rz; @d_192_rz; @d_232_rz; @d_260_rz; @ALSAN_TLSOFF;
  @ACANPOISON; @ARSSLIM; @AMHOOKS; @ATP; @ZCA_rz; @ZOK_rz; @ZCA_rss; @ZOK_rss; @ZCA_cp; @ZOK_cp; @ZCA_lsan; @ZOK_lsan;
  @ZCA_hooks; @ZOK_hooks; @ZCA_mhs; @ZOK_mhs; @ZRO_d_52_rz; @ZRG_d_52_rz; @ZRG_ALSAN_TLSOFF; @ZRG_ACANPOISON;
  @ZRG_ARSSLIM; @ZRG_AMHOOKS; @ZRG_ATP; @ZRT_d_60_rz; @ZRG_d_60_rz]). zport_use.
  intros until m. intros C RIMG. idtac.
  step. lstep. zstep. step. apply evtF_done. reflexivity.
Qed.

Lemma can_poison_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  rw_cells segs m ACANPOISON [C1 (Z_to_bv 8 1)] ->
  rng_aimg RNG ->
  evtF segs RNG (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_cp + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_rz za_rss za_cp za_lsan za_hooks za_mhs d_52_rz d_60_rz d_128_rz d_132_rz
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rz d_160_rz d_192_rz d_232_rz d_260_rz ALSAN_TLSOFF ACANPOISON ARSSLIM
  AMHOOKS ATP ZCA_rz ZOK_rz ZCA_rss ZOK_rss ZCA_cp ZOK_cp ZCA_lsan ZOK_lsan ZCA_hooks ZOK_hooks ZCA_mhs ZOK_mhs
  ZRO_d_52_rz ZRG_d_52_rz ZRG_ALSAN_TLSOFF ZRG_ACANPOISON ZRG_ARSSLIM ZRG_AMHOOKS ZRG_ATP ZRT_d_60_rz ZRG_d_60_rz.
  ltac2:(PinC.pin_clear [@segs; @za_rz; @za_rss; @za_cp; @za_lsan; @za_hooks; @za_mhs; @d_52_rz; @d_60_rz; @d_128_rz;
  @d_132_rz; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rz; @d_160_rz; @d_192_rz; @d_232_rz; @d_260_rz; @ALSAN_TLSOFF;
  @ACANPOISON; @ARSSLIM; @AMHOOKS; @ATP; @ZCA_rz; @ZOK_rz; @ZCA_rss; @ZOK_rss; @ZCA_cp; @ZOK_cp; @ZCA_lsan; @ZOK_lsan;
  @ZCA_hooks; @ZOK_hooks; @ZCA_mhs; @ZOK_mhs; @ZRO_d_52_rz; @ZRG_d_52_rz; @ZRG_ALSAN_TLSOFF; @ZRG_ACANPOISON;
  @ZRG_ARSSLIM; @ZRG_AMHOOKS; @ZRG_ATP; @ZRT_d_60_rz; @ZRG_d_60_rz]). zport_use.
  intros until m. intros C RIMG. idtac.
  step. lstep. step. zstep. step. apply evtF_done. reflexivity.
Qed.



Lemma lsan_disabled_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  tp = Z_to_bv 64 ATP ->
  rw_cells segs m ALSAN_TLSOFF [C8 (Z_to_bv 64 0x10)] ->
  rw_cells segs m (ATP + 0x10) [C4 (Z_to_bv 64 0)] ->
  rng_aimg RNG ->
  evtF segs RNG (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_lsan + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_rz za_rss za_cp za_lsan za_hooks za_mhs d_52_rz d_60_rz d_128_rz d_132_rz
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rz d_160_rz d_192_rz d_232_rz d_260_rz ALSAN_TLSOFF ACANPOISON ARSSLIM
  AMHOOKS ATP ZCA_rz ZOK_rz ZCA_rss ZOK_rss ZCA_cp ZOK_cp ZCA_lsan ZOK_lsan ZCA_hooks ZOK_hooks ZCA_mhs ZOK_mhs
  ZRO_d_52_rz ZRG_d_52_rz ZRG_ALSAN_TLSOFF ZRG_ACANPOISON ZRG_ARSSLIM ZRG_AMHOOKS ZRG_ATP ZRT_d_60_rz ZRG_d_60_rz.
  ltac2:(PinC.pin_clear [@segs; @za_rz; @za_rss; @za_cp; @za_lsan; @za_hooks; @za_mhs; @d_52_rz; @d_60_rz; @d_128_rz;
  @d_132_rz; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rz; @d_160_rz; @d_192_rz; @d_232_rz; @d_260_rz; @ALSAN_TLSOFF;
  @ACANPOISON; @ARSSLIM; @AMHOOKS; @ATP; @ZCA_rz; @ZOK_rz; @ZCA_rss; @ZOK_rss; @ZCA_cp; @ZOK_cp; @ZCA_lsan; @ZOK_lsan;
  @ZCA_hooks; @ZOK_hooks; @ZCA_mhs; @ZOK_mhs; @ZRO_d_52_rz; @ZRG_d_52_rz; @ZRG_ALSAN_TLSOFF; @ZRG_ACANPOISON;
  @ZRG_ARSSLIM; @ZRG_AMHOOKS; @ZRG_ATP; @ZRT_d_60_rz; @ZRG_d_60_rz]). zport_use.
  intros until m. intros -> C1 C2 RIMG. idtac.
  step. step. zstep. lstep. zstep. step. apply evtF_done. reflexivity.
Qed.


Lemma run_malloc_hooks_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv segs m ->
  rw_cells segs m AMHOOKS [C8 (Z_to_bv 64 0)] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF segs RNG (fun ms' => exists a0' a2' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1 a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_hooks + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_rz za_rss za_cp za_lsan za_hooks za_mhs d_52_rz d_60_rz d_128_rz d_132_rz
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rz d_160_rz d_192_rz d_232_rz d_260_rz ALSAN_TLSOFF ACANPOISON ARSSLIM
  AMHOOKS ATP ZCA_rz ZOK_rz ZCA_rss ZOK_rss ZCA_cp ZOK_cp ZCA_lsan ZOK_lsan ZCA_hooks ZOK_hooks ZCA_mhs ZOK_mhs
  ZRO_d_52_rz ZRG_d_52_rz ZRG_ALSAN_TLSOFF ZRG_ACANPOISON ZRG_ARSSLIM ZRG_AMHOOKS ZRG_ATP ZRT_d_60_rz ZRG_d_60_rz rc.
  ltac2:(PinC.pin_clear [@segs; @za_rz; @za_rss; @za_cp; @za_lsan; @za_hooks; @za_mhs; @d_52_rz; @d_60_rz; @d_128_rz;
  @d_132_rz; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rz; @d_160_rz; @d_192_rz; @d_232_rz; @d_260_rz; @ALSAN_TLSOFF;
  @ACANPOISON; @ARSSLIM; @AMHOOKS; @ATP; @ZCA_rz; @ZOK_rz; @ZCA_rss; @ZOK_rss; @ZCA_cp; @ZOK_cp; @ZCA_lsan; @ZOK_lsan;
  @ZCA_hooks; @ZOK_hooks; @ZCA_mhs; @ZOK_mhs; @ZRO_d_52_rz; @ZRG_d_52_rz; @ZRG_ALSAN_TLSOFF; @ZRG_ACANPOISON;
  @ZRG_ARSSLIM; @ZRG_AMHOOKS; @ZRG_ATP; @ZRT_d_60_rz; @ZRG_d_60_rz; @rc]). zport_use.
  intros until lo. intros ST CEIL LO MI HK RIMG RSTK. idtac.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  word_range sp SPR.
  carve_frame 32%nat ST.
  do 5 step.
  do 2 step.
  step. step.
  step. zstep. step. step. if_lit.
  do 6 step.
  release_frame FR ST (bv_unsigned sp). finish.
Qed.
End CANSEC1.
End ZPORT.

(** The six functions' contracts over the family's symbol record [SY]: the walks with the record's fields and the
    image's extent 0x10000 .. 0x5f7000 (from [IMG]).  Section ZPORT's lemmas take the code facts of all six functions
    ([CODE_<f>]) and the facts of the two constants RZSize2Log loads ([RO_d_52], [RG_d_52], [RO_d_60], [RG_d_60]),
    so each theorem does; [d_<n>] are item parameters (no symbol).  The contract of DisabledInThisThread names the
    cell ATP + 0x10 by its own definition, ALSAN_CNT. *)
Section CLOSE.
Context {rc : runConstT} (segs : list Segment) (SY : AsanS.t) (d_52 d_60 d_128 d_132 d_160 d_192 d_232 d_260 : Z).
Hypothesis CODE_rz : code_ok segs (AsanS.s__ZN6__asanL10RZSize2LogEj SY) (_ZN6__asanL10RZSize2LogEj_items d_52 d_60
  d_128 d_132 (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY) d_160 d_192 d_232 d_260).
Hypothesis CODE_rss : code_ok segs (AsanS.s__ZN11__sanitizer18IsRssLimitExceededEv SY)
  (rss_limit_exceeded_items (AsanS.s__ZN11__sanitizerL18rss_limit_exceededE SY)).
Hypothesis CODE_cp : code_ok segs (AsanS.s__ZN6__asan15CanPoisonMemoryEv SY)
  (_ZN6__asan15CanPoisonMemoryEv_items (AsanS.s__ZN6__asanL17can_poison_memoryE SY)).
Hypothesis CODE_lsan : code_ok segs (AsanS.s__ZN6__lsan20DisabledInThisThreadEv SY)
  (_ZN6__lsan20DisabledInThisThreadEv_items (AsanS.ALSAN_TLSOFF SY)).
Hypothesis CODE_hooks : code_ok segs (AsanS.s__ZN11__sanitizer14RunMallocHooksEPvm SY)
  (_ZN11__sanitizer14RunMallocHooksEPvm_items (AsanS.s___sanitizer_malloc_hook SY)
     (AsanS.s__ZN11__sanitizerL7MFHooksE SY)).
Hypothesis CODE_mhs : code_ok segs (AsanS.s___sanitizer_malloc_hook SY) malloc_hook_stub_items.
Hypothesis RO_d_52 : ro_bytes_b segs d_52 (cbytes (C8 (Z_to_bv 64 0x218a392cd3d5dbf%Z))) = true.
Hypothesis RG_d_52 : (0x10000 <= d_52 /\ d_52 + 0x1000 <= 0x5f7000)%Z.
Hypothesis RO_d_60 : ro_bytes_b segs d_60 ZT_d_60_rz = true.
Hypothesis RG_d_60 : (0x10000 <= d_60 /\ d_60 + 0x1000 <= 0x5f7000)%Z.
Hypothesis IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? 0x5e7000)%Z = true.

Local Abbreviation aals_walk L := (L segs (AsanS.s__ZN6__asanL10RZSize2LogEj SY)
  (AsanS.s__ZN11__sanitizer18IsRssLimitExceededEv SY) (AsanS.s__ZN6__asan15CanPoisonMemoryEv SY)
  (AsanS.s__ZN6__lsan20DisabledInThisThreadEv SY) (AsanS.s__ZN11__sanitizer14RunMallocHooksEPvm SY)
  (AsanS.s___sanitizer_malloc_hook SY) d_52 d_60 d_128 d_132 (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY)
  d_160 d_192 d_232 d_260 (AsanS.ALSAN_TLSOFF SY) (AsanS.s__ZN6__asanL17can_poison_memoryE SY)
  (AsanS.s__ZN11__sanitizerL18rss_limit_exceededE SY) (AsanS.s__ZN11__sanitizerL7MFHooksE SY) (AsanS.ATP SY)
  (proj1 CODE_rz) (proj2 CODE_rz) (proj1 CODE_rss) (proj2 CODE_rss) (proj1 CODE_cp) (proj2 CODE_cp)
  (proj1 CODE_lsan) (proj2 CODE_lsan) (proj1 CODE_hooks) (proj2 CODE_hooks) (proj1 CODE_mhs) (proj2 CODE_mhs)
  RO_d_52 RG_d_52 (AsanS.ALSAN_TLSOFF_rng SY) (AsanS.s__ZN6__asanL17can_poison_memoryE_rng SY)
  (AsanS.s__ZN11__sanitizerL18rss_limit_exceededE_rng SY) (AsanS.s__ZN11__sanitizerL7MFHooksE_rng SY)
  (AsanS.ATP_rng SY) RO_d_60 RG_d_60) (only parsing).

Theorem rz2log16_c_w : _ZN6__asanL10RZSize2LogEj_c.rz2log16.rz2log16_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  unfold _ZN6__asanL10RZSize2LogEj_c.rz2log16.rz2log16_c. rewrite EI.
  rewrite <- (Z.add_0_r (AsanS.s__ZN6__asanL10RZSize2LogEj SY)).
  exact (aals_walk rz2log16_spec).
Qed.

Theorem rz2log2048_c_w : _ZN6__asanL10RZSize2LogEj_c.rz2log2048.rz2log2048_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  unfold _ZN6__asanL10RZSize2LogEj_c.rz2log2048.rz2log2048_c. rewrite EI.
  rewrite <- (Z.add_0_r (AsanS.s__ZN6__asanL10RZSize2LogEj SY)).
  exact (aals_walk rz2log2048_spec).
Qed.

Theorem rss_c_w : _ZN11__sanitizer18IsRssLimitExceededEv_c.rss.rss_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  unfold _ZN11__sanitizer18IsRssLimitExceededEv_c.rss.rss_c. rewrite EI.
  rewrite <- (Z.add_0_r (AsanS.s__ZN11__sanitizer18IsRssLimitExceededEv SY)).
  exact (aals_walk rss_spec).
Qed.

Theorem can_poison_c_w : _ZN6__asan15CanPoisonMemoryEv_c.can_poison.can_poison_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  unfold _ZN6__asan15CanPoisonMemoryEv_c.can_poison.can_poison_c. rewrite EI.
  rewrite <- (Z.add_0_r (AsanS.s__ZN6__asan15CanPoisonMemoryEv SY)).
  exact (aals_walk can_poison_spec).
Qed.

Theorem lsan_disabled_c_w : _ZN6__lsan20DisabledInThisThreadEv_c.lsan_disabled.lsan_disabled_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  unfold _ZN6__lsan20DisabledInThisThreadEv_c.lsan_disabled.lsan_disabled_c. rewrite EI.
  intros until m. intros TP C1 C2 RI.
  assert (E : _ZN6__lsan20DisabledInThisThreadEv_c.lsan_disabled.ALSAN_CNT SY = AsanS.ATP SY + 0x10).
  { unfold _ZN6__lsan20DisabledInThisThreadEv_c.lsan_disabled.ALSAN_CNT, AsanS.ATP. lia. }
  rewrite E in C2.
  rewrite <- (Z.add_0_r (AsanS.s__ZN6__lsan20DisabledInThisThreadEv SY)).
  exact (aals_walk lsan_disabled_spec RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 t3 t4 t5 t6 F fc m TP C1 C2 RI).
Qed.

Theorem run_malloc_hooks_c_w : _ZN11__sanitizer14RunMallocHooksEPvm_c.run_malloc_hooks.run_malloc_hooks_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  unfold _ZN11__sanitizer14RunMallocHooksEPvm_c.run_malloc_hooks.run_malloc_hooks_c. rewrite EI.
  rewrite <- (Z.add_0_r (AsanS.s__ZN11__sanitizer14RunMallocHooksEPvm SY)).
  exact (aals_walk run_malloc_hooks_spec).
Qed.
End CLOSE.
