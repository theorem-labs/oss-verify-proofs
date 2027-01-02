(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: poison_core, poison_shadow_spec, poison_core0, poison_shadow_spec0,
   poison_shadow_spec_k, poison_shadow_spec0_k of F_apoison.v, F_apoison0.v restated for any image and code address (1
   function stepped by the shared step from code hypotheses; 22 per-build addresses as section variables with range
   facts), from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apoison.v (lines 17-165:
   its definitions, tactics and lemmas, poison_core, poison_shadow_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apoison0.v (lines 18-178: its
   definitions, tactics and lemmas, poison_core0, poison_shadow_spec0, poison_shadow_spec_k, poison_shadow_spec0_k among
   them), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that load the ASan image
   (AsanW/AImg, AsanW/AProto, AsanW/ABase, AsanW/F_memset, AsanW/AKit) dropped, so that this file loads no image;
   imported at their places: the modules AImg, AProto, ABase, AKit of AsanW/KitCore (which hold the names this file used
   from them) and Spec/AsanEmbed, Prog/ATypes (which they exported); required there: LibA/SysStepF, Prog/AGen (which
   they loaded, for the same effects); lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 7 section
   lemmas; goals of numerals alone in poison_tail, poison_core, poison_shadow_spec, poison_core0 and
   poison_shadow_spec0 closed by a boolean computation (the tactic zcl_lia) in place of lia. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   2 comments are reworded; 1 comment is removed. *)
(* PoisonQShared.v (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypotheses
   hold; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import SymCall SymRet SymZb SymAcc SymStore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require MemsetShared.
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
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
(* zcl_lia closes a closed goal (no evar, no variable) by a boolean over its numerals; any other goal goes to lia. *)
Local Ltac zcl_lia :=
  lazymatch goal with
  | |- ?g =>
    first
      [ assert_fails (idtac; has_evar g);
        assert_fails (idtac; match goal with |- context [?x] => is_var x end);
        lazymatch g with
        | (_ <= _ < _)%Z => split; [apply Z.leb_le | apply Z.ltb_lt]; reflexivity
        | (_ <= _ <= _)%Z => split; apply Z.leb_le; reflexivity
        | (_ < _ < _)%Z => split; apply Z.ltb_lt; reflexivity
        | (_ < _ <= _)%Z => split; [apply Z.ltb_lt | apply Z.leb_le]; reflexivity
        | (_ <= _)%Z => apply Z.leb_le; reflexivity
        | (_ < _)%Z => apply Z.ltb_lt; reflexivity
        | (_ <> _)%Z => apply Z.eqb_neq; reflexivity
        end
      | lia ]
  end.
Definition _ZN6__asan12PoisonShadowEmmh_items (d_36 d_60 d_92 d_100 d_128 d_156 d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_644 d_684 d_700 c_720 s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 d_1160 d_1172 d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv : Z) : list item := [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
   IW 0x01513423; IW 0x00060a63; IA 13 d_36; IL (load_word 0 13 13) d_36 4; IW 0x0230000f; IW 0x0a068a63;
   IW 0x00757693; IW 0x42069863; IA 13 d_60; IL (load_word 3 13 13) d_60 4; IW 0x0006b483; IW 0xfff48693;
   IW 0x00d4b733; IW 0xfff70713; IW 0x00d77733; IW 0x1ca77c63; IA 15 d_92; IL (load_word 3 15 15) d_92 4;
   IA 16 d_100; IL (load_word 3 16 16) d_100 4; IW 0x0007b883; IW 0x00083783; IW 0xfff88813; IW 0x00a87463;
   IW 0x1aa7fa63; IA 5 d_128; IL (load_word 3 5 5) d_128 4; IW 0x0002be03; IW 0x003e5313; IW 0x009303b3;
   IW 0x00ae6463; IW 0x0ca3e463; IA 28 d_156; IL (load_word 3 28 28) d_156 4; IW 0x04ee4e03; IW 0x3e0e1063;
   IW 0x04088e63; IW 0x0038d393; IW 0x00d383b3; IW 0x06a3fe63; IW 0x00148393; IW 0x00a86863; IW 0x0037de13;
   IW 0x007e0e33; IW 0x09c57a63; IW 0x00178e13; IW 0x3bc56a63; IW 0x00730333; IW 0x00335313; IW 0x0480006f;
   IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x00813a83;
   IW 0x04010113; IW 0x00008067; IW 0x04048463; IW 0x0036d313; IW 0x00930333; IW 0x00030663; IW 0x00130313;
   IW 0x36656663; IW 0x00138393; IW 0x0033d313; IW 0x00d30333; IW 0x02a37a63; IW 0x3580006f; IW 0x02048663;
   IW 0x0036d313; IW 0x00930333; IW 0x02030063; IW 0x00130313; IW 0x00657c63; IW 0x33c0006f; IW 0x00130313;
   IW 0x00335313; IW 0xfff30313; IW 0x32a36663; IW 0x0002b383; IW 0x0033d293; IW 0x00928333; IW 0x00a3e463;
   IW 0x0ca36063; IA 7 d_156; IL (load_word 3 7 7) d_156 4; IW 0x04e3c383; IW 0x08039063; IW 0x02088c63;
   IW 0x0038d893; IW 0x00d888b3; IW 0x04a8fc63; IW 0x00148893; IW 0x00a86863; IW 0x0037d813; IW 0x01180833;
   IW 0x09057663; IW 0x00178793; IW 0x04f56a63; IW 0x011288b3; IW 0x0038d793; IW 0x0240006f; IW 0x06048263;
   IW 0x0036d793; IW 0x009787b3; IW 0x00078663; IW 0x00178793; IW 0x02f56863; IW 0x00130313; IW 0x00335793;
   IW 0x00d787b3; IW 0x04a7f863; IW 0x01c0006f; IW 0x04048463; IW 0x0036d793; IW 0x009787b3; IW 0x02078e63;
   IW 0x00178793; IW 0x02f57a63; IA 10 d_512; IA 11 d_516; IL (addi_word 10 10) d_512 8;
   IL (addi_word 12 11) d_516 8; IW 0x02f00593; IW 0x00000693; IW 0x00000713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IW 0x00128293; IW 0x0032d793; IW 0xfff78793; IW 0xfca7eae3;
   IW 0x0075f793; IW 0x26079a63; IW 0x00b505b3; IW 0xff858593; IW 0x04b77263; IA 14 d_92;
   IL (load_word 3 14 14) d_92 4; IA 15 d_100; IL (load_word 3 15 15) d_100 4; IW 0x00073883; IW 0x0007b703;
   IW 0xfff88813; IW 0x00b87463; IW 0x02b77063; IA 15 d_128; IL (load_word 3 15 15) d_128 4; IW 0x0007b303;
   IW 0x00335793; IW 0x009782b3; IW 0x12b36263; IW 0x12b2f063; IA 13 d_644; IL (load_word 3 19 13) d_644 4;
   IW 0x0009b303; IW 0x22030c63; IW 0x00355693; IW 0x0035d593; IW 0x00d48533; IW 0x00158913; IW 0x40d90433;
   IW 0x0c061063; IA 11 d_684; IL (load_word 3 11 11) d_684 4; IW 0x0785b583; IW 0x0ab46863; IA 11 d_700;
   IL (load_word 3 20 11) d_700 4; IW 0x000a3583; IW 0x00059c63; IW 0x00050a93; IJ 1 c_720; IW 0x00050593;
   IW 0x000a8513; IW 0x00ba3023; IW 0xfff58613; IW 0x00c5f633; IW 0x20061063; IW 0x00990a33; IW 0x00b50633;
   IW 0x40b005b3; IW 0xfff60613; IW 0x00b674b3; IW 0x00ba7933; IW 0x0724f663; IW 0x00a48a63; IW 0x0009b683;
   IW 0x40a48633; IW 0x00000593; IW 0x000680e7; IW 0x012a0c63; IW 0x0009b683; IW 0x412a0633; IW 0x00090513;
   IW 0x00000593; IW 0x000680e7; IW 0xfff90593; IW 0x00100693; IW 0x00048513; IW 0x00000613; IW 0x03813083;
   IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x00813a83; IW 0x04010113;
   IJ 0 s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb; IW 0x00060593; IW 0x00c0006f; IW 0x0009b303;
   IW 0x00000593; IW 0x00040613; IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983;
   IW 0x01013a03; IW 0x00813a83; IW 0x04010113; IW 0x00030067; IA 6 d_156; IL (load_word 3 6 6) d_156 4;
   IW 0x04e34303; IW 0x08031e63; IW 0x04088063; IW 0x0038d893; IW 0x00d888b3; IW 0x06b8f063; IW 0x00148893;
   IW 0x00b86863; IW 0x00375813; IW 0x01180833; IW 0xeb05fae3; IW 0x00170713; IW 0x06e5e863; IW 0x011787b3;
   IW 0x0037d793; IW 0x00d786b3; IW 0xe8b6fee3; IW 0x05c0006f; IW 0x04048463; IW 0x0036d713; IW 0x00970733;
   IW 0x00070663; IW 0x00170713; IW 0x04e5e263; IW 0x00128293; IW 0x0032d713; IW 0x00d706b3; IW 0xe6b6f8e3;
   IW 0x0300006f; IW 0xe60484e3; IW 0x0036d693; IW 0x009686b3; IW 0xe4068ee3; IW 0x00168693; IW 0xe4d5fae3;
   IW 0x0140006f; IW 0x00178793; IW 0x0037d793; IW 0xfff78793; IW 0xe4b7f0e3; IA 10 d_512; IA 11 d_1100;
   IL (addi_word 10 10) d_512 8; IL (addi_word 12 11) d_1100 8; IW 0x03100593; IW 0x00000693; IW 0x00000713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_512; IA 11 d_1132; IL (addi_word 10 10) d_512 8;
   IL (addi_word 12 11) d_1132 8; IW 0x02700593; IW 0x00000693; IW 0x00000713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 6 d_1160; IL (load_word 3 6 6) d_1160 4; IW 0xcc0308e3;
   IA 10 d_1172; IL (load_word 3 10 10) d_1172 4; IW 0x00052503; IW 0x04051c63; IW 0x0000006f; IA 10 d_512;
   IA 11 d_1196; IL (addi_word 10 10) d_512 8; IL (addi_word 12 11) d_1196 8; IW 0x03000593; IW 0x00000693;
   IW 0x00000713; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_512; IA 11 d_1228;
   IL (addi_word 10 10) d_512 8; IL (addi_word 12 11) d_1228 8; IW 0x03200593; IW 0x00000693; IW 0x00000713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_1256; IL (addi_word 10 10) d_1256 4;
   IJ 1 s__ZN11__sanitizer8RawWriteEPKc; IJ 1 s__ZN11__sanitizer3DieEv; IJ 1 s__ZN11__sanitizer5AbortEv].
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section ZPORT.
Variable segs : list Segment.
Variable za : Z.
Variable d_36 : Z.
Variable d_512 : Z.
Variable d_516 : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z.
Variable d_684 : Z.
Variable c_720 : Z.
Variable s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb : Z.
Variable d_1100 : Z.
Variable d_1132 : Z.
Variable d_1196 : Z.
Variable d_1228 : Z.
Variable d_1256 : Z.
Variable s__ZN11__sanitizer8RawWriteEPKc : Z.
Variable s__ZN11__sanitizer3DieEv : Z.
Variable s__ZN11__sanitizer5AbortEv : Z.
Variable L_92ab8 : Z.
Variable L_92ebc : Z.
Variable L_9b5e0 : Z.
Variable L_9f1f8 : Z.
Variable L_a19f8 : Z.
Variable L_a26e0 : Z.
Variable L_133528 : Z.
Hypothesis ZCA : code_at segs za (fill za (_ZN6__asan12PoisonShadowEmmh_items d_36 (d_684 + 0x10) (d_684 + 0x18) (d_684 + 0x20) (d_684 + 0x28) (d_684 + 0x8) d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy (d_684 + 0x30) d_684 (d_684 - 0x10) c_720 s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 (d_684 + 0x50) (d_684 + 0x58) d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv)).
Hypothesis ZOK : items_okb za 0 (_ZN6__asan12PoisonShadowEmmh_items d_36 (d_684 + 0x10) (d_684 + 0x18) (d_684 + 0x20) (d_684 + 0x28) (d_684 + 0x8) d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy (d_684 + 0x30) d_684 (d_684 - 0x10) c_720 s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 (d_684 + 0x50) (d_684 + 0x58) d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv) = true.
Hypothesis ZRG_d_36 : (0x10000 <= d_36 /\ d_36 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_d_684 : (0x10000 <= d_684 /\ d_684 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_92ab8 : (0x10000 <= L_92ab8 /\ L_92ab8 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_92ebc : (0x10000 <= L_92ebc /\ L_92ebc + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_9b5e0 : (0x10000 <= L_9b5e0 /\ L_9b5e0 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_9f1f8 : (0x10000 <= L_9f1f8 /\ L_9f1f8 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_a19f8 : (0x10000 <= L_a19f8 /\ L_a19f8 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_a26e0 : (0x10000 <= L_a26e0 /\ L_a26e0 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_133528 : (0x10000 <= L_133528 /\ L_133528 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZCA_memset : code_at segs L_92ebc (fill L_92ebc MemsetShared.memset_items).
Hypothesis ZOK_memset : items_okb L_92ebc 0 MemsetShared.memset_items = true.
Definition zc_memset := @MemsetShared.memset_spec segs L_92ebc ZCA_memset ZOK_memset.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, d_36, d_512, d_516, s__ZN11__sanitizer11CheckFailedEPKciS1_yy, d_684, c_720, s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb, d_1100, d_1132, d_1196, d_1228, d_1256, s__ZN11__sanitizer8RawWriteEPKc, s__ZN11__sanitizer3DieEv, s__ZN11__sanitizer5AbortEv, L_92ab8, L_92ebc, L_9b5e0, L_9f1f8, L_a19f8, L_a26e0, L_133528, ZCA, ZOK, ZRG_d_36, ZRG_d_684, ZRG_L_92ab8, ZRG_L_92ebc, ZRG_L_9b5e0, ZRG_L_9f1f8, ZRG_L_a19f8, ZRG_L_a26e0, ZRG_L_133528, ZCA_memset, ZOK_memset) as ZU; clear ZU.
Local Ltac zstep ::= try ret_norm; pcnorm; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN6__asan12PoisonShadowEmmh_items : simpl never.
Local Arguments MemsetShared.memset_items : simpl never.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.
Local Ltac if_lit ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ assert_fails (idtac; match c with context [?x] => is_var x end);
            let v := eval vm_compute in c in replace c with v by (vm_compute; reflexivity); cbv iota; pcnorm
          | let K := fresh "ZK" in destruct c eqn:K; zify_cond K; try (exfalso; lia); pcnorm ]
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => idtac
  end.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
Definition poison_cells (m : amem) : Prop :=
     rw_cells segs m d_684 [C8 (Z_to_bv 64 L_133528); C8 (Z_to_bv 64 L_9f1f8); C8 (Z_to_bv 64 L_a19f8);
                               C8 (Z_to_bv 64 (L_a26e0 + 0x8)); C8 (Z_to_bv 64 (L_a26e0 + 0x10)); C8 (Z_to_bv 64 L_a26e0)]
  /\ rw_cells segs m (d_684 + 0x30) [C8 (Z_to_bv 64 (L_9b5e0 + 0x8))]
  /\ rw_cells segs m L_9b5e0 [C8 (Z_to_bv 64 L_92ab8); C8 (Z_to_bv 64 L_92ebc)]
  /\ rw_cells segs m L_a19f8 [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells segs m L_a26e0 [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
  /\ rw_cells segs m d_36 [C1 (Z_to_bv 8 1)]
  /\ rw_cells segs m (L_133528 + 0x78) [C8 (Z_to_bv 64 18446744073709551615)].

Lemma poison_cells_frame : forall m m' W,
  poison_cells m -> munch W m m' -> wmono segs m m' ->
  Forall (fun iv => AIMG_HI <= fst iv) W -> poison_cells m'.
Proof using segs d_36 d_684 L_92ab8 L_92ebc L_9b5e0 L_9f1f8 L_a19f8 L_a26e0 L_133528 ZRG_d_36 ZRG_d_684 ZRG_L_9b5e0
  ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_133528. ltac2:(PinC.pin_clear [@segs; @d_36; @d_684; @L_92ab8; @L_92ebc; @L_9b5e0;
  @L_9f1f8; @L_a19f8; @L_a26e0; @L_133528; @ZRG_d_36; @ZRG_d_684; @ZRG_L_9b5e0; @ZRG_L_a19f8; @ZRG_L_a26e0;
  @ZRG_L_133528; @za; @d_512; @d_516; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @c_720;
  @s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb; @d_1100; @d_1132; @d_1196; @d_1228; @d_1256;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @s__ZN11__sanitizer5AbortEv; @ZCA; @ZOK; @ZRG_L_92ab8;
  @ZRG_L_92ebc; @ZRG_L_9f1f8; @ZCA_memset; @ZOK_memset]).
  intros m m' W PC MU WM HW.
  assert (D : forall A n, A + n <= AIMG_HI -> disjoint_from W A n).
  { intros A n HA. clear MU. induction HW as [|[lo hi] W H1 H2 IH]; cbn in *; [exact I|]. split; [lia| exact IH]. }
  unfold poison_cells, AIMG_HI in *.
  destruct PC as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  repeat split; (eapply rw_cells_transport; [eassumption | exact MU | exact WM | apply D; cbn; lia]).
Qed.

Definition poison_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (addr size v lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (shad addr) [CB (Z.to_nat (shlen size)) (repeat (Z_to_bv 8 v) (Z.to_nat (shlen size)))].

End CANSEC1.
Local Ltac poison_tail sp v MU WM DST RSH FR ST :=
  do 3 step; do 8 step; step;
  eapply evtF_mono;
  [ call_entry ZCA_memset; eapply zc_memset;
    [ rewrite !unsigned_lit by (unfold shlen in *; rewrite ?Z.shiftr_div_pow2 in * by zcl_lia;
      Z.div_mod_to_equations; lia); exact DST
    | assumption
    | rewrite !unsigned_lit by (unfold shlen in *; rewrite ?Z.shiftr_div_pow2 in * by zcl_lia;
      Z.div_mod_to_equations; lia); exact RSH ]
  | ];
  let ms' := fresh "ms'" in let PO := fresh "PO" in let MU2 := fresh "MU2" in let WM2 := fresh "WM2" in
  let MI2 := fresh "MI2" in let DST2 := fresh "DST2" in let FR' := fresh "FR'" in let ST' := fresh "ST'" in
  intros ms' PO; unfold MemsetShared.memset_post in PO; unfold poison_post; destruct_exs PO;
  destruct PO as (-> & MU2 & WM2 & MI2 & DST2);
  rewrite !unsigned_lit in MU2, DST2 by (unfold shlen in *; rewrite ?Z.shiftr_div_pow2 in * by zcl_lia;
    Z.div_mod_to_equations; lia);
  rewrite ?unsigned_lit in DST2 by lia; rewrite ?(Z.mod_small v 256) in DST2 by lia; change (0 mod 256) with 0 in DST2;
  do 16 eexists; split; [reflexivity|];
  split; [eapply munch_trans; [exact MU|]; eapply munch_weaken; [| exact MU2]; let xq := fresh in let Hxq := fresh in intros xq Hxq; cbn in Hxq |- *; tauto |];
  split; [eapply wmono_trans; [exact WM| exact WM2] |]; split; [exact MI2|];
  split; [| exact DST2];
  pose proof (rw_cells_transport segs _ _ _ _ _ FR MU2 WM2 ltac:(cbn [disjoint_from cells_size csize]; lia)) as FR';
  pose proof (stk_transport_disjoint segs _ _ _ _ _ ST MU2 WM2 ltac:(cbn [disjoint_from]; lia)) as ST';
  eapply stk_release in FR'; [| exact ST' | lia]; cbn [cells_size csize Nat.add] in FR';
  match type of FR' with stk _ _ _ ?hi => replace hi with (bv_unsigned sp) in FR' by lia end; exact FR'.

Section CANSEC2. Context {rc : runConstT}.
Lemma poison_core : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m m1 : amem) (addr size v lo : Z) (junk fj : list byte),
  stk segs m1 lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m1 ->
  poison_cells m1 ->
  rw_cells segs m1 (bv_unsigned sp + -64) [CB 8 fj; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m m1 -> wmono segs m m1 ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells segs m1 (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF segs RNG (poison_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr size v lo m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 addr) (Z_to_bv 64 size) (Z_to_bv 64 v) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x34)) fc None m1 (seg_rom segs)).
Proof using segs za d_36 d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_684 c_720
  s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc
  s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv L_92ab8 L_92ebc L_9b5e0 L_9f1f8 L_a19f8 L_a26e0 L_133528 ZCA ZOK
  ZRG_d_36 ZRG_d_684 ZRG_L_92ab8 ZRG_L_92ebc ZRG_L_9b5e0 ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_133528 ZCA_memset
  ZOK_memset rc. ltac2:(PinC.pin_clear [@segs; @za; @d_36; @d_512; @d_516; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @d_684; @c_720; @s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb; @d_1100; @d_1132; @d_1196; @d_1228; @d_1256;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @s__ZN11__sanitizer5AbortEv; @L_92ab8; @L_92ebc;
  @L_9b5e0; @L_9f1f8; @L_a19f8; @L_a26e0; @L_133528; @ZCA; @ZOK; @ZRG_d_36; @ZRG_d_684; @ZRG_L_92ab8; @ZRG_L_92ebc;
  @ZRG_L_9b5e0; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_133528; @ZCA_memset; @ZOK_memset; @rc]). zport_use.
  intros until fj. intros ST CEIL LO MI PC FR MU WM AL SL SZ HI HE V V0 DST RIMG RSTK RSH.
  atop_facts. destruct PC as (GOT & GOTMS & REAL & SHB & LAY & CANP & THR).
  unfold ablk, AIMG_HI, KLS in HI.
  assert (SHR : 0x800b6e00 <= shad addr /\ shad addr + shlen size <= 0x10007fff8000 /\ 0 < shlen size).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by zcl_lia. change (2^3) with 8.
    Z.div_mod_to_equations. lia. }
  zstep. step. if_cases K1; zify_cond K1.
  { exfalso. apply K1. change 7 with (Z.ones 3). rewrite Z.land_ones by zcl_lia. change (2^3) with 8. exact AL. }
  do 3 step.
  do 4 zstep.
  match goal with |- context [Z.land ?x 2147450879] => let v := eval vm_compute in (Z.land x 2147450879) in change (Z.land x 2147450879) with v end.
  step. if_cases K2; zify_cond K2.
  2: do 6 step.
  2: zstep; step; if_cases K3; zify_cond K3; [| exfalso; lia].
  2: do 3 step; do 2 zstep.
  2: step; if_cases K4; zify_cond K4; [exfalso; lia|].
  2: step; if_cases K5; zify_cond K5; [| exfalso; lia].
  2: step; do 2 zstep.
  2: step; if_cases K6; zify_cond K6; [exfalso; lia|].
  2: step; if_cases K7; zify_cond K7; [| exfalso; lia].
  all: zstep; step; if_cases K8; zify_cond K8;
       [ exfalso; apply K8; change 7 with (Z.ones 3); rewrite Z.land_ones by zcl_lia; change (2^3) with 8; exact SL |].
  all: do 2 zstep.
  all: step; if_cases K9; zify_cond K9.
  all: try (exfalso; lia).
  2: do 6 step; zstep.
  2: step; if_cases K10; zify_cond K10; [| exfalso; lia].
  2: do 3 step; do 2 zstep.
  2: step; if_cases K11; zify_cond K11; [exfalso; lia|].
  2: step; if_cases K12; zify_cond K12; [exfalso; lia|].
  all: do 3 step.
  all: step; if_lit.
  all: do 5 zstep.
  all: replace ((Z.shiftr (addr + size + -8) 3 + 1) mod 18446744073709551616 - Z.shiftr addr 3) with (shlen size)
      by (unfold shlen; rewrite !Z.shiftr_div_pow2 by zcl_lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
  all: change (2147450880 + Z.shiftr addr 3) with (shad addr).
  all: step; if_cases KV; zify_cond KV;
      [| do 2 step; lstep; step; if_cases KT; zify_cond KT;
         [| exfalso; rewrite ?Z.mod_small in KT by (unfold shlen; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia); lia]].
  all: poison_tail sp v MU WM DST RSH FR ST.
Qed.

Lemma poison_shadow_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size v lo : Z) (junk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells segs m (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF segs RNG (poison_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr size v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs za d_36 d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_684 c_720
  s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc
  s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv L_92ab8 L_92ebc L_9b5e0 L_9f1f8 L_a19f8 L_a26e0 L_133528 ZCA ZOK
  ZRG_d_36 ZRG_d_684 ZRG_L_92ab8 ZRG_L_92ebc ZRG_L_9b5e0 ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_133528 ZCA_memset
  ZOK_memset rc. ltac2:(PinC.pin_clear [@segs; @za; @d_36; @d_512; @d_516; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @d_684; @c_720; @s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb; @d_1100; @d_1132; @d_1196; @d_1228; @d_1256;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @s__ZN11__sanitizer5AbortEv; @L_92ab8; @L_92ebc;
  @L_9b5e0; @L_9f1f8; @L_a19f8; @L_a26e0; @L_133528; @ZCA; @ZOK; @ZRG_d_36; @ZRG_d_684; @ZRG_L_92ab8; @ZRG_L_92ebc;
  @ZRG_L_9b5e0; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_133528; @ZCA_memset; @ZOK_memset; @rc]). zport_use.
  intros until junk. intros ST CEIL LO MI PC -> -> -> AL SL SZ HI HE V V0 DST RIMG RSTK RSH.
  atop_facts. pose proof PC as PC'. destruct PC' as (GOT & GOTMS & REAL & SHB & LAY & CANP & THR).
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof HI as HI'. unfold ablk, AIMG_HI, KLS in HI'.
  assert (SHR : 0x800b6e00 <= shad addr /\ shad addr + shlen size <= 0x10007fff8000 /\ 0 < shlen size).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by zcl_lia. change (2^3) with 8.
    Z.div_mod_to_equations. lia. }
  word_range sp SPR.
  carve_frame 64%nat ST.
  do 8 step.
  step. if_cases KV; zify_cond KV.
  2: step; lstep; step; step; if_lit.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         eapply (poison_core RNG ra sp gp tp t0 t1 t2 s0 s1 _ _ _ a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m mm addr size v lo junk) end.
  all: try eassumption; try lia.
  all: eapply poison_cells_frame; [exact PC | exact MU | exact WM | ].
  all: apply Forall_cons; [cbn; unfold AIMG_HI; lia|]; apply Forall_cons; [cbn; unfold AIMG_HI; lia | apply Forall_nil].
Qed.
End CANSEC2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
Lemma poison_core0 : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m m1 : amem) (addr size v lo : Z) (junk fj : list byte),
  stk segs m1 lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m1 ->
  poison_cells m1 ->
  rw_cells segs m1 (bv_unsigned sp + -64) [CB 8 fj; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m m1 -> wmono segs m m1 ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 <= size -> ablk (addr - 8) (addr + size) -> addr + size < 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells segs m1 (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF segs RNG (poison_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr size v lo m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 addr) (Z_to_bv 64 size) (Z_to_bv 64 v) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x34)) fc None m1 (seg_rom segs)).
Proof using segs za d_36 d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_684 c_720
  s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc
  s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv L_92ab8 L_92ebc L_9b5e0 L_9f1f8 L_a19f8 L_a26e0 L_133528 ZCA ZOK
  ZRG_d_36 ZRG_d_684 ZRG_L_92ab8 ZRG_L_92ebc ZRG_L_9b5e0 ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_133528 ZCA_memset
  ZOK_memset rc. ltac2:(PinC.pin_clear [@segs; @za; @d_36; @d_512; @d_516; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @d_684; @c_720; @s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb; @d_1100; @d_1132; @d_1196; @d_1228; @d_1256;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @s__ZN11__sanitizer5AbortEv; @L_92ab8; @L_92ebc;
  @L_9b5e0; @L_9f1f8; @L_a19f8; @L_a26e0; @L_133528; @ZCA; @ZOK; @ZRG_d_36; @ZRG_d_684; @ZRG_L_92ab8; @ZRG_L_92ebc;
  @ZRG_L_9b5e0; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_133528; @ZCA_memset; @ZOK_memset; @rc]). zport_use.
  intros until fj. intros ST CEIL LO MI PC FR MU WM AL SL SZ HI HE V V0 DST RIMG RSTK RSH.
  atop_facts. destruct PC as (GOT & GOTMS & REAL & SHB & LAY & CANP & THR).
  pose proof HI as HI'. unfold ablk, AIMG_HI, KLS in HI'.
  assert (SHR : 0x800b6e00 <= shad addr /\ shad addr + shlen size <= 0x10007fff8000 /\ 0 <= shlen size).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by zcl_lia. change (2^3) with 8.
    Z.div_mod_to_equations. lia. }
  zstep. step. if_cases K1; zify_cond K1.
  { exfalso. apply K1. change 7 with (Z.ones 3). rewrite Z.land_ones by zcl_lia. change (2^3) with 8. exact AL. }
  do 3 step.
  do 4 zstep.
  match goal with |- context [Z.land ?x 2147450879] => let v := eval vm_compute in (Z.land x 2147450879) in change (Z.land x 2147450879) with v end.
  step. if_cases K2; zify_cond K2.
  2: do 6 step.
  2: zstep; step; if_cases K3; zify_cond K3; [| exfalso; lia].
  2: do 3 step; do 2 zstep.
  2: step; if_cases K4; zify_cond K4; [exfalso; lia|].
  2: step; if_cases K5; zify_cond K5; [| exfalso; lia].
  2: step; do 2 zstep.
  2: step; if_cases K6; zify_cond K6; [exfalso; lia|].
  2: step; if_cases K7; zify_cond K7; [| exfalso; lia].
  all: zstep; step; if_cases K8; zify_cond K8;
       [ exfalso; apply K8; change 7 with (Z.ones 3); rewrite Z.land_ones by zcl_lia; change (2^3) with 8; exact SL |].
  all: do 2 zstep.
  all: step; if_cases K9; zify_cond K9.
  all: try (exfalso; lia).
  2: do 6 step; zstep.
  2: step; if_cases K10; zify_cond K10; [| exfalso; lia].
  2: do 3 step; do 2 zstep.
  2: step; if_cases K11; zify_cond K11; [exfalso; lia|].
  2: step; if_cases K12; zify_cond K12; [exfalso; lia|].
  all: do 3 step.
  all: step; if_lit.
  all: do 5 zstep.
  all: replace ((Z.shiftr (addr + size + -8) 3 + 1) mod 18446744073709551616 - Z.shiftr addr 3) with (shlen size)
      by (unfold shlen; rewrite !Z.shiftr_div_pow2 by zcl_lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
  all: change (2147450880 + Z.shiftr addr 3) with (shad addr).
  all: step; if_cases KV; zify_cond KV;
      [| do 2 step; lstep; step; if_cases KT; zify_cond KT;
         [| exfalso; rewrite ?Z.mod_small in KT by (unfold shlen; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia); lia]].
  all: poison_tail sp v MU WM DST RSH FR ST.
Qed.

Lemma poison_shadow_spec0 : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size v lo : Z) (junk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 <= size -> ablk (addr - 8) (addr + size) -> addr + size < 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells segs m (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF segs RNG (poison_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr size v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs za d_36 d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_684 c_720
  s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc
  s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv L_92ab8 L_92ebc L_9b5e0 L_9f1f8 L_a19f8 L_a26e0 L_133528 ZCA ZOK
  ZRG_d_36 ZRG_d_684 ZRG_L_92ab8 ZRG_L_92ebc ZRG_L_9b5e0 ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_133528 ZCA_memset
  ZOK_memset rc. ltac2:(PinC.pin_clear [@segs; @za; @d_36; @d_512; @d_516; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @d_684; @c_720; @s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb; @d_1100; @d_1132; @d_1196; @d_1228; @d_1256;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @s__ZN11__sanitizer5AbortEv; @L_92ab8; @L_92ebc;
  @L_9b5e0; @L_9f1f8; @L_a19f8; @L_a26e0; @L_133528; @ZCA; @ZOK; @ZRG_d_36; @ZRG_d_684; @ZRG_L_92ab8; @ZRG_L_92ebc;
  @ZRG_L_9b5e0; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_133528; @ZCA_memset; @ZOK_memset; @rc]). zport_use.
  intros until junk. intros ST CEIL LO MI PC -> -> -> AL SL SZ HI HE V V0 DST RIMG RSTK RSH.
  atop_facts. pose proof PC as PC'. destruct PC' as (GOT & GOTMS & REAL & SHB & LAY & CANP & THR).
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof HI as HI'. unfold ablk, AIMG_HI, KLS in HI'.
  assert (SHR : 0x800b6e00 <= shad addr /\ shad addr + shlen size <= 0x10007fff8000 /\ 0 <= shlen size).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by zcl_lia. change (2^3) with 8.
    Z.div_mod_to_equations. lia. }
  word_range sp SPR.
  carve_frame 64%nat ST.
  do 8 step.
  step. if_cases KV; zify_cond KV.
  2: step; lstep; step; step; if_lit.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         eapply (poison_core0 RNG ra sp gp tp t0 t1 t2 s0 s1 _ _ _ a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m mm addr size v lo junk) end.
  all: try eassumption; try lia.
  all: eapply poison_cells_frame; [exact PC | exact MU | exact WM | ].
  all: apply Forall_cons; [cbn; unfold AIMG_HI; lia|]; apply Forall_cons; [cbn; unfold AIMG_HI; lia | apply Forall_nil].
Qed.

Definition poison_post_k (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (addr k v lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + k)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (shad addr) [CB (Z.to_nat k) (repeat (Z_to_bv 8 v) (Z.to_nat k))].

Lemma poison_shadow_spec_k : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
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
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs za d_36 d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_684 c_720
  s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc
  s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv L_92ab8 L_92ebc L_9b5e0 L_9f1f8 L_a19f8 L_a26e0 L_133528 ZCA ZOK
  ZRG_d_36 ZRG_d_684 ZRG_L_92ab8 ZRG_L_92ebc ZRG_L_9b5e0 ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_133528 ZCA_memset
  ZOK_memset rc. ltac2:(PinC.pin_clear [@segs; @za; @d_36; @d_512; @d_516; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @d_684; @c_720; @s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb; @d_1100; @d_1132; @d_1196; @d_1228; @d_1256;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @s__ZN11__sanitizer5AbortEv; @L_92ab8; @L_92ebc;
  @L_9b5e0; @L_9f1f8; @L_a19f8; @L_a26e0; @L_133528; @ZCA; @ZOK; @ZRG_d_36; @ZRG_d_684; @ZRG_L_92ab8; @ZRG_L_92ebc;
  @ZRG_L_9b5e0; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_133528; @ZCA_memset; @ZOK_memset; @rc]). zport_use.
  intros until junk. intros ST CEIL LO MI PC Ha0 Ha1 Ha2 AL SL SZ HI HE V V0 HK DST RIMG RSTK RSH. subst k.
  unfold poison_post_k. eapply poison_shadow_spec; eassumption.
Qed.

Lemma poison_shadow_spec0_k : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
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
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs za d_36 d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_684 c_720
  s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc
  s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv L_92ab8 L_92ebc L_9b5e0 L_9f1f8 L_a19f8 L_a26e0 L_133528 ZCA ZOK
  ZRG_d_36 ZRG_d_684 ZRG_L_92ab8 ZRG_L_92ebc ZRG_L_9b5e0 ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_133528 ZCA_memset
  ZOK_memset rc. ltac2:(PinC.pin_clear [@segs; @za; @d_36; @d_512; @d_516; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @d_684; @c_720; @s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb; @d_1100; @d_1132; @d_1196; @d_1228; @d_1256;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @s__ZN11__sanitizer5AbortEv; @L_92ab8; @L_92ebc;
  @L_9b5e0; @L_9f1f8; @L_a19f8; @L_a26e0; @L_133528; @ZCA; @ZOK; @ZRG_d_36; @ZRG_d_684; @ZRG_L_92ab8; @ZRG_L_92ebc;
  @ZRG_L_9b5e0; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_133528; @ZCA_memset; @ZOK_memset; @rc]). zport_use.
  intros until junk. intros ST CEIL LO MI PC Ha0 Ha1 Ha2 AL SL SZ HI HE V V0 HK DST RIMG RSTK RSH. subst k.
  unfold poison_post_k. eapply poison_shadow_spec0; eassumption.
Qed.
End CANSEC1.
End ZPORT.
