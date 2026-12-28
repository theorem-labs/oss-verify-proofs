(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: rip_spec of F_rip.v restated for any image and code address (1 function stepped by
   the shared step from code hypotheses; 12 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_rip.v (lines 16-222: its definitions,
   tactics and lemmas, rip_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 21-23, 25, 27: rt_got,
   rt_shbase, rt_layout), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address written out (the image's address
   range as section variables img_lo and img_hi, with the fact ZIMG that the image lies below ASan's low shadow; the
   callees' data addresses as section variables (d_288_m2s, d_156_miz, d_160_miz)); lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that
   clear unused section variables on 7 section lemmas; closing theorem rip_c_w (the contract over the family's symbol
   record). *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* RipPShared.v (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypotheses
   hold; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1 SymCall SymRet SymZb SymAcc SymStore.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymCall SymRet SymZb SymAcc SymStore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require M2sPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require MizPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require __asan_region_is_poisoned_c.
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
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition __asan_region_is_poisoned_items (d_44 d_76 d_84 d_112 c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm d_420 d_772 d_776 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808 : Z) : list item := [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
   IW 0x01513423; IW 0x14058c63; IW 0x00058493; IW 0x00050413; IA 10 d_44; IL (load_word 3 21 10) d_44 4;
   IW 0x000ab583; IW 0xfff58513; IW 0x00a5b633; IW 0xfff60613; IW 0x00a67633; IW 0x04867263; IA 13 d_76;
   IL (load_word 3 13 13) d_76 4; IA 14 d_84; IL (load_word 3 14 14) d_84 4; IW 0x0006b803; IW 0x00073683;
   IW 0xfff80793; IW 0x0087f463; IW 0x0286f063; IA 14 d_112; IL (load_word 3 14 14) d_112 4; IW 0x00073283;
   IW 0x0032d713; IW 0x00b708b3; IW 0x1282e063; IW 0x1088fe63; IW 0x00848933; IW 0x05267263; IA 12 d_76;
   IL (load_word 3 12 12) d_76 4; IA 13 d_84; IL (load_word 3 13 13) d_84 4; IW 0x00063783; IW 0x0006b603;
   IW 0xfff78713; IW 0x01277463; IW 0x03267063; IA 13 d_112; IL (load_word 3 13 13) d_112 4; IW 0x0006b883;
   IW 0x0038d693; IW 0x00b68833; IW 0x1328e463; IW 0x13287263; IW 0x23247863; IW 0x00740513; IW 0xff857513;
   IW 0xff897a13; IJ 1 c_228; IW 0x00050993; IW 0x000a0513; IJ 1 c_228; IW 0x000ab583; IW 0x00345613;
   IW 0x00c58633; IW 0x00060603; IW 0x00060663; IW 0x00747693; IW 0x02c6d063; IW 0xfff90913; IW 0x00395613;
   IW 0x00c585b3; IW 0x00058583; IW 0x04058263; IW 0x00797613; IW 0x02b64e63; IW 0x000ab503; IW 0x00040593;
   IW 0x0140006f; IW 0x00140413; IW 0xfff48493; IW 0x00158593; IW 0x1e048063; IW 0x00345613; IW 0x00c50633;
   IW 0x00060603; IW 0xfe0602e3; IW 0x0075f693; IW 0xfcc6cee3; IW 0x01c0006f; IW 0x00a9fa63; IW 0x413505b3;
   IW 0x00098513; IJ 1 s__ZN11__sanitizer11mem_is_zeroEPKcm; IW 0xfa050ce3; IW 0x00000413; IW 0x00040513;
   IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x00813a83;
   IW 0x04010113; IW 0x00008067; IA 5 d_420; IL (load_word 3 5 5) d_420 4; IW 0x04e2c283; IW 0xfc0296e3;
   IW 0x08080c63; IW 0x00385813; IW 0x00a80833; IW 0x0e887263; IW 0x00158813; IW 0x0087e863; IW 0x0036d793;
   IW 0x010787b3; IW 0xeaf47ce3; IW 0x00168693; IW 0xfad460e3; IW 0x01070733; IW 0x00375713; IW 0x00a70733;
   IW 0xea8770e3; IW 0xf8dff06f; IA 17 d_420; IL (load_word 3 17 17) d_420 4; IW 0x04e8c883; IW 0x00088663;
   IW 0x00090413; IW 0xf75ff06f; IW 0x06078663; IW 0x0037d793; IW 0x00a787b3; IW 0x0b27f463; IW 0x00158593;
   IW 0x01276863; IW 0x00365713; IW 0x00b70733; IW 0xeae974e3; IW 0x00160613; IW 0xfcc968e3; IW 0x00b685b3;
   IW 0x0035d593; IW 0x00a58533; IW 0xe92578e3; IW 0xfbdff06f; IW 0x08058863; IW 0x00355693; IW 0x00b686b3;
   IW 0x00068663; IW 0x00168693; IW 0xf0d46ee3; IW 0x00188893; IW 0x0038d693; IW 0x00a686b3; IW 0xe086fee3;
   IW 0xf09ff06f; IW 0x06058c63; IW 0x00355613; IW 0x00b605b3; IW 0x00058663; IW 0x00158593; IW 0xf6b96ce3;
   IW 0x00180813; IW 0x00385593; IW 0x00a58533; IW 0xe3257ce3; IW 0xf65ff06f; IW 0xde0584e3; IW 0x00355693;
   IW 0x00b686b3; IW 0xdc068ee3; IW 0x00168693; IW 0xecd462e3; IW 0xdd1ff06f; IW 0xe0058ae3; IW 0x00355513;
   IW 0x00b505b3; IW 0xe00584e3; IW 0x00158593; IW 0xf2b968e3; IW 0xdfdff06f; IW 0x00170713; IW 0x00375713;
   IW 0xfff70713; IW 0xda8772e3; IW 0xe91ff06f; IW 0x00168693; IW 0x0036d693; IW 0xfff68693; IW 0xdd26fce3;
   IW 0xf05ff06f; IA 10 d_772; IA 11 d_776; IL (addi_word 10 10) d_772 8; IL (addi_word 12 11) d_776 8;
   IW 0x0be00593; IW 0x00040693; IW 0x00090713; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_772;
   IA 11 d_808; IL (addi_word 10 10) d_772 8; IL (addi_word 12 11) d_808 8; IW 0x0d000593; IW 0x00000693;
   IW 0x00000713; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy].
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section ZPORT.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable za : Z.
Variable c_228 : Z.
Variable s__ZN11__sanitizer11mem_is_zeroEPKcm : Z.
Variable d_772 : Z.
Variable d_776 : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z.
Variable d_808 : Z.
Variable L_99778 : Z.
Variable L_9f1f8 : Z.
Variable L_a19f8 : Z.
Variable L_a26e0 : Z.
Variable L_133528 : Z.
Variable d_284_m2s : Z.
Variables d_288_m2s d_156_miz d_160_miz : Z.
Hypothesis ZCA : code_at segs za (fill za (__asan_region_is_poisoned_items (L_99778 + 0x10) (L_99778 + 0x18) (L_99778 + 0x20) (L_99778 + 0x28) c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm (L_99778 + 0x8) d_772 d_776 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808)).
Hypothesis ZOK : items_okb za 0 (__asan_region_is_poisoned_items (L_99778 + 0x10) (L_99778 + 0x18) (L_99778 + 0x20) (L_99778 + 0x28) c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm (L_99778 + 0x8) d_772 d_776 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808) = true.
Hypothesis ZRG_L_99778 : (img_lo <= L_99778 /\ L_99778 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_L_9f1f8 : (img_lo <= L_9f1f8 /\ L_9f1f8 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_L_a19f8 : (img_lo <= L_a19f8 /\ L_a19f8 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_L_a26e0 : (img_lo <= L_a26e0 /\ L_a26e0 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_L_133528 : (img_lo <= L_133528 /\ L_133528 + 0x1000 <= img_hi)%Z.
Hypothesis ZCA_m2s : code_at segs c_228 (fill c_228 (M2sPShared.m2s_items (L_99778 + 0x10) (L_99778 + 0x18) (L_99778 +
  0x20) (L_99778 + 0x28) (L_99778 + 0x8) d_284_m2s d_288_m2s s__ZN11__sanitizer11CheckFailedEPKciS1_yy)).
Hypothesis ZOK_m2s : items_okb c_228 0 (M2sPShared.m2s_items (L_99778 + 0x10) (L_99778 + 0x18) (L_99778 + 0x20) (L_99778
  + 0x28) (L_99778 + 0x8) d_284_m2s d_288_m2s s__ZN11__sanitizer11CheckFailedEPKciS1_yy) = true.
Hypothesis ZCA_miz : code_at segs s__ZN11__sanitizer11mem_is_zeroEPKcm (fill s__ZN11__sanitizer11mem_is_zeroEPKcm
  (MizPShared._ZN11__sanitizer11mem_is_zeroEPKcm_items d_156_miz d_160_miz s__ZN11__sanitizer11CheckFailedEPKciS1_yy)).
Hypothesis ZOK_miz : items_okb s__ZN11__sanitizer11mem_is_zeroEPKcm 0
  (MizPShared._ZN11__sanitizer11mem_is_zeroEPKcm_items d_156_miz d_160_miz s__ZN11__sanitizer11CheckFailedEPKciS1_yy) =
  true.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Definition zc_m2s := @M2sPShared.m2s_spec segs img_lo img_hi c_228 d_284_m2s d_288_m2s
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy L_99778 L_9f1f8 L_a19f8 L_a26e0 L_133528 ZCA_m2s ZOK_m2s ZRG_L_99778
  ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_133528 ZIMG.
Definition zc_miz := @MizPShared.mem_is_zero_spec segs img_hi s__ZN11__sanitizer11mem_is_zeroEPKcm d_156_miz d_160_miz
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy ZCA_miz ZOK_miz.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, c_228, s__ZN11__sanitizer11mem_is_zeroEPKcm,
  d_772, d_776, s__ZN11__sanitizer11CheckFailedEPKciS1_yy, d_808, L_99778, L_9f1f8, L_a19f8, L_a26e0, L_133528,
  d_284_m2s, ZCA, ZOK, ZRG_L_99778, ZRG_L_9f1f8, ZRG_L_a19f8, ZRG_L_a26e0, ZRG_L_133528, ZCA_m2s, ZOK_m2s, ZCA_miz,
  ZOK_miz, ZIMG) as ZU; clear ZU.
Local Ltac zstep ::= try ret_norm; pcnorm; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __asan_region_is_poisoned_items : simpl never.
Local Arguments M2sPShared.m2s_items : simpl never.
Local Arguments MizPShared._ZN11__sanitizer11mem_is_zeroEPKcm_items : simpl never.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.
Local Notation rt_got m :=
  (rw_cells segs m L_99778 [C8 (Z_to_bv 64 L_133528); C8 (Z_to_bv 64 L_9f1f8); C8 (Z_to_bv 64 L_a19f8);
                              C8 (Z_to_bv 64 (L_a26e0 + 0x8)); C8 (Z_to_bv 64 (L_a26e0 + 0x10)); C8 (Z_to_bv 64 L_a26e0)]).
Local Notation rt_shbase m := (rw_cells segs m L_a19f8 [C8 (Z_to_bv 64 0x7fff8000)]).
Local Notation rt_layout m := (rw_cells segs m L_a26e0 [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
End CANSEC1.
Ltac zify_lts K :=
  unfold bv_lts in K; rewrite ?land7_mod in K;
  rewrite !signed_lit_small64 in K by (Z.div_mod_to_equations; lia);
  zify_bool K.

Local Ltac acc_enrich ::= rewrite ?shad_div in *; unfold ASHOFF, KLOW, KHIGH, KEND in *; rewrite ?Z.shiftr_div_pow2 in * by lia.

Section CANSEC2. Context {rc : runConstT}.
Definition rip_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 80, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp).

Section Proofs.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z).
  Notation B := (bv_unsigned a0).
  Notation n := (bv_unsigned a1).
  Hypothesis MI : mem_inv segs m.
  Hypothesis ST : stk segs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 80)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis LAY : rt_layout m.
  Hypothesis APP : app_blk B (B + n).
  Hypothesis UNP : unpoisoned m B (B + n).
  Hypothesis NSZ : (n <= 2^40)%Z.
  Hypothesis RI : rng RNG img_lo (img_hi - img_lo).
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RSH : rng RNG (shad B) (shad (B + n - 1) + 1 - shad B).

  Notation POST := (rip_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m).

  Lemma L5 : forall (m2 : word -> option byte) junk8 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x8 x9 x18 x19 x20 x21 x28 x29 x30 x31,
    rw_cells segs m2 (bv_unsigned sp + -64) [CB 8 junk8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk segs m2 lo (bv_unsigned sp + -64) ->
    munch [(bv_unsigned sp + -80, bv_unsigned sp)]%Z m m2 -> wmono segs m m2 -> mem_inv segs m2 ->
    (0 <= lo)%Z ->
    evtF segs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp x5 x6 x7 x8 x9
               x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (za + 0x178)) fc None m2 (seg_rom segs)).
  Proof using segs za c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm d_772 d_776 s__ZN11__sanitizer11CheckFailedEPKciS1_yy
    d_808 L_99778 ZCA ZOK RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo LO RSTK. ltac2:(PinC.pin_clear
    [@segs; @za; @c_228; @s__ZN11__sanitizer11mem_is_zeroEPKcm; @d_772; @d_776;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_808; @L_99778; @ZCA; @ZOK; @RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2;
    @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @LO; @RSTK; @FR; @LO0; @L_9f1f8; @L_a19f8;
    @L_a26e0; @L_133528; @d_284_m2s; @ZRG_L_99778; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_133528; @ZCA_m2s;
    @ZOK_m2s; @ZCA_miz; @ZOK_miz; @ZIMG]).
    intros until x31. intros FR ST2 MU2 WM2 MI2 LO0.
    do 11 zstep. release_frame FR ST2 (bv_unsigned sp). finish.
  Qed.

  Section AfterFrame.
    Variables (m1 : word -> option byte) (junk8 : list byte).
    Hypothesis FR : rw_cells segs m1 (bv_unsigned sp + -64) [CB 8 junk8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
    Hypothesis ST1 : stk segs m1 lo (bv_unsigned sp + -64).
    Hypothesis MU1 : munch [(bv_unsigned sp + -80, bv_unsigned sp)]%Z m m1.
    Hypothesis WM1 : wmono segs m m1.
    Hypothesis MI1 : mem_inv segs m1.
    Hypothesis GOT1 : rt_got m1.
    Hypothesis SHB1 : rt_shbase m1.
    Hypothesis LAY1 : rt_layout m1.
    Hypothesis UNP1 : unpoisoned m1 B (B + n).
    Hypothesis NZ : (n <> 0)%Z.
    Hypothesis LO0 : (0 <= lo)%Z.
    Section Core.
    Variables (AB AE : Z).
    Hypothesis RAB : (B <= AB <= B + 7 /\ AB mod 8 = 0)%Z.
    Hypothesis RAE : (B + n - 7 <= AE <= B + n /\ AE mod 8 = 0)%Z.

    Lemma L4 : forall x5 x11 x12 x13 x14 x15 x16 x17 x18,
      evtF segs RNG POST
        (MS (mkR (Z_to_bv 64 (za + 0xf4)) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp x5 t1 t2 a0 a1
                 (Z_to_bv 64 (shad AE)) x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 (shad AB)) (Z_to_bv 64 AE) (Z_to_bv 64 L_a19f8) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (za + 0x164)) fc None m1 (seg_rom segs)).
    Proof using segs img_lo img_hi za c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm d_772 d_776
      s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808 L_99778 L_9f1f8 L_a19f8 L_a26e0 L_133528 d_156_miz d_160_miz ZCA
      ZOK ZRG_L_99778 ZRG_L_a19f8 ZRG_L_a26e0 ZCA_miz ZOK_miz ZIMG RNG ra sp gp tp t1 t2 s0 s1 a0 a1 s2 s3 s4 s5 s6 s7
      s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo LO KLO APP NSZ RSTK RSH m1 junk8 FR ST1 MU1 WM1 MI1 GOT1 SHB1 LAY1 UNP1 NZ LO0
      AB AE RAB RAE. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @c_228; @s__ZN11__sanitizer11mem_is_zeroEPKcm;
      @d_772; @d_776; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_808; @L_99778; @L_9f1f8; @L_a19f8; @L_a26e0;
      @L_133528; @d_156_miz; @d_160_miz; @ZCA; @ZOK; @ZRG_L_99778; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZCA_miz; @ZOK_miz;
      @ZIMG; @RNG; @ra; @sp; @gp; @tp; @t1; @t2; @s0; @s1; @a0; @a1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11;
      @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @LO; @KLO; @APP; @NSZ; @RSTK; @RSH; @m1; @junk8; @FR; @ST1; @MU1; @WM1;
      @MI1; @GOT1; @SHB1; @LAY1; @UNP1; @NZ; @LO0; @AB; @AE; @RAB; @RAE; @d_284_m2s; @ZRG_L_9f1f8; @ZRG_L_133528;
      @ZCA_m2s; @ZOK_m2s]).
      intros. pose proof (bv_unsigned_in_range 64 a1) as Rn. pose proof APP as [LE APP']. unfold KLOW, KHIGH, KEND in APP', KLO.
      assert (SHR : (2147450880 <= shad B /\ shad B <= shad AB /\ shad AB <= shad (B + n - 1) + 1 /\ 2147450880 <= shad AE /\
                     shad AE <= shad (B + n - 1) + 1 /\ shad (B + n - 1) + 1 <= 17594333495296)%Z)
        by (rewrite !shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia).
      zstep. if_cases K8; zify_cond K8.
      { eapply L5; eassumption. }
      assert (ABE : (AB <= AE)%Z) by (rewrite !shad_div in K8; unfold ASHOFF in K8; Z.div_mod_to_equations; lia).
      pose proof (unpoisoned_core_zero m1 B (B + n) AB AE UNP1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ABE) as SB0.
      assert (SHD : (shad AE - shad AB <= 2^40)%Z) by (rewrite !shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia).
      zstep. zstep. zstep.
      call_entry ZCA_miz; call_sp zc_miz;
        [ exact MI1 | exact ST1 | lia
        | zsimp; replace (shad AB + (shad AE - shad AB))%Z with (shad AE) by lia; exact SB0
        | zsimp; lia | zsimp; lia | zsimp; lia | zsimp; lia
        | eapply rng_sub'; [exact RSTK | lia] | ].
      fold_lits. zstep. if_cases K9; zify_cond K9. { exfalso. clear - K9. cbv in K9. lia. }
      eapply L5; eassumption.
    Qed.

    Lemma L3 : forall x5 x12 x13 x14 x15 x16 x17,
      evtF segs RNG POST
        (MS (mkR (Z_to_bv 64 (za + 0xf4)) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp x5 t1 t2 a0 a1
                 (Z_to_bv 64 (shad AE)) (Z_to_bv 64 2147450880) x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (n + B)) (Z_to_bv 64 (shad AB)) (Z_to_bv 64 AE) (Z_to_bv 64 L_a19f8) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (za + 0x110)) fc None m1 (seg_rom segs)).
    Proof using segs img_lo img_hi za c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm d_772 d_776
      s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808 L_99778 L_9f1f8 L_a19f8 L_a26e0 L_133528 d_156_miz d_160_miz ZCA
      ZOK ZRG_L_99778 ZRG_L_a19f8 ZRG_L_a26e0 ZCA_miz ZOK_miz ZIMG RNG ra sp gp tp t1 t2 s0 s1 a0 a1 s2 s3 s4 s5 s6 s7
      s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo LO KLO APP NSZ RSTK RSH m1 junk8 FR ST1 MU1 WM1 MI1 GOT1 SHB1 LAY1 UNP1 NZ LO0
      AB AE RAB RAE. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @c_228; @s__ZN11__sanitizer11mem_is_zeroEPKcm;
      @d_772; @d_776; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_808; @L_99778; @L_9f1f8; @L_a19f8; @L_a26e0;
      @L_133528; @d_156_miz; @d_160_miz; @ZCA; @ZOK; @ZRG_L_99778; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZCA_miz; @ZOK_miz;
      @ZIMG; @RNG; @ra; @sp; @gp; @tp; @t1; @t2; @s0; @s1; @a0; @a1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11;
      @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @LO; @KLO; @APP; @NSZ; @RSTK; @RSH; @m1; @junk8; @FR; @ST1; @MU1; @WM1;
      @MI1; @GOT1; @SHB1; @LAY1; @UNP1; @NZ; @LO0; @AB; @AE; @RAB; @RAE; @d_284_m2s; @ZRG_L_9f1f8; @ZRG_L_133528;
      @ZCA_m2s; @ZOK_m2s]).
      intros. pose proof (bv_unsigned_in_range 64 a1) as Rn. pose proof APP as [LE APP']. unfold KLOW, KHIGH, KEND in APP', KLO.
      do 3 zstep.
      destruct (unpoisoned_check_rd segs m1 B (B + n) (n + B - 1) 1 UNP1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
      unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
      zstep. rewrite sxb_sval. zstep. if_cases K6; zify_cond K6.
      { apply L4. }
      zstep. zstep. if_cases K7; zify_lts K7. 2:{ exfalso. Z.div_mod_to_equations. lia. }
      apply L4.
    Qed.
    End Core.

    Lemma L2 : forall x5 x12 x13 x14 x15 x16 x17,
      evtF segs RNG POST
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp x5 t1 t2 a0 a1
                 (Z_to_bv 64 2147450879) (Z_to_bv 64 2147450880) x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (n + B)) s3 s4 (Z_to_bv 64 L_a19f8) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (za + 0xd4)) fc None m1 (seg_rom segs)).
    Proof using segs img_lo img_hi za c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm d_772 d_776
      s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808 L_99778 L_9f1f8 L_a19f8 L_a26e0 L_133528 d_284_m2s d_288_m2s
      d_156_miz d_160_miz ZCA ZOK ZRG_L_99778 ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_133528 ZCA_m2s ZOK_m2s ZCA_miz
      ZOK_miz ZIMG RNG ra sp gp tp t1 t2 s0 s1 a0 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo LO KLO APP
      NSZ RI RSTK RSH m1 junk8 FR ST1 MU1 WM1 MI1 GOT1 SHB1 LAY1 UNP1 NZ LO0. ltac2:(PinC.pin_clear [@segs; @img_lo;
      @img_hi; @za; @c_228; @s__ZN11__sanitizer11mem_is_zeroEPKcm; @d_772; @d_776;
      @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_808; @L_99778; @L_9f1f8; @L_a19f8; @L_a26e0; @L_133528; @d_284_m2s;
      @d_288_m2s; @d_156_miz; @d_160_miz; @ZCA; @ZOK; @ZRG_L_99778; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26e0;
      @ZRG_L_133528; @ZCA_m2s; @ZOK_m2s; @ZCA_miz; @ZOK_miz; @ZIMG; @RNG; @ra; @sp; @gp; @tp; @t1; @t2; @s0; @s1; @a0;
      @a1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @LO; @KLO; @APP;
      @NSZ; @RI; @RSTK; @RSH; @m1; @junk8; @FR; @ST1; @MU1; @WM1; @MI1; @GOT1; @SHB1; @LAY1; @UNP1; @NZ; @LO0; @AB; @AE;
      @RAB; @RAE]).
      intros. pose proof (bv_unsigned_in_range 64 a1) as Rn. pose proof APP as [LE APP']. unfold KLOW, KHIGH, KEND in APP', KLO.
      zstep. if_cases K5; zify_cond K5. { exfalso; lia. }
      do 3 zstep.
      change 18446744073709551608%Z with (2^64 - 2^3)%Z. rewrite !land_align_down by lia.
      remember (B + 7 - (B + 7) mod 2 ^ 3)%Z as AB eqn:HAB.
      remember (n + B - (n + B) mod 2 ^ 3)%Z as AE eqn:HAE.
      assert (RAB : (B <= AB <= B + 7 /\ AB mod 8 = 0)%Z) by (subst AB; Z.div_mod_to_equations; lia).
      assert (RAE : (B + n - 7 <= AE <= B + n /\ AE mod 8 = 0)%Z) by (subst AE; Z.div_mod_to_equations; lia).
      clear HAB HAE.
      zstep. call_entry ZCA_m2s; call zc_m2s; [assumption|assumption|assumption|assumption| zsimp; unfold KLOW, KHIGH, KEND; lia |]. zsimp.
      do 3 zstep. call_entry ZCA_m2s; call zc_m2s; [assumption|assumption|assumption|assumption| zsimp; unfold KLOW, KHIGH, KEND; lia |]. zsimp.
      do 3 zstep.
      destruct (unpoisoned_check_rd segs m1 B (B + n) B 1 UNP1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b1 & RD1 & CK1).
      unfold shad, ASHOFF in RD1.
      pose proof (sval_range b1) as SR1.
      zstep. rewrite sxb_sval. zstep. if_cases K6; zify_cond K6.
      { eapply L3; eassumption. }
      zstep. zstep. if_cases K7; zify_lts K7. { exfalso. Z.div_mod_to_equations. lia. }
      eapply L3; eassumption.
    Qed.

    Lemma L1 : forall x5 x13 x14 x15 x16 x17,
      evtF segs RNG POST
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp x5 t1 t2 a0 a1
                 (Z_to_bv 64 2147450879) (Z_to_bv 64 2147450880) (Z_to_bv 64 2147450879) x13 x14 x15 x16 x17
                 s2 s3 s4 (Z_to_bv 64 L_a19f8) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (za + 0x8c)) fc None m1 (seg_rom segs)).
    Proof using segs img_lo img_hi za c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm d_772 d_776
      s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808 L_99778 L_9f1f8 L_a19f8 L_a26e0 L_133528 d_284_m2s d_288_m2s
      d_156_miz d_160_miz ZCA ZOK ZRG_L_99778 ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_133528 ZCA_m2s ZOK_m2s ZCA_miz
      ZOK_miz ZIMG RNG ra sp gp tp t1 t2 s0 s1 a0 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo LO KLO APP
      NSZ RI RSTK RSH m1 junk8 FR ST1 MU1 WM1 MI1 GOT1 SHB1 LAY1 UNP1 NZ LO0. ltac2:(PinC.pin_clear [@segs; @img_lo;
      @img_hi; @za; @c_228; @s__ZN11__sanitizer11mem_is_zeroEPKcm; @d_772; @d_776;
      @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_808; @L_99778; @L_9f1f8; @L_a19f8; @L_a26e0; @L_133528; @d_284_m2s;
      @d_288_m2s; @d_156_miz; @d_160_miz; @ZCA; @ZOK; @ZRG_L_99778; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26e0;
      @ZRG_L_133528; @ZCA_m2s; @ZOK_m2s; @ZCA_miz; @ZOK_miz; @ZIMG; @RNG; @ra; @sp; @gp; @tp; @t1; @t2; @s0; @s1; @a0;
      @a1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @LO; @KLO; @APP;
      @NSZ; @RI; @RSTK; @RSH; @m1; @junk8; @FR; @ST1; @MU1; @WM1; @MI1; @GOT1; @SHB1; @LAY1; @UNP1; @NZ; @LO0]).
      intros. pose proof (bv_unsigned_in_range 64 a1) as Rn. pose proof APP as [LE APP']. unfold KLOW, KHIGH, KEND in APP', KLO.
      zstep. zstep. if_cases K1; zify_cond K1.
      - apply L2.
      - do 7 zstep. fold_lits. zsimp. zstep. if_cases K2; zify_cond K2. 2:{ exfalso; lia. }
        do 6 zstep. if_cases K3; zify_cond K3. { exfalso; lia. }
        zstep. if_cases K4; zify_cond K4. { exfalso; lia. }
        apply L2.
    Qed.
  End AfterFrame.

  Lemma rip_body :
    evtF segs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
  Proof using segs img_lo img_hi za c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm d_772 d_776
    s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808 L_99778 L_9f1f8 L_a19f8 L_a26e0 L_133528 d_284_m2s d_288_m2s
    d_156_miz d_160_miz ZCA ZOK ZRG_L_99778 ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_133528 ZCA_m2s ZOK_m2s ZCA_miz
    ZOK_miz ZIMG RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    m lo MI ST LO KLO GOT SHB LAY APP UNP NSZ RI RSTK RSH. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @c_228;
    @s__ZN11__sanitizer11mem_is_zeroEPKcm; @d_772; @d_776; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_808; @L_99778;
    @L_9f1f8; @L_a19f8; @L_a26e0; @L_133528; @d_284_m2s; @d_288_m2s; @d_156_miz; @d_160_miz; @ZCA; @ZOK; @ZRG_L_99778;
    @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_133528; @ZCA_m2s; @ZOK_m2s; @ZCA_miz; @ZOK_miz; @ZIMG; @RNG; @ra;
    @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @a3; @a4; @a5; @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8;
    @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @MI; @ST; @LO; @KLO; @GOT; @SHB; @LAY; @APP; @UNP; @NSZ; @RI;
    @RSTK; @RSH; @LO0; @m1; @MU1; @UNP1; @FR]).
    pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
    assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption).
    pose proof (bv_unsigned_in_range 64 a1) as Rn.
    pose proof APP as [LE APP']. unfold KLOW, KHIGH, KEND in APP', KLO.
    assert (LO' : (lo <= bv_unsigned sp - 64)%Z) by lia.
    carve_frame 64%nat ST.
    do 8 zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      lazymatch goal with MU1 : munch _ m m1 |- _ =>
        pose proof (unpoisoned_munch _ m m1 B (B + n) UNP MU1
                      ltac:(rewrite !shad_div; unfold ASHOFF; cbn; Z.div_mod_to_equations; lia)) as UNP1 end end.
    zstep. if_cases K0; zify_cond K0.
    { do 11 zstep. release_frame FR ST (bv_unsigned sp). finish. }
    do 7 zstep. fold_lits. zsimp. do 2 zstep.
    zstep. if_cases K1; zify_cond K1.
    - eapply L1; eassumption.
    - do 7 zstep. fold_lits. zsimp. zstep. if_cases K2; zify_cond K2. 2:{ exfalso; lia. }
      do 6 zstep. if_cases K3; zify_cond K3. { exfalso; lia. }
      zstep. if_cases K4; zify_cond K4. { exfalso; lia. }
      eapply L1; eassumption.
  Qed.
End Proofs.

Lemma rip_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv segs m ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 80)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_layout m ->
  app_blk (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a1) ->
  unpoisoned m (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a1) ->
  (bv_unsigned a1 <= 2^40)%Z ->
  rng RNG img_lo (img_hi - img_lo) ->
  rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (shad (bv_unsigned a0)) (shad (bv_unsigned a0 + bv_unsigned a1 - 1) + 1 - shad (bv_unsigned a0)) ->
  evtF segs RNG (rip_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm d_772 d_776
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808 L_99778 L_9f1f8 L_a19f8 L_a26e0 L_133528 d_284_m2s d_288_m2s d_156_miz
  d_160_miz ZCA ZOK ZRG_L_99778 ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_133528 ZCA_m2s ZOK_m2s ZCA_miz ZOK_miz ZIMG.
  ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @c_228; @s__ZN11__sanitizer11mem_is_zeroEPKcm; @d_772; @d_776;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_808; @L_99778; @L_9f1f8; @L_a19f8; @L_a26e0; @L_133528; @d_284_m2s;
  @d_288_m2s; @d_156_miz; @d_160_miz; @ZCA; @ZOK; @ZRG_L_99778; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_133528;
  @ZCA_m2s; @ZOK_m2s; @ZCA_miz; @ZOK_miz; @ZIMG; @lo; @MI; @ST; @LO; @KLO; @GOT; @SHB; @LAY; @APP; @UNP; @NSZ; @RI;
  @RSTK; @RSH; @m]). zport_use. intros until lo. intros MI ST LO KLO GOT SHB LAY APP UNP NSZ RI RSTK RSH. eapply
  rip_body; eassumption. Qed.
End CANSEC2.
End ZPORT.

(** The contract [rip_c] over the family's symbol record [SY]: the walk with the record's fields, the image's extent
    0x10000 .. 0x5f7000 (from [IMG]) and the code facts at the record's addresses: [CODE] for
    __asan_region_is_poisoned, [CODE_m2s] for the copy of MemToShadow it calls (at PoisonShadow + 1276), [CODE_miz]
    for mem_is_zero.  The walk reads kMidMemBeg and kMidMemEnd as the two cells after kHighMemEnd; the record's
    equation facts give them.  [d_<n>] are the strings of the CheckFailed calls (no symbol). *)
Lemma rip_zimg : (0 <= 0x10000 /\ 0x10000 + (0x5f7000 - 0x10000) <= 0x7fff8000)%Z.
Proof. split; apply Z.leb_le; reflexivity. Qed.

Theorem rip_c_w {rc : runConstT} (segs : list Segment) (SY : AsanS.t) (d_772 d_776 d_808 d_284 d_288 d_156 d_160 : Z)
    (CODE : code_ok segs (AsanS.s___asan_region_is_poisoned SY)
      (__asan_region_is_poisoned_items (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x10)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x18)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x20)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x28)
         (AsanS.s__ZN6__asan12PoisonShadowEmmh SY + 1276) (AsanS.s__ZN11__sanitizer11mem_is_zeroEPKcm SY)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x8) d_772 d_776
         (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY) d_808))
    (CODE_m2s : code_ok segs (AsanS.s__ZN6__asan12PoisonShadowEmmh SY + 1276)
      (M2sPShared.m2s_items (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x10)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x18)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x20)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x28)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x8) d_284 d_288
         (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY)))
    (CODE_miz : code_ok segs (AsanS.s__ZN11__sanitizer11mem_is_zeroEPKcm SY)
      (MizPShared._ZN11__sanitizer11mem_is_zeroEPKcm_items d_156 d_160
         (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY)))
    (IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? 0x5e7000)%Z = true) :
  __asan_region_is_poisoned_c.rip.rip_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  unfold __asan_region_is_poisoned_c.rip.rip_c. rewrite EI.
  rewrite <- (AsanS.s__ZN6__asan11kHighMemEndE_eq_s__ZN6__asan10kMidMemBegE SY),
    <- (AsanS.s__ZN6__asan11kHighMemEndE_eq_s__ZN6__asan10kMidMemEndE SY).
  rewrite <- (Z.add_0_r (AsanS.s___asan_region_is_poisoned SY)).
  exact (rip_spec segs 0x10000 0x5f7000 (AsanS.s___asan_region_is_poisoned SY)
    (AsanS.s__ZN6__asan12PoisonShadowEmmh SY + 1276) (AsanS.s__ZN11__sanitizer11mem_is_zeroEPKcm SY) d_772 d_776
    (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY) d_808 (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY)
    (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY) (AsanS.s___asan_shadow_memory_dynamic_address SY)
    (AsanS.s__ZN6__asan11kHighMemEndE SY) (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY) d_284 d_288 d_156
    d_160 (proj1 CODE) (proj2 CODE) (AsanS.g__ZN11__sanitizer21common_flags_dont_useE_rng SY)
    (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE_rng SY) (AsanS.s___asan_shadow_memory_dynamic_address_rng SY)
    (AsanS.s__ZN6__asan11kHighMemEndE_rng SY) (AsanS.s__ZN11__sanitizer21common_flags_dont_useE_rng SY)
    (proj1 CODE_m2s) (proj2 CODE_m2s) (proj1 CODE_miz) (proj2 CODE_miz) rip_zimg).
Qed.
