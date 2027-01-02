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
(* Modified by Theorem Labs, 2026-12: memset_i_spec of I_memset.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; 27 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_memset.v (lines 20-268: its
   definitions, tactics and lemmas, memset_i_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 21-28: rt_got,
   rt_got_ric, rt_shbase, rt_inited, rt_layout, rt_real_mem), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address
   written out (the image's address range as section variables img_lo and img_hi, with the fact ZIMG that the image lies
   below ASan's low shadow; the callees' data addresses as section variables (d_808_rip, d_288_m2s_rip, d_156_miz_rip,
   d_160_miz_rip)); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its
   Requires); tlia likewise; Proof using lines that clear unused section variables on 9 section lemmas; closing
   theorem memset_c_w (the contract over the family's symbol record). *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/RipPShared.v, SHA-256
   41e540302f47098c0c6e34bfee9905b08aa1cec89d6a5ac10695365a0c221cdd and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/ImsPShared.v, SHA-256
   f84fdc72e83480da8f8fd33ebd861077e3b30f0a7478259b8358ec31a637b0f4; 2 files joined in one, each a module with its old
   name; the end of the image is a variable or a field, not a number; without its lists of instruction words, which have
   a file of their own; a name that holds an address says this target's symbol and offset; comments added or reworded.
   *)
(* Modified by Theorem Labs, 2026-12: with text from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/Inftrees_general.v, SHA-256
   8c5c23ff26a995c2f03faf30fb6e622033560fad8e33086948305d2d6bfc57aa; lemmas, definitions and tactics that nothing uses
   left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/ImsPSharedAndRipPShared.v, SHA-256
   c850f9d0f8cf6196f0b3df89adc972e2c439969fd5f13bfc0f3ed41f13c23c99; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them ImsPSharedAndRipPShared.<module>:
   RipPShared, ImsPShared. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ImgTop ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymStepAndSymAcc
  SharedWalkSteps SymAmoAddAnd5More SymAmo SymPlainAnd3More SymRet M2sPShared MizPSharedAnd2More C8_2_general3
  P3CodeAnd17More SymZc SymShadowAnd2More MemsetShared.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require AsanS __asan_region_is_poisoned_c
  ___interceptor_memset_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  WalkAndLiaTier0U.

Module RipPShared.
(* module RipPShared (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypotheses
   hold; zstep is the shared step. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ImgTop.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import StrFun.
Import Shadow.
Import StepFAndExecF.StepF.
Import AFreeModelAnd4More.ShadowTac.
Import STRW_memsetAndRunDraw.RunDraw.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymAmo SymAmoAddAnd5More.SymAmoAdd SymAmoAddAnd5More.SymStep1 SymPlainAnd3More.SymCall
    SymRet OffsetPairAnd3More.SymZb SymStepAndSymAcc.SymAcc SymAmoAddAnd5More.SymStore.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.AsanS.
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
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Import ZArithSel.
Export P3CodeAnd17More.RipPSharedCode.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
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
Variable s_got_p50 : Z.
Variable s__ZN6__asan28asan_flags_dont_use_directlyE : Z.
Variable s___asan_shadow_memory_dynamic_address : Z.
Variable s__ZN6__asan11kHighMemEndE : Z.
Variable s__ZN11__sanitizer21common_flags_dont_useE : Z.
Variable d_284_m2s : Z.
Variables d_288_m2s d_156_miz d_160_miz : Z.
Hypothesis ZCA : code_at segs za (fill za (__asan_region_is_poisoned_items (s_got_p50 + 0x10) (s_got_p50 + 0x18)
  (s_got_p50 + 0x20) (s_got_p50 + 0x28) c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm (s_got_p50 + 0x8) d_772 d_776
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808)).
Hypothesis ZOK : items_okb za 0 (__asan_region_is_poisoned_items (s_got_p50 + 0x10) (s_got_p50 + 0x18) (s_got_p50 +
  0x20) (s_got_p50 + 0x28) c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm (s_got_p50 + 0x8) d_772 d_776
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808) = true.
Hypothesis ZRG_s_got_p50 : (img_lo <= s_got_p50 /\ s_got_p50 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE : (img_lo <= s__ZN6__asan28asan_flags_dont_use_directlyE /\
  s__ZN6__asan28asan_flags_dont_use_directlyE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s___asan_shadow_memory_dynamic_address : (img_lo <= s___asan_shadow_memory_dynamic_address /\
  s___asan_shadow_memory_dynamic_address + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asan11kHighMemEndE : (img_lo <= s__ZN6__asan11kHighMemEndE /\ s__ZN6__asan11kHighMemEndE + 0x1000
  <= img_hi)%Z.
Hypothesis ZRG_s__ZN11__sanitizer21common_flags_dont_useE : (img_lo <= s__ZN11__sanitizer21common_flags_dont_useE /\
  s__ZN11__sanitizer21common_flags_dont_useE + 0x1000 <= img_hi)%Z.
Hypothesis ZCA_m2s : code_at segs c_228 (fill c_228 (P3CodeAnd17More.M2sPSharedCode.m2s_items (s_got_p50 + 0x10)
  (s_got_p50 + 0x18)
  (s_got_p50
  +
  0x20) (s_got_p50 + 0x28) (s_got_p50 + 0x8) d_284_m2s d_288_m2s s__ZN11__sanitizer11CheckFailedEPKciS1_yy)).
Hypothesis ZOK_m2s : items_okb c_228 0 (P3CodeAnd17More.M2sPSharedCode.m2s_items (s_got_p50 + 0x10) (s_got_p50 + 0x18)
  (s_got_p50 +
  0x20)
  (s_got_p50
  + 0x28) (s_got_p50 + 0x8) d_284_m2s d_288_m2s s__ZN11__sanitizer11CheckFailedEPKciS1_yy) = true.
Hypothesis ZCA_miz : code_at segs s__ZN11__sanitizer11mem_is_zeroEPKcm (fill s__ZN11__sanitizer11mem_is_zeroEPKcm
  (P3CodeAnd17More.MizPSharedCode._ZN11__sanitizer11mem_is_zeroEPKcm_items d_156_miz d_160_miz
    s__ZN11__sanitizer11CheckFailedEPKciS1_yy)).
Hypothesis ZOK_miz : items_okb s__ZN11__sanitizer11mem_is_zeroEPKcm 0
  (P3CodeAnd17More.MizPSharedCode._ZN11__sanitizer11mem_is_zeroEPKcm_items d_156_miz d_160_miz
    s__ZN11__sanitizer11CheckFailedEPKciS1_yy) =
  true.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Definition zc_m2s := @M2sPShared.m2s_spec segs img_lo img_hi c_228 d_284_m2s d_288_m2s
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy s_got_p50 s__ZN6__asan28asan_flags_dont_use_directlyE
    s___asan_shadow_memory_dynamic_address s__ZN6__asan11kHighMemEndE s__ZN11__sanitizer21common_flags_dont_useE ZCA_m2s
    ZOK_m2s ZRG_s_got_p50
  ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_s___asan_shadow_memory_dynamic_address
    ZRG_s__ZN6__asan11kHighMemEndE ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZIMG.
Definition zc_miz := @MizPSharedAnd2More.MizPShared.mem_is_zero_spec segs img_hi s__ZN11__sanitizer11mem_is_zeroEPKcm
  d_156_miz d_160_miz
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy ZCA_miz ZOK_miz.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, c_228, s__ZN11__sanitizer11mem_is_zeroEPKcm,
  d_772, d_776, s__ZN11__sanitizer11CheckFailedEPKciS1_yy, d_808, s_got_p50,
    s__ZN6__asan28asan_flags_dont_use_directlyE, s___asan_shadow_memory_dynamic_address, s__ZN6__asan11kHighMemEndE,
    s__ZN11__sanitizer21common_flags_dont_useE,
  d_284_m2s, ZCA, ZOK, ZRG_s_got_p50, ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE,
    ZRG_s___asan_shadow_memory_dynamic_address, ZRG_s__ZN6__asan11kHighMemEndE,
    ZRG_s__ZN11__sanitizer21common_flags_dont_useE, ZCA_m2s, ZOK_m2s, ZCA_miz,
  ZOK_miz, ZIMG) as ZU; clear ZU.
Local Ltac zstep ::= try ret_norm; pcnorm; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __asan_region_is_poisoned_items : simpl never.
Local Arguments P3CodeAnd17More.M2sPSharedCode.m2s_items : simpl never.
Local Arguments P3CodeAnd17More.MizPSharedCode._ZN11__sanitizer11mem_is_zeroEPKcm_items : simpl never.
Local Ltac StepFAndExecF.StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.
Local Notation rt_got m :=
  (rw_cells segs m s_got_p50 [C8 (Z_to_bv 64 s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64
    s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 s___asan_shadow_memory_dynamic_address);
                              C8 (Z_to_bv 64 (s__ZN6__asan11kHighMemEndE + 0x8)); C8 (Z_to_bv 64
                                (s__ZN6__asan11kHighMemEndE + 0x10)); C8 (Z_to_bv 64 s__ZN6__asan11kHighMemEndE)]).
Local Notation rt_shbase m := (rw_cells segs m s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]).
Local Notation rt_layout m := (rw_cells segs m s__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv
  64 0); C8 (Z_to_bv 64 0)]).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
End CANSEC1.
Ltac zify_lts K :=
  unfold bv_lts in K; rewrite ?land7_mod in K;
  rewrite !signed_lit_small64 in K by (Z.div_mod_to_equations; lia);
  zify_bool K.

Local Ltac acc_enrich ::= C8_2_general3.F_rip.acc_enrich_of_F_rip.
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
    d_808 s_got_p50 ZCA ZOK RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo LO RSTK.
      ltac2:(PinC.pin_clear
    [@segs; @za; @c_228; @s__ZN11__sanitizer11mem_is_zeroEPKcm; @d_772; @d_776;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_808; @s_got_p50; @ZCA; @ZOK; @RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2;
    @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @LO; @RSTK; @FR; @LO0;
      @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
    @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer21common_flags_dont_useE; @d_284_m2s; @ZRG_s_got_p50;
      @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s___asan_shadow_memory_dynamic_address;
      @ZRG_s__ZN6__asan11kHighMemEndE; @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_m2s;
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
                 x18 (Z_to_bv 64 (shad AB)) (Z_to_bv 64 AE) (Z_to_bv 64 s___asan_shadow_memory_dynamic_address) s6 s7 s8
                   s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (za + 0x164)) fc None m1 (seg_rom segs)).
    Proof using segs img_lo img_hi za c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm d_772 d_776
      s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808 s_got_p50 s__ZN6__asan28asan_flags_dont_use_directlyE
        s___asan_shadow_memory_dynamic_address s__ZN6__asan11kHighMemEndE s__ZN11__sanitizer21common_flags_dont_useE
        d_156_miz d_160_miz ZCA
      ZOK ZRG_s_got_p50 ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN6__asan11kHighMemEndE ZCA_miz ZOK_miz ZIMG
        RNG ra sp gp tp t1 t2 s0 s1 a0 a1 s2 s3 s4 s5 s6 s7
      s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo LO KLO APP NSZ RSTK RSH m1 junk8 FR ST1 MU1 WM1 MI1 GOT1 SHB1 LAY1 UNP1 NZ LO0
      AB AE RAB RAE. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @c_228; @s__ZN11__sanitizer11mem_is_zeroEPKcm;
      @d_772; @d_776; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_808; @s_got_p50;
        @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
        @s__ZN6__asan11kHighMemEndE;
      @s__ZN11__sanitizer21common_flags_dont_useE; @d_156_miz; @d_160_miz; @ZCA; @ZOK; @ZRG_s_got_p50;
        @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE; @ZCA_miz; @ZOK_miz;
      @ZIMG; @RNG; @ra; @sp; @gp; @tp; @t1; @t2; @s0; @s1; @a0; @a1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11;
      @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @LO; @KLO; @APP; @NSZ; @RSTK; @RSH; @m1; @junk8; @FR; @ST1; @MU1; @WM1;
      @MI1; @GOT1; @SHB1; @LAY1; @UNP1; @NZ; @LO0; @AB; @AE; @RAB; @RAE; @d_284_m2s;
        @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s__ZN11__sanitizer21common_flags_dont_useE;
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
                 (Z_to_bv 64 (n + B)) (Z_to_bv 64 (shad AB)) (Z_to_bv 64 AE) (Z_to_bv 64
                   s___asan_shadow_memory_dynamic_address) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (za + 0x110)) fc None m1 (seg_rom segs)).
    Proof using segs img_lo img_hi za c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm d_772 d_776
      s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808 s_got_p50 s__ZN6__asan28asan_flags_dont_use_directlyE
        s___asan_shadow_memory_dynamic_address s__ZN6__asan11kHighMemEndE s__ZN11__sanitizer21common_flags_dont_useE
        d_156_miz d_160_miz ZCA
      ZOK ZRG_s_got_p50 ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN6__asan11kHighMemEndE ZCA_miz ZOK_miz ZIMG
        RNG ra sp gp tp t1 t2 s0 s1 a0 a1 s2 s3 s4 s5 s6 s7
      s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo LO KLO APP NSZ RSTK RSH m1 junk8 FR ST1 MU1 WM1 MI1 GOT1 SHB1 LAY1 UNP1 NZ LO0
      AB AE RAB RAE. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @c_228; @s__ZN11__sanitizer11mem_is_zeroEPKcm;
      @d_772; @d_776; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_808; @s_got_p50;
        @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
        @s__ZN6__asan11kHighMemEndE;
      @s__ZN11__sanitizer21common_flags_dont_useE; @d_156_miz; @d_160_miz; @ZCA; @ZOK; @ZRG_s_got_p50;
        @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE; @ZCA_miz; @ZOK_miz;
      @ZIMG; @RNG; @ra; @sp; @gp; @tp; @t1; @t2; @s0; @s1; @a0; @a1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11;
      @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @LO; @KLO; @APP; @NSZ; @RSTK; @RSH; @m1; @junk8; @FR; @ST1; @MU1; @WM1;
      @MI1; @GOT1; @SHB1; @LAY1; @UNP1; @NZ; @LO0; @AB; @AE; @RAB; @RAE; @d_284_m2s;
        @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s__ZN11__sanitizer21common_flags_dont_useE;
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
                 (Z_to_bv 64 (n + B)) s3 s4 (Z_to_bv 64 s___asan_shadow_memory_dynamic_address) s6 s7 s8 s9 s10 s11 t3
                   t4 t5 t6)
            F (Z_to_bv 64 (za + 0xd4)) fc None m1 (seg_rom segs)).
    Proof using segs img_lo img_hi za c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm d_772 d_776
      s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808 s_got_p50 s__ZN6__asan28asan_flags_dont_use_directlyE
        s___asan_shadow_memory_dynamic_address s__ZN6__asan11kHighMemEndE s__ZN11__sanitizer21common_flags_dont_useE
        d_284_m2s d_288_m2s
      d_156_miz d_160_miz ZCA ZOK ZRG_s_got_p50 ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE
        ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN6__asan11kHighMemEndE
        ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_m2s ZOK_m2s ZCA_miz
      ZOK_miz ZIMG RNG ra sp gp tp t1 t2 s0 s1 a0 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo LO KLO APP
      NSZ RI RSTK RSH m1 junk8 FR ST1 MU1 WM1 MI1 GOT1 SHB1 LAY1 UNP1 NZ LO0. ltac2:(PinC.pin_clear [@segs; @img_lo;
      @img_hi; @za; @c_228; @s__ZN11__sanitizer11mem_is_zeroEPKcm; @d_772; @d_776;
      @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_808; @s_got_p50; @s__ZN6__asan28asan_flags_dont_use_directlyE;
        @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE;
        @s__ZN11__sanitizer21common_flags_dont_useE; @d_284_m2s;
      @d_288_m2s; @d_156_miz; @d_160_miz; @ZCA; @ZOK; @ZRG_s_got_p50; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
        @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
      @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_m2s; @ZOK_m2s; @ZCA_miz; @ZOK_miz; @ZIMG; @RNG; @ra; @sp;
        @gp; @tp; @t1; @t2; @s0; @s1; @a0;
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
                 s2 s3 s4 (Z_to_bv 64 s___asan_shadow_memory_dynamic_address) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (za + 0x8c)) fc None m1 (seg_rom segs)).
    Proof using segs img_lo img_hi za c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm d_772 d_776
      s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808 s_got_p50 s__ZN6__asan28asan_flags_dont_use_directlyE
        s___asan_shadow_memory_dynamic_address s__ZN6__asan11kHighMemEndE s__ZN11__sanitizer21common_flags_dont_useE
        d_284_m2s d_288_m2s
      d_156_miz d_160_miz ZCA ZOK ZRG_s_got_p50 ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE
        ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN6__asan11kHighMemEndE
        ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_m2s ZOK_m2s ZCA_miz
      ZOK_miz ZIMG RNG ra sp gp tp t1 t2 s0 s1 a0 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo LO KLO APP
      NSZ RI RSTK RSH m1 junk8 FR ST1 MU1 WM1 MI1 GOT1 SHB1 LAY1 UNP1 NZ LO0. ltac2:(PinC.pin_clear [@segs; @img_lo;
      @img_hi; @za; @c_228; @s__ZN11__sanitizer11mem_is_zeroEPKcm; @d_772; @d_776;
      @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_808; @s_got_p50; @s__ZN6__asan28asan_flags_dont_use_directlyE;
        @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE;
        @s__ZN11__sanitizer21common_flags_dont_useE; @d_284_m2s;
      @d_288_m2s; @d_156_miz; @d_160_miz; @ZCA; @ZOK; @ZRG_s_got_p50; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
        @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
      @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_m2s; @ZOK_m2s; @ZCA_miz; @ZOK_miz; @ZIMG; @RNG; @ra; @sp;
        @gp; @tp; @t1; @t2; @s0; @s1; @a0;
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
    s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808 s_got_p50 s__ZN6__asan28asan_flags_dont_use_directlyE
      s___asan_shadow_memory_dynamic_address s__ZN6__asan11kHighMemEndE s__ZN11__sanitizer21common_flags_dont_useE
      d_284_m2s d_288_m2s
    d_156_miz d_160_miz ZCA ZOK ZRG_s_got_p50 ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE
      ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN6__asan11kHighMemEndE
      ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_m2s ZOK_m2s ZCA_miz
    ZOK_miz ZIMG RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    m lo MI ST LO KLO GOT SHB LAY APP UNP NSZ RI RSTK RSH. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @c_228;
    @s__ZN11__sanitizer11mem_is_zeroEPKcm; @d_772; @d_776; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_808;
      @s_got_p50;
    @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE;
      @s__ZN11__sanitizer21common_flags_dont_useE; @d_284_m2s; @d_288_m2s; @d_156_miz; @d_160_miz; @ZCA; @ZOK;
      @ZRG_s_got_p50;
    @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s___asan_shadow_memory_dynamic_address;
      @ZRG_s__ZN6__asan11kHighMemEndE; @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_m2s; @ZOK_m2s; @ZCA_miz;
      @ZOK_miz; @ZIMG; @RNG; @ra;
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
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808 s_got_p50 s__ZN6__asan28asan_flags_dont_use_directlyE
    s___asan_shadow_memory_dynamic_address s__ZN6__asan11kHighMemEndE s__ZN11__sanitizer21common_flags_dont_useE
    d_284_m2s d_288_m2s d_156_miz
  d_160_miz ZCA ZOK ZRG_s_got_p50 ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN6__asan11kHighMemEndE
    ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_m2s ZOK_m2s ZCA_miz ZOK_miz ZIMG.
  ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @c_228; @s__ZN11__sanitizer11mem_is_zeroEPKcm; @d_772; @d_776;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_808; @s_got_p50; @s__ZN6__asan28asan_flags_dont_use_directlyE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @d_284_m2s;
  @d_288_m2s; @d_156_miz; @d_160_miz; @ZCA; @ZOK; @ZRG_s_got_p50; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE;
  @ZCA_m2s; @ZOK_m2s; @ZCA_miz; @ZOK_miz; @ZIMG; @lo; @MI; @ST; @LO; @KLO; @GOT; @SHB; @LAY; @APP; @UNP; @NSZ; @RI;
  @RSTK; @RSH; @m]). zport_use. intros until lo. intros MI ST LO KLO GOT SHB LAY APP UNP NSZ RI RSTK RSH. eapply
  rip_body; eassumption. Qed.
End CANSEC2.
End ZPORT.
End RipPShared.

Module ImsPShared.
(* module ImsPShared (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypotheses
   hold; zstep is the shared step. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ImgTop.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import StrFun.
Import Shadow.
Import StepFAndExecF.StepF.
Import AFreeModelAnd4More.ShadowTac.
Import STRW_memsetAndRunDraw.RunDraw.
Import WalkAndLiaTier0U.LiaTier0U.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymAmo SymAmoAddAnd5More.SymAmoAdd SymAmoAddAnd5More.SymStep1 SymPlainAnd3More.SymData
    SymPlainAnd3More.SymCall SymRet SymZc OffsetPairAnd3More.SymZb SymStepAndSymAcc.SymAcc SymAmoAddAnd5More.SymStore
    SymShadowAnd2More.SymShadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.AsanS.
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
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::=
  tlia_u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::=
  lia3_u.
Import ListNotations.
Open Scope bv_scope.
Import ZArithSel.
Export P3CodeAnd17More.ImsPSharedCode.
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section ZPORT.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable za : Z.
Variable d_44 : Z.
Variable s__ZN6__asan10AsanInitedEv : Z.
Variable s___sanitizer_internal_memset : Z.
Variable c_328 : Z.
Variable d_336 : Z.
Variable s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj : Z.
Variable s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE : Z.
Variable s___asan_region_is_poisoned : Z.
Variable d_520 : Z.
Variable s__ZN6__asan23IsInterceptorSuppressedEPKc : Z.
Variable c_552 : Z.
Variable c_648 : Z.
Variable d_688 : Z.
Variable s__ZN6__asan18ReportGenericErrorEmmmmbmjb : Z.
Variable s_memcpy : Z.
Variable s_memset : Z.
Variable s__ZN14__interception11real_memcpyE : Z.
Variable s__ZN6__asan28asan_flags_dont_use_directlyE : Z.
Variable s___asan_shadow_memory_dynamic_address : Z.
Variable s__ZN6__asanL11asan_initedE : Z.
Variable s__ZN11__sanitizer21common_flags_dont_useE : Z.
Variable c_228_rip : Z.
Variable s__ZN11__sanitizer11mem_is_zeroEPKcm_rip : Z.
Variable d_772_rip : Z.
Variable d_776_rip : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip : Z.
Variable d_284_m2s_rip : Z.
Variables d_808_rip d_288_m2s_rip d_156_miz_rip d_160_miz_rip : Z.
Hypothesis ZCA : code_at segs za (fill za (__interceptor_memset_items d_44 (d_336 + 0x10)
  (s__ZN14__interception11real_memcpyE + 0x8) s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memset c_328 d_336
  s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned
  d_520 s__ZN6__asan23IsInterceptorSuppressedEPKc c_552 c_648 d_688 s__ZN6__asan18ReportGenericErrorEmmmmbmjb)).
Hypothesis ZOK : items_okb za 0 (__interceptor_memset_items d_44 (d_336 + 0x10) (s__ZN14__interception11real_memcpyE +
  0x8) s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memset c_328 d_336
  s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned
  d_520 s__ZN6__asan23IsInterceptorSuppressedEPKc c_552 c_648 d_688 s__ZN6__asan18ReportGenericErrorEmmmmbmjb) = true.
Hypothesis ZNI : forall s1 s2 : Z, (img_hi <= s1)%Z -> no_image segs s1 s2.
Hypothesis ZRG_d_44 : (img_lo <= d_44 /\ d_44 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_d_336 : (img_lo <= d_336 /\ d_336 + 0x1000 <= img_hi)%Z.
Hypothesis ZRO_d_688 : ro_bytes_b segs d_688 (cbytes (C8 (Z_to_bv 64 0xaaaaaaaaaaaaaaaa%Z))) = true.
Hypothesis ZRG_d_688 : (img_lo <= d_688 /\ d_688 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s_memcpy : (img_lo <= s_memcpy /\ s_memcpy + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s_memset : (img_lo <= s_memset /\ s_memset + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN14__interception11real_memcpyE : (img_lo <= s__ZN14__interception11real_memcpyE /\
  s__ZN14__interception11real_memcpyE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE : (img_lo <= s__ZN6__asan28asan_flags_dont_use_directlyE /\
  s__ZN6__asan28asan_flags_dont_use_directlyE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s___asan_shadow_memory_dynamic_address : (img_lo <= s___asan_shadow_memory_dynamic_address /\
  s___asan_shadow_memory_dynamic_address + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asanL11asan_initedE : (img_lo <= s__ZN6__asanL11asan_initedE /\ s__ZN6__asanL11asan_initedE +
  0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN11__sanitizer21common_flags_dont_useE : (img_lo <= s__ZN11__sanitizer21common_flags_dont_useE /\
  s__ZN11__sanitizer21common_flags_dont_useE + 0x1000 <= img_hi)%Z.
Hypothesis ZCA_memset : code_at segs s_memset (fill s_memset P3CodeAnd17More.MemsetSharedCode.memset_items).
Hypothesis ZOK_memset : items_okb s_memset 0 P3CodeAnd17More.MemsetSharedCode.memset_items = true.
Hypothesis ZCA_rip : code_at segs s___asan_region_is_poisoned (fill s___asan_region_is_poisoned
  (P3CodeAnd17More.RipPSharedCode.__asan_region_is_poisoned_items (d_336 + 0x10) (d_336 + 0x18) (d_336 + 0x20) (d_336 +
    0x28) c_228_rip
  s__ZN11__sanitizer11mem_is_zeroEPKcm_rip (d_336 + 0x8) d_772_rip d_776_rip
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_808_rip)).
Hypothesis ZOK_rip : items_okb s___asan_region_is_poisoned 0
  (P3CodeAnd17More.RipPSharedCode.__asan_region_is_poisoned_items (d_336 +
  0x10)
  (d_336 + 0x18) (d_336 + 0x20) (d_336 + 0x28) c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip (d_336 + 0x8)
  d_772_rip d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_808_rip) = true.
Hypothesis ZB_rip : zbundle (((img_lo <= (s__ZN6__asanL11asan_initedE + 0x8) /\ (s__ZN6__asanL11asan_initedE + 0x8) +
  0x1000 <= img_hi)%Z) /\ (code_at segs
  c_228_rip (fill c_228_rip (P3CodeAnd17More.M2sPSharedCode.m2s_items (d_336 + 0x10) (d_336 + 0x18) (d_336 + 0x20)
    (d_336 + 0x28) (d_336
    +
  0x8) d_284_m2s_rip d_288_m2s_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip))) /\ (items_okb c_228_rip 0
  (P3CodeAnd17More.M2sPSharedCode.m2s_items (d_336 + 0x10) (d_336 + 0x18) (d_336 + 0x20) (d_336 + 0x28) (d_336 + 0x8)
    d_284_m2s_rip
  d_288_m2s_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip) = true) /\ (code_at segs
  s__ZN11__sanitizer11mem_is_zeroEPKcm_rip (fill s__ZN11__sanitizer11mem_is_zeroEPKcm_rip
  (P3CodeAnd17More.MizPSharedCode._ZN11__sanitizer11mem_is_zeroEPKcm_items d_156_miz_rip d_160_miz_rip
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip))) /\ (items_okb s__ZN11__sanitizer11mem_is_zeroEPKcm_rip 0
  (P3CodeAnd17More.MizPSharedCode._ZN11__sanitizer11mem_is_zeroEPKcm_items d_156_miz_rip d_160_miz_rip
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip) = true)).
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Definition zc_memset := @MemsetShared.memset_spec segs s_memset ZCA_memset ZOK_memset.
Definition zc_rip := ltac:(let H := fresh "H" in pose proof (@RipPShared.rip_spec segs img_lo img_hi
  s___asan_region_is_poisoned c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_808_rip d_336 s__ZN6__asan28asan_flags_dont_use_directlyE
    s___asan_shadow_memory_dynamic_address (s__ZN6__asanL11asan_initedE + 0x8)
    s__ZN11__sanitizer21common_flags_dont_useE d_284_m2s_rip
  d_288_m2s_rip d_156_miz_rip d_160_miz_rip ZCA_rip ZOK_rip ZRG_d_336 ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE
    ZRG_s___asan_shadow_memory_dynamic_address (proj1 ZB_rip)
  ZRG_s__ZN11__sanitizer21common_flags_dont_useE (proj1 (proj2 ZB_rip)) (proj1 (proj2 (proj2 ZB_rip))) (proj1 (proj2
    (proj2 (proj2 ZB_rip)))) (proj2
  (proj2 (proj2 (proj2 ZB_rip)))) ZIMG) as H; zc_norm H; exact H).
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, d_44, s__ZN6__asan10AsanInitedEv,
  s___sanitizer_internal_memset, c_328, d_336, s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj,
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE, s___asan_region_is_poisoned,
  d_520, s__ZN6__asan23IsInterceptorSuppressedEPKc, c_552, c_648, d_688, s__ZN6__asan18ReportGenericErrorEmmmmbmjb,
  s_memcpy, s_memset, s__ZN14__interception11real_memcpyE, s__ZN6__asan28asan_flags_dont_use_directlyE,
    s___asan_shadow_memory_dynamic_address, s__ZN6__asanL11asan_initedE, s__ZN11__sanitizer21common_flags_dont_useE,
    c_228_rip, s__ZN11__sanitizer11mem_is_zeroEPKcm_rip,
  d_772_rip, d_776_rip, s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip, d_284_m2s_rip, ZCA, ZOK, ZNI, ZRG_d_44,
  ZRG_d_336, ZRO_d_688, ZRG_d_688, ZRG_s_memcpy, ZRG_s_memset, ZRG_s__ZN14__interception11real_memcpyE,
    ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE, ZRG_s___asan_shadow_memory_dynamic_address,
    ZRG_s__ZN6__asanL11asan_initedE,
  ZRG_s__ZN11__sanitizer21common_flags_dont_useE, ZCA_memset, ZOK_memset, ZCA_rip, ZOK_rip, ZB_rip, ZIMG) as ZU; clear
    ZU.
Local Ltac zstep ::= try ret_norm; pcnorm; first [ sstep8c ZCA ZOK | sym_ro d_688 0xaaaaaaaaaaaaaaaa%Z ZRO_d_688; sstep8c ZCA ZOK ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __interceptor_memset_items : simpl never.
Local Arguments P3CodeAnd17More.MemsetSharedCode.memset_items : simpl never.
Local Arguments P3CodeAnd17More.RipPSharedCode.__asan_region_is_poisoned_items : simpl never.
Local Arguments P3CodeAnd17More.M2sPSharedCode.m2s_items : simpl never.
Local Arguments P3CodeAnd17More.MizPSharedCode._ZN11__sanitizer11mem_is_zeroEPKcm_items : simpl never.
Local Ltac StepFAndExecF.StepF.step ::= pcnorm; first [ sstep8_1 ZCA ZOK | sym_ro d_688 0xaaaaaaaaaaaaaaaa%Z ZRO_d_688;
  sstep8_1 ZCA ZOK ].
Local Notation rt_got m :=
  (rw_cells segs m d_336 [C8 (Z_to_bv 64 s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64
    s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 s___asan_shadow_memory_dynamic_address);
                              C8 (Z_to_bv 64 (s__ZN6__asanL11asan_initedE + 0x10)); C8 (Z_to_bv 64
                                (s__ZN6__asanL11asan_initedE + 0x18)); C8 (Z_to_bv 64 (s__ZN6__asanL11asan_initedE +
                                0x8))]).
Local Notation rt_got_ric m := (rw_cells segs m d_44 [C8 (Z_to_bv 64 (s__ZN6__asanL11asan_initedE + 0x1))]).
Local Notation rt_shbase m := (rw_cells segs m s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]).
Local Notation rt_inited m := (rw_cells segs m s__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]).
Local Notation rt_layout m := (rw_cells segs m (s__ZN6__asanL11asan_initedE + 0x8) [C8 (Z_to_bv 64 0x7fffffffffff); C8
  (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Local Notation rt_real_mem m := (rw_cells segs m s__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 s_memcpy); C8
  (Z_to_bv 64 s_memset)]).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= first [ acc_zrg | acc_hint_shadow2 ].
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.

Section CANSEC1. Context {rc : runConstT}.
Definition memset_i_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 2224, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (bv_unsigned a0)
         [CB (Z.to_nat (bv_unsigned a2)) (repeat (Z_to_bv 8 (bv_unsigned a1 mod 256)) (Z.to_nat (bv_unsigned a2)))].

Section Proofs.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (junk : list byte) (RLO2 RHI2 : Z).
  Notation D := (bv_unsigned a0).
  Notation n := (bv_unsigned a2).
  Hypothesis MI : mem_inv segs m.
  Hypothesis ST : stk segs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2224)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis RIC : rt_got_ric m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis INI : rt_inited m.
  Hypothesis LAY : rt_layout m.
  Hypothesis REAL : rt_real_mem m.
  Hypothesis DST : rw_cells segs m D [CB (Z.to_nat n) junk].
  Hypothesis SEPD : (D + n <= lo \/ bv_unsigned sp <= D)%Z.
  Hypothesis APPD : app_blk D (D + n).
  Hypothesis UDST : unpoisoned m D (D + n).
  Hypothesis NSZ : (n <= 2^40)%Z.
  Hypothesis R2 : (RLO2 <= D /\ D + n <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z.
  Hypothesis WR2 : wr_at segs m (shad RLO2) (shad RHI2 - shad RLO2).
  Hypothesis RI : rng RNG img_lo (img_hi - img_lo).
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RD : rng RNG D n.
  Hypothesis RSH2 : rng RNG (shad RLO2) (shad RHI2 - shad RLO2).

  Notation POST := (memset_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 lo m).

  Definition INV (mc : word -> option byte) : Prop :=
    rw_cells segs mc (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk segs mc lo (bv_unsigned sp + -2144)
    /\ stk segs mc (bv_unsigned sp + -2144) (bv_unsigned sp + -64)
    /\ munch [(bv_unsigned sp + -2224, bv_unsigned sp)]%Z m mc
    /\ wmono segs m mc /\ mem_inv segs mc
    /\ rt_got mc /\ rt_got_ric mc /\ rt_shbase mc /\ rt_inited mc /\ rt_layout mc /\ rt_real_mem mc
    /\ unpoisoned mc D (D + n)
    /\ wr_at segs mc (shad RLO2) (shad RHI2 - shad RLO2).

  Definition BND : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2224 /\ KHIGH <= lo /\ 0 <= n < 2^64 /\ n <= 2^40
     /\ 0 <= D /\ D + n + 8 <= KEND
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad D /\ shad (D + n - 1) + 1 <= shad RHI2 /\ shad RHI2 <= KHIGH
     /\ 0 <= Z.shiftr D 3 < 2^44 /\ -1 <= Z.shiftr (D + n + -1) 3 < 2^44
     /\ shad RLO2 mod 8 = 0 /\ shad RHI2 mod 8 = 0
     /\ RLO2 <= D /\ D + n <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0)%Z.

  Lemma BND_ok : BND.
  Proof using segs sp a0 a2 m lo RLO2 RHI2 ST LO KLO APPD NSZ R2. ltac2:(PinC.pin_clear [@segs; @sp; @a0; @a2; @m; @lo;
    @RLO2; @RHI2; @ST; @LO; @KLO; @APPD; @NSZ; @R2; @za; @d_44; @s__ZN6__asan10AsanInitedEv;
    @s___sanitizer_internal_memset; @c_328; @d_336; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_520; @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_552; @c_648; @d_688;
    @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @s_memcpy; @s_memset; @s__ZN14__interception11real_memcpyE;
      @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
      @s__ZN6__asanL11asan_initedE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA; @ZOK; @ZNI; @ZRG_d_44; @ZRG_d_336; @ZRO_d_688;
    @ZRG_d_688; @ZRG_s_memcpy; @ZRG_s_memset; @ZRG_s__ZN14__interception11real_memcpyE;
      @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s___asan_shadow_memory_dynamic_address;
      @ZRG_s__ZN6__asanL11asan_initedE; @ZRG_s__ZN11__sanitizer21common_flags_dont_useE;
    @ZCA_memset; @ZOK_memset; @ZCA_rip; @ZOK_rip; @ZB_rip; @ZIMG; @RNG; @RSTK; @DST; @SEPD]).
    unfold BND. pose proof (bv_unsigned_in_range 64 a2) as Rn. unfold bv_modulus in Rn.
    destruct ST as (L0 & _). destruct APPD as [LED AD]. unfold KLOW, KHIGH, KEND in *.
    pose proof R2 as R2'. unfold sf_hide in R2'.
    rewrite !shad_div, !Z.shiftr_div_pow2 by lia. unfold ASHOFF. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rn.
    first [clear -Rn L0 LO KLO NSZ LED AD R2'; Z.div_mod_to_equations; nia | Z.div_mod_to_equations; nia].
  Qed.

  Ltac acc_facts B ::= pose proof BND_ok as B; unfold BND, KHIGH, KEND in B.

  Definition BL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2224 /\ 17594333495296 <= lo /\ 0 <= n < 2^64 /\ 0 <= D /\ D + n + 8 <= 2^47
     /\ 0 <= Z.shiftr D 3 < 2^44 /\ -1 <= Z.shiftr (D + n + -1) 3 < 2^44
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad D /\ shad (D + n - 1) + 1 <= shad RHI2 /\ shad RHI2 <= 17594333495296)%Z.
  Lemma BL_ok : BL. Proof using segs sp a0 a2 m lo RLO2 RHI2 ST LO KLO APPD NSZ R2. ltac2:(PinC.pin_clear [@segs; @sp;
    @a0; @a2; @m; @lo; @RLO2; @RHI2; @ST; @LO; @KLO; @APPD; @NSZ; @R2; @za; @d_44; @s__ZN6__asan10AsanInitedEv;
    @s___sanitizer_internal_memset; @c_328; @d_336; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_520; @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_552; @c_648; @d_688;
    @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @s_memcpy; @s_memset; @s__ZN14__interception11real_memcpyE;
      @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
      @s__ZN6__asanL11asan_initedE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA; @ZOK; @ZNI; @ZRG_d_44; @ZRG_d_336; @ZRO_d_688;
    @ZRG_d_688; @ZRG_s_memcpy; @ZRG_s_memset; @ZRG_s__ZN14__interception11real_memcpyE;
      @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s___asan_shadow_memory_dynamic_address;
      @ZRG_s__ZN6__asanL11asan_initedE; @ZRG_s__ZN11__sanitizer21common_flags_dont_useE;
    @ZCA_memset; @ZOK_memset; @ZCA_rip; @ZOK_rip; @ZB_rip; @ZIMG; @RNG; @RSTK; @DST; @SEPD]). pose proof BND_ok as B.
    unfold BND, KHIGH, KEND in B. unfold BL. lia. Qed.

  Ltac inv_open H :=
    destruct H as (FR & ST1 & STP & MU1 & WM1 & MI1 & GOT1 & RIC1 & SHB1 & INI1 & LAY1 & REAL1 & UD1 & WR21).

  Ltac prep IV :=
    pose proof IV as IV0; inv_open IV;
    let B := fresh "BL" in pose proof BL_ok as B; unfold BL in B;
    assert (RSTK' : rng RNG (bv_unsigned sp + -2224) 2224) by (eapply rng_sub'; [exact RSTK| lia]);
    change (?P) with (sf_hide P) in DST; change (?P) with (sf_hide P) in SEPD; change (?P) with (sf_hide P) in R2;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO; change (?P) with (sf_hide P) in NSZ.

  Lemma inv_of : forall mc,
    rw_cells segs mc (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk segs mc lo (bv_unsigned sp + -2144) ->
    stk segs mc (bv_unsigned sp + -2144) (bv_unsigned sp + -64) ->
    munch [(bv_unsigned sp + -2224, bv_unsigned sp)]%Z m mc -> wmono segs m mc -> mem_inv segs mc ->
    rt_got mc -> rt_got_ric mc -> rt_shbase mc -> rt_inited mc -> rt_layout mc -> rt_real_mem mc ->
    INV mc.
  Proof using segs d_44 d_336 s_memcpy s_memset s__ZN14__interception11real_memcpyE
    s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address s__ZN6__asanL11asan_initedE
    s__ZN11__sanitizer21common_flags_dont_useE ra sp s0 s1 a0 a2 s2 s3 s4 s5 s6
    m lo RLO2 RHI2 ST LO KLO APPD UDST NSZ R2 WR2. ltac2:(PinC.pin_clear [@segs; @d_44; @d_336; @s_memcpy; @s_memset;
    @s__ZN14__interception11real_memcpyE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
      @s___asan_shadow_memory_dynamic_address; @s__ZN6__asanL11asan_initedE;
      @s__ZN11__sanitizer21common_flags_dont_useE; @ra; @sp; @s0; @s1; @a0; @a2; @s2; @s3; @s4; @s5; @s6; @m; @lo;
    @RLO2; @RHI2; @ST; @LO; @KLO; @APPD; @UDST; @NSZ; @R2; @WR2; @za; @s__ZN6__asan10AsanInitedEv;
    @s___sanitizer_internal_memset; @c_328; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_520; @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_552; @c_648; @d_688;
    @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip;
    @d_776_rip; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA; @ZOK; @ZNI; @ZRG_d_44; @ZRG_d_336;
    @ZRO_d_688; @ZRG_d_688; @ZRG_s_memcpy; @ZRG_s_memset; @ZRG_s__ZN14__interception11real_memcpyE;
      @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s___asan_shadow_memory_dynamic_address;
      @ZRG_s__ZN6__asanL11asan_initedE;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_memset; @ZOK_memset; @ZCA_rip; @ZOK_rip; @ZB_rip; @ZIMG; @RNG;
      @RSTK; @DST; @SEPD]).
    intros mc FR ST1 STP MU1 WM1 MI1 G1 G2 G3 G4 G5 G6. pose proof BND_ok as B. unfold BND, KHIGH, KEND in B.
    split; [exact FR|]. repeat (split; [assumption|]).
    assert (SS : forall lo' hi', (0 <= lo' -> hi' + 8 <= 2^47 -> shad (hi' - 1) + 1 <= 17594333495296)%Z).
    { intros lo' hi' H1 H2. rewrite shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia. }
    split. { eapply unpoisoned_munch; [exact UDST | exact MU1 |]. cbn [disjoint_from]. pose proof (SS D (D + n)%Z). lia. }
    eapply wr_at_transport; eassumption.
  Qed.

  Lemma LX : forall mc x1 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x28 x29 x30 x31,
    INV mc ->
    evtF segs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (za + 0x94)) fc None mc (seg_rom segs)).
  Proof using segs img_lo img_hi za d_44 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memset c_328 d_336
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned
    d_520 s__ZN6__asan23IsInterceptorSuppressedEPKc c_552 c_648 d_688 s__ZN6__asan18ReportGenericErrorEmmmmbmjb s_memcpy
    s_memset s__ZN14__interception11real_memcpyE s__ZN6__asan28asan_flags_dont_use_directlyE
      s___asan_shadow_memory_dynamic_address s__ZN6__asanL11asan_initedE s__ZN11__sanitizer21common_flags_dont_useE ZCA
      ZOK ZRG_s__ZN14__interception11real_memcpyE ZCA_memset ZOK_memset RNG ra sp gp tp s0 s1 a0
    a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo junk RLO2 RHI2 ST LO KLO DST SEPD APPD NSZ R2 RI RSTK RD.
    ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @d_44; @s__ZN6__asan10AsanInitedEv;
    @s___sanitizer_internal_memset; @c_328; @d_336; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_520; @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_552; @c_648; @d_688;
    @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @s_memcpy; @s_memset; @s__ZN14__interception11real_memcpyE;
      @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
      @s__ZN6__asanL11asan_initedE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @ZCA; @ZOK; @ZRG_s__ZN14__interception11real_memcpyE; @ZCA_memset; @ZOK_memset; @RNG; @ra; @sp; @gp; @tp; @s0; @s1;
      @a0; @a1; @a2; @s2; @s3;
    @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @junk; @RLO2; @RHI2; @ST; @LO; @KLO; @DST; @SEPD; @APPD;
    @NSZ; @R2; @RI; @RSTK; @RD; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZNI; @ZRG_d_44; @ZRG_d_336; @ZRO_d_688; @ZRG_d_688;
    @ZRG_s_memcpy; @ZRG_s_memset; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
      @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asanL11asan_initedE;
      @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_rip; @ZOK_rip; @ZB_rip;
    @ZIMG]).
    intros until x31. intros IV. prep IV.
    assert (DST1 : rw_cells segs mc D [CB (Z.to_nat n) junk]).
    { unfold sf_hide in *. eapply rw_cells_transport; [exact DST | exact MU1 | exact WM1 |]. cbn [disjoint_from cells_size csize Nat.add]. lia. }
    zstep. zstep. zstep.
    unfold sf_hide in SEPD.
    apply (munch_weaken _ [(bv_unsigned sp + -2224, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z) in MU1.
    2:{ unfold sub_fp; cbn [outside]; intros; lia. }
    clear GOT1 RIC1 SHB1 INI1 LAY1 REAL1 WR21.
    call_entry ZCA_memset; call zc_memset; [exact DST1 | exact MI1 |].
    do 11 zstep.
    pose proof (stk_merge segs _ _ _ _ ST1 STP ltac:(lia)) as ST1'. clear ST1 STP.
    release_frame FR ST1' (bv_unsigned sp). finish.
  Qed.

  Lemma LWL : forall mc (k : nat) (c : Z) x5 x6 x7 x9 x16 x17 x18 x19 x20 x22 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    Z.to_nat (shad (D + n - 1) - c) = k -> (shad D <= c < shad (D + n - 1))%Z ->
    evtF segs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 a0 a1 a2
               (Z_to_bv 64 c) (Z_to_bv 64 (2147450880 + Z.shiftr (D + n + -1) 3)) (Z_to_bv 64 0) x16 x17
               x18 x19 x20 (Z_to_bv 64 (bv_unsigned sp + -2136)) x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (za + 0x1c8)) fc None mc (seg_rom segs)).
  Proof using segs img_lo img_hi za d_44 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memset c_328 d_336
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned
    d_520 s__ZN6__asan23IsInterceptorSuppressedEPKc c_552 c_648 d_688 s__ZN6__asan18ReportGenericErrorEmmmmbmjb s_memcpy
    s_memset s__ZN14__interception11real_memcpyE s__ZN6__asan28asan_flags_dont_use_directlyE
      s___asan_shadow_memory_dynamic_address s__ZN6__asanL11asan_initedE s__ZN11__sanitizer21common_flags_dont_useE ZCA
      ZOK ZRG_s__ZN14__interception11real_memcpyE ZCA_memset ZOK_memset RNG ra sp gp tp s0 s1 a0
    a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo junk RLO2 RHI2 ST LO KLO DST SEPD APPD NSZ R2 RI RSTK RD RSH2.
    ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @d_44; @s__ZN6__asan10AsanInitedEv;
    @s___sanitizer_internal_memset; @c_328; @d_336; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_520; @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_552; @c_648; @d_688;
    @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @s_memcpy; @s_memset; @s__ZN14__interception11real_memcpyE;
      @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
      @s__ZN6__asanL11asan_initedE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @ZCA; @ZOK; @ZRG_s__ZN14__interception11real_memcpyE; @ZCA_memset; @ZOK_memset; @RNG; @ra; @sp; @gp; @tp; @s0; @s1;
      @a0; @a1; @a2; @s2; @s3;
    @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @junk; @RLO2; @RHI2; @ST; @LO; @KLO; @DST; @SEPD; @APPD;
    @NSZ; @R2; @RI; @RSTK; @RD; @RSH2; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZNI; @ZRG_d_44; @ZRG_d_336; @ZRO_d_688; @ZRG_d_688;
    @ZRG_s_memcpy; @ZRG_s_memset; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
      @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asanL11asan_initedE;
      @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_rip; @ZOK_rip; @ZB_rip;
    @ZIMG]).
    intros until x31. intros IV N1 Hk Hc. prep IV.
    revert c x16 Hk Hc. induction k as [|k IH]; intros c x16 Hk Hc; [exfalso; lia|].
    assert (SL : (shad (D + n - 1) = 2147450880 + Z.shiftr (D + n + -1) 3)%Z) by (unfold shad, ASHOFF; f_equal; f_equal; lia).
    pose proof (unpoisoned_full_rd segs mc D (D + n) c UD1 ltac:(lia)
                  ltac:(rewrite !shad_div in Hc; unfold ASHOFF in *; Z.div_mod_to_equations; lia)) as RDc.
    zstep. cbv beta. zsimp. zstep. zstep. fold_lits. zstep. if_cases K; zify_cond K.
    - apply IH; lia.
    - zstep. zstep. if_cases K'; zify_cond K'. 2:{ exfalso. clear - K'. cbv in K'. lia. }
      eapply LX; eassumption.
  Qed.

  Lemma LWS : forall mc x5 x6 x7 x9 x16 x17 x18 x19 x20 x22 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    evtF segs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 a0 a1 a2
               (Z_to_bv 64 (2147450880 + Z.shiftr D 3)) (Z_to_bv 64 (2147450880 + Z.shiftr (D + n + -1) 3))
               (Z_to_bv 64 (D + n + -1)) x16 x17
               x18 x19 x20 (Z_to_bv 64 (bv_unsigned sp + -2136)) x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (za + 0x1ac)) fc None mc (seg_rom segs)).
  Proof using segs img_lo img_hi za d_44 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memset c_328 d_336
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned
    d_520 s__ZN6__asan23IsInterceptorSuppressedEPKc c_552 c_648 d_688 s__ZN6__asan18ReportGenericErrorEmmmmbmjb s_memcpy
    s_memset s__ZN14__interception11real_memcpyE s__ZN6__asan28asan_flags_dont_use_directlyE
      s___asan_shadow_memory_dynamic_address s__ZN6__asanL11asan_initedE s__ZN11__sanitizer21common_flags_dont_useE ZCA
      ZOK ZRG_s__ZN14__interception11real_memcpyE ZCA_memset ZOK_memset RNG ra sp gp tp s0 s1 a0
    a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo junk RLO2 RHI2 ST LO KLO DST SEPD APPD NSZ R2 RI RSTK RD RSH2.
    ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @d_44; @s__ZN6__asan10AsanInitedEv;
    @s___sanitizer_internal_memset; @c_328; @d_336; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_520; @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_552; @c_648; @d_688;
    @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @s_memcpy; @s_memset; @s__ZN14__interception11real_memcpyE;
      @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
      @s__ZN6__asanL11asan_initedE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @ZCA; @ZOK; @ZRG_s__ZN14__interception11real_memcpyE; @ZCA_memset; @ZOK_memset; @RNG; @ra; @sp; @gp; @tp; @s0; @s1;
      @a0; @a1; @a2; @s2; @s3;
    @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @junk; @RLO2; @RHI2; @ST; @LO; @KLO; @DST; @SEPD; @APPD;
    @NSZ; @R2; @RI; @RSTK; @RD; @RSH2; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZNI; @ZRG_d_44; @ZRG_d_336; @ZRO_d_688; @ZRG_d_688;
    @ZRG_s_memcpy; @ZRG_s_memset; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
      @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asanL11asan_initedE;
      @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_rip; @ZOK_rip; @ZB_rip;
    @ZIMG]).
    intros until x31. intros IV N1. prep IV.
    destruct (unpoisoned_check_rd segs mc D (D + n) (D + n + -1) 1 UD1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
    unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
    zstep. rewrite sxb_sval. do 5 zstep.
    rewrite land7_mod. rewrite (aip_zero ((D + n + -1) mod 8) (sval b2)) by (Z.div_mod_to_equations; lia).
    zstep. if_cases K6; zify_cond K6.
    - zstep. zstep. if_cases K7; zify_cond K7. 2:{ exfalso. clear - K7. cbv in K7. lia. }
      eapply LX; eassumption.
    - eapply LWL; [exact IV0 | assumption | reflexivity |].
      unfold shad, ASHOFF in K6 |- *. rewrite !Z.shiftr_div_pow2 in K6 |- * by lia. change (2^3)%Z with 8%Z in K6 |- *.
      Z.div_mod_to_equations; lia.
  Qed.

  Lemma LB : forall mc x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x28 x29 x30 x31,
    INV mc ->
    evtF segs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (za + 0x3c)) fc None mc (seg_rom segs)).
  Proof using segs img_lo img_hi za d_44 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memset c_328 d_336
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned
    d_520 s__ZN6__asan23IsInterceptorSuppressedEPKc c_552 c_648 d_688 s__ZN6__asan18ReportGenericErrorEmmmmbmjb s_memcpy
    s_memset s__ZN14__interception11real_memcpyE s__ZN6__asan28asan_flags_dont_use_directlyE
      s___asan_shadow_memory_dynamic_address s__ZN6__asanL11asan_initedE s__ZN11__sanitizer21common_flags_dont_useE
      c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip
    d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_284_m2s_rip d_808_rip d_288_m2s_rip d_156_miz_rip
    d_160_miz_rip ZCA ZOK ZNI ZRG_d_44 ZRG_d_336 ZRG_s__ZN14__interception11real_memcpyE
      ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_s___asan_shadow_memory_dynamic_address
      ZRG_s__ZN6__asanL11asan_initedE ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_memset
    ZOK_memset ZCA_rip ZOK_rip ZB_rip ZIMG RNG ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo junk
    RLO2 RHI2 ST LO KLO DST SEPD APPD UDST NSZ R2 WR2 RI RSTK RD RSH2. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi;
    @za; @d_44; @s__ZN6__asan10AsanInitedEv; @s___sanitizer_internal_memset; @c_328; @d_336;
    @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_520; @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_552; @c_648; @d_688;
    @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @s_memcpy; @s_memset; @s__ZN14__interception11real_memcpyE;
      @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
      @s__ZN6__asanL11asan_initedE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @d_808_rip; @d_288_m2s_rip; @d_156_miz_rip;
    @d_160_miz_rip; @ZCA; @ZOK; @ZNI; @ZRG_d_44; @ZRG_d_336; @ZRG_s__ZN14__interception11real_memcpyE;
      @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s___asan_shadow_memory_dynamic_address;
      @ZRG_s__ZN6__asanL11asan_initedE;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_memset; @ZOK_memset; @ZCA_rip; @ZOK_rip; @ZB_rip; @ZIMG; @RNG;
      @ra; @sp; @gp; @tp; @s0; @s1;
    @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @junk; @RLO2; @RHI2; @ST; @LO;
    @KLO; @DST; @SEPD; @APPD; @UDST; @NSZ; @R2; @WR2; @RI; @RSTK; @RD; @RSH2; @ZRO_d_688; @ZRG_d_688; @ZRG_s_memcpy;
    @ZRG_s_memset]).
    intros until x31. intros IV. prep IV.
    zstep. rewrite zb_lxor_ones by lia. zstep. zstep. zstep. if_cases K1; zify_cond K1. { exfalso. lia. }
    zstep. zstep. zstep. if_cases K2; zify_cond K2.
    -
      zstep. if_cases K3; zify_cond K3.
      2:{ zstep. eapply LX; exact IV0. }
      do 5 zstep.
      call_entry ZCA_rip; call_sp zc_rip;
        [ exact MI1 | exact ST1 | lia | unfold KHIGH; lia | exact GOT1 | exact SHB1 | exact LAY1 | exact APPD | exact UD1
        | pose proof BND_ok as B; unfold BND in B; lia
        | eapply rng_sub'; [exact RSTK | lia] | ].
      do 5 zstep. if_cases K4; zify_cond K4. 2:{ exfalso. clear -K4. cbv in K4. lia. }
      eapply LX; eapply inv_of; eassumption.
    -
      assert (N1 : (1 <= n <= 64)%Z) by (clear - K2 BL0; Z.div_mod_to_equations; lia).
      do 11 zstep.
      change 18446744073709551608%Z with (2^64 - 2^3)%Z. rewrite !land_align_down by lia. zsimp.
      unfold sf_hide in R2.
      destruct (shadow_probe8 segs mc RLO2 RHI2 D WR21 ltac:(apply ZNI; pose proof BND_ok as B; unfold BND in B; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R2; lia)) as [w1 P1].
      destruct (shadow_probe8 segs mc RLO2 RHI2 (D + n + -1) WR21 ltac:(apply ZNI; pose proof BND_ok as B; unfold BND in B; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R2; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      do 4 zstep. if_cases K5; zify_cond K5.
      + eapply LWS; eassumption.
      + eapply LX; exact IV0.
  Qed.

  Lemma memset_i_body :
    evtF segs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
  Proof using segs img_lo img_hi za d_44 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memset c_328 d_336
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned
    d_520 s__ZN6__asan23IsInterceptorSuppressedEPKc c_552 c_648 d_688 s__ZN6__asan18ReportGenericErrorEmmmmbmjb s_memcpy
    s_memset s__ZN14__interception11real_memcpyE s__ZN6__asan28asan_flags_dont_use_directlyE
      s___asan_shadow_memory_dynamic_address s__ZN6__asanL11asan_initedE s__ZN11__sanitizer21common_flags_dont_useE
      c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip
    d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_284_m2s_rip d_808_rip d_288_m2s_rip d_156_miz_rip
    d_160_miz_rip ZCA ZOK ZNI ZRG_d_44 ZRG_d_336 ZRG_s__ZN14__interception11real_memcpyE
      ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_s___asan_shadow_memory_dynamic_address
      ZRG_s__ZN6__asanL11asan_initedE ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_memset
    ZOK_memset ZCA_rip ZOK_rip ZB_rip ZIMG RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
    s9 s10 s11 t3 t4 t5 t6 F fc m lo junk RLO2 RHI2 MI ST LO KLO GOT RIC SHB INI LAY REAL DST SEPD APPD UDST NSZ R2 WR2
    RI RSTK RD RSH2. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @d_44; @s__ZN6__asan10AsanInitedEv;
    @s___sanitizer_internal_memset; @c_328; @d_336; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_520; @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_552; @c_648; @d_688;
    @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @s_memcpy; @s_memset; @s__ZN14__interception11real_memcpyE;
      @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
      @s__ZN6__asanL11asan_initedE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @d_808_rip; @d_288_m2s_rip; @d_156_miz_rip;
    @d_160_miz_rip; @ZCA; @ZOK; @ZNI; @ZRG_d_44; @ZRG_d_336; @ZRG_s__ZN14__interception11real_memcpyE;
      @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s___asan_shadow_memory_dynamic_address;
      @ZRG_s__ZN6__asanL11asan_initedE;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_memset; @ZOK_memset; @ZCA_rip; @ZOK_rip; @ZB_rip; @ZIMG; @RNG;
      @ra; @sp; @gp; @tp; @t0; @t1;
    @t2; @s0; @s1; @a0; @a1; @a2; @a3; @a4; @a5; @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4;
    @t5; @t6; @F; @fc; @m; @lo; @junk; @RLO2; @RHI2; @MI; @ST; @LO; @KLO; @GOT; @RIC; @SHB; @INI; @LAY; @REAL; @DST;
    @SEPD; @APPD; @UDST; @NSZ; @R2; @WR2; @RI; @RSTK; @RD; @RSH2; @ZRO_d_688; @ZRG_d_688; @ZRG_s_memcpy;
      @ZRG_s_memset]).
    pose proof (munch_refl [(bv_unsigned sp + -2224, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
    pose proof BL_ok as BL0. unfold BL in BL0.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2224) 2224) by (eapply rng_sub'; [exact RSTK| lia]).
    assert (LO' : (lo <= bv_unsigned sp - 2144)%Z) by lia.
    change (?P) with (sf_hide P) in R2;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO; change (?P) with (sf_hide P) in NSZ.
    change (?P) with (sf_hide P) in DST.
    pose proof ST as ST0. change (?P) with (sf_hide P) in ST. change (?P) with (sf_hide P) in WR2.
    carve_frame 64%nat ST0.
    destruct (stk_split segs _ lo (bv_unsigned sp + -2144) (bv_unsigned sp + -64) ST0 ltac:(lia)) as [ST0' STP]. clear ST0. rename ST0' into ST0.
    do 11 zstep.
    do 3 zstep. cbv beta. zsimp. zstep. if_cases K0; zify_cond K0. { exfalso. clear - K0. cbv in K0. lia. }
    eapply LB. eapply inv_of; eassumption.
  Qed.
End Proofs.

Lemma memset_i_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (junk : list byte) (RLO2 RHI2 : Z),
  mem_inv segs m ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2224)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_got_ric m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_mem m ->
  rw_cells segs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a0 + bv_unsigned a2 <= lo \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  app_blk (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a2) ->
  unpoisoned m (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a2) ->
  (bv_unsigned a2 <= 2^40)%Z ->
  (RLO2 <= bv_unsigned a0 /\ bv_unsigned a0 + bv_unsigned a2 <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z ->
  wr_at segs m (shad RLO2) (shad RHI2 - shad RLO2) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (bv_unsigned a0) (bv_unsigned a2) ->
  rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF segs RNG (memset_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za d_44 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memset c_328 d_336
  s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned
  d_520 s__ZN6__asan23IsInterceptorSuppressedEPKc c_552 c_648 d_688 s__ZN6__asan18ReportGenericErrorEmmmmbmjb s_memcpy
  s_memset s__ZN14__interception11real_memcpyE s__ZN6__asan28asan_flags_dont_use_directlyE
    s___asan_shadow_memory_dynamic_address s__ZN6__asanL11asan_initedE s__ZN11__sanitizer21common_flags_dont_useE
    c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip
  d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_284_m2s_rip d_808_rip d_288_m2s_rip d_156_miz_rip
  d_160_miz_rip ZCA ZOK ZNI ZRG_d_44 ZRG_d_336 ZRO_d_688 ZRG_d_688 ZRG_s_memcpy ZRG_s_memset
    ZRG_s__ZN14__interception11real_memcpyE ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE
  ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN6__asanL11asan_initedE
    ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_memset ZOK_memset ZCA_rip ZOK_rip ZB_rip ZIMG.
    ltac2:(PinC.pin_clear [@segs;
  @img_lo; @img_hi; @za; @d_44; @s__ZN6__asan10AsanInitedEv; @s___sanitizer_internal_memset; @c_328; @d_336;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; @s___asan_region_is_poisoned;
  @d_520; @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_552; @c_648; @d_688;
  @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @s_memcpy; @s_memset; @s__ZN14__interception11real_memcpyE;
    @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address; @s__ZN6__asanL11asan_initedE;
    @s__ZN11__sanitizer21common_flags_dont_useE;
  @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @d_808_rip; @d_288_m2s_rip; @d_156_miz_rip;
  @d_160_miz_rip; @ZCA; @ZOK; @ZNI; @ZRG_d_44; @ZRG_d_336; @ZRO_d_688; @ZRG_d_688; @ZRG_s_memcpy; @ZRG_s_memset;
  @ZRG_s__ZN14__interception11real_memcpyE; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asanL11asan_initedE;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_memset; @ZOK_memset; @ZCA_rip; @ZOK_rip;
  @ZB_rip; @ZIMG; @m; @RNG; @sp; @RSTK; @DST; @SEPD; @R2; @LO; @KLO; @NSZ]). zport_use. intros. eapply memset_i_body;
  eassumption. Qed.
End CANSEC1.
End ZPORT.

(** The contract [memset_c] of ___interceptor_memset over the family's symbol record [SY]: the walk with the record's
    fields, the image's extent 0x10000 .. img_top (from [IMG]; [NI]: nothing of the image above it) and the code
    facts at the record's addresses: [CODE] for the interceptor, [CODE_memset] for memset, [CODE_rip], [CODE_m2s],
    [CODE_miz] for __asan_region_is_poisoned and its two callees (MemToShadow's copy at PoisonShadow + 1276).  The walk
    reads the cells after asan_inited (replace_intrin_cached, kHighMemEnd, kMidMemBeg, kMidMemEnd) and real_memset
    (after real_memcpy) at offsets; the record's equation facts give them.  [d_<n>] are read-only data the code loads
    (no symbol). *)
Lemma ims_zimg {ZT : imgTopT} : (0 <= 0x10000 /\ 0x10000 + (img_top - 0x10000) <= 0x7fff8000)%Z.
Proof. exact img_top_box. Qed.

Theorem memset_c_w {rc : runConstT} (segs : list Segment) (SY : AsanS.t)
    (d_520 d_688 d_772 d_776 d_808 d_284 d_288 d_156 d_160 : Z)
    (CODE : code_ok segs (AsanS.s____interceptor_memset SY)
      (__interceptor_memset_items (AsanS.g__ZN6__asan21replace_intrin_cachedE SY)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x10) (AsanS.s__ZN14__interception11real_memsetE SY)
         (AsanS.s__ZN6__asan10AsanInitedEv SY) (AsanS.s___sanitizer_internal_memset SY)
         (AsanS.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv SY)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY)
         (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj SY)
         (AsanS.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE SY)
         (AsanS.s___asan_region_is_poisoned SY) d_520 (AsanS.s__ZN6__asan23IsInterceptorSuppressedEPKc SY)
         (AsanS.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv SY)
         (AsanS.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE SY) d_688
         (AsanS.s__ZN6__asan18ReportGenericErrorEmmmmbmjb SY)))
    (CODE_memset : code_ok segs (AsanS.s_memset SY) P3CodeAnd17More.MemsetSharedCode.memset_items)
    (CODE_rip : code_ok segs (AsanS.s___asan_region_is_poisoned SY)
      (P3CodeAnd17More.RipPSharedCode.__asan_region_is_poisoned_items (AsanS.g__ZN11__sanitizer21common_flags_dont_useE
        SY + 0x10)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x18)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x20)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x28)
         (AsanS.s__ZN6__asan12PoisonShadowEmmh SY + 1276) (AsanS.s__ZN11__sanitizer11mem_is_zeroEPKcm SY)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x8) d_772 d_776
         (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY) d_808))
    (CODE_m2s : code_ok segs (AsanS.s__ZN6__asan12PoisonShadowEmmh SY + 1276)
      (P3CodeAnd17More.M2sPSharedCode.m2s_items (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x10)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x18)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x20)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x28)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x8) d_284 d_288
         (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY)))
    (CODE_miz : code_ok segs (AsanS.s__ZN11__sanitizer11mem_is_zeroEPKcm SY)
      (P3CodeAnd17More.MizPSharedCode._ZN11__sanitizer11mem_is_zeroEPKcm_items d_156 d_160
         (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY)))
    (RO_d_688 : ro_bytes_b segs d_688 (cbytes (C8 (Z_to_bv 64 0xaaaaaaaaaaaaaaaa%Z))) = true)
    (RG_d_688 : (0x10000 <= d_688 /\ d_688 + 0x1000 <= (@img_top (AsanS.top SY)))%Z)
    (NI : forall s1 s2 : Z, ((@img_top (AsanS.top SY)) <= s1)%Z -> no_image segs s1 s2)
    (IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? (@img_top (AsanS.top SY) - 0x10000))%Z = true) :
  ___interceptor_memset_c.memset.memset_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  pose proof (AsanS.s__ZN6__asan11kHighMemEndE_rng SY) as RK.
  rewrite <- (AsanS.s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan11kHighMemEndE SY) in RK.
  rewrite <- (AsanS.s__ZN14__interception11real_memcpyE_eq_s__ZN14__interception11real_memsetE SY) in CODE.
  unfold ___interceptor_memset_c.memset.memset_c. rewrite EI.
  rewrite <- (AsanS.s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan10kMidMemBegE SY),
    <- (AsanS.s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan10kMidMemEndE SY),
    <- (AsanS.s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan11kHighMemEndE SY),
    <- (AsanS.s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan21replace_intrin_cachedE SY).
  rewrite <- (Z.add_0_r (AsanS.s____interceptor_memset SY)).
  exact (memset_i_spec segs 0x10000 (@img_top (AsanS.top SY)) (AsanS.s____interceptor_memset SY)
    (AsanS.g__ZN6__asan21replace_intrin_cachedE SY) (AsanS.s__ZN6__asan10AsanInitedEv SY)
    (AsanS.s___sanitizer_internal_memset SY) (AsanS.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv SY)
    (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY)
    (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj SY)
    (AsanS.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE SY)
    (AsanS.s___asan_region_is_poisoned SY) d_520 (AsanS.s__ZN6__asan23IsInterceptorSuppressedEPKc SY)
    (AsanS.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv SY)
    (AsanS.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE SY) d_688
    (AsanS.s__ZN6__asan18ReportGenericErrorEmmmmbmjb SY) (AsanS.s_memcpy SY) (AsanS.s_memset SY)
    (AsanS.s__ZN14__interception11real_memcpyE SY) (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY)
    (AsanS.s___asan_shadow_memory_dynamic_address SY) (AsanS.s__ZN6__asanL11asan_initedE SY)
    (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY) (AsanS.s__ZN6__asan12PoisonShadowEmmh SY + 1276)
    (AsanS.s__ZN11__sanitizer11mem_is_zeroEPKcm SY) d_772 d_776 (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY)
    d_284 d_808 d_288 d_156 d_160 (proj1 CODE) (proj2 CODE) NI (AsanS.g__ZN6__asan21replace_intrin_cachedE_rng SY)
    (AsanS.g__ZN11__sanitizer21common_flags_dont_useE_rng SY) RO_d_688 RG_d_688 (AsanS.s_memcpy_rng SY)
    (AsanS.s_memset_rng SY) (AsanS.s__ZN14__interception11real_memcpyE_rng SY)
    (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE_rng SY) (AsanS.s___asan_shadow_memory_dynamic_address_rng SY)
    (AsanS.s__ZN6__asanL11asan_initedE_rng SY) (AsanS.s__ZN11__sanitizer21common_flags_dont_useE_rng SY)
    (proj1 CODE_memset) (proj2 CODE_memset) (proj1 CODE_rip) (proj2 CODE_rip)
    (conj RK (conj (proj1 CODE_m2s) (conj (proj2 CODE_m2s) (conj (proj1 CODE_miz) (proj2 CODE_miz))))) ims_zimg).
Qed.
End ImsPShared.
