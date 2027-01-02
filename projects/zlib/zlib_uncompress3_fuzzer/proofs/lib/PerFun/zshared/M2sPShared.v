(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: m2s_spec of F_m2s.v restated for any image and code address (1 function stepped by
   the shared step from code hypotheses; 8 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_m2s.v (lines 15-63: its definitions,
   tactics and lemmas, m2s_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 21-23, 25, 27: rt_got,
   rt_shbase, rt_layout), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address written out (the image's address
   range as section variables img_lo and img_hi, with the fact ZIMG that the image lies below ASan's low shadow); lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise;
   Proof using lines that clear unused section variables on 1 section lemma. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/M2sPShared.v, SHA-256
   1ae5b675c93f58046aa7ff4402abac1747996f650997a299a06ea5362fb4fa4f; without its lists of instruction words, which have
   a file of their own; a name that holds an address says this target's symbol and offset; names of files that are
   joined now. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/M2sPShared.v,
   SHA-256 726bed488f7afb150fba58340432a1789d65ba192a8b269b11075428408476e9; with the module paths of this target. *)
(* M2sPShared.v (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypothesis
   holds; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymStepAndSymAcc
  SharedWalkSteps SymAmoAddAnd5More SymAmo.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require LB_WSlot_general.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymAmo SymAmoAddAnd5More.SymAmoAdd SymAmoAddAnd5More.SymStep1 SymStepAndSymAcc.SymAcc
    SymAmoAddAnd5More.SymStore.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P3CodeAnd17More.
Export P3CodeAnd17More.M2sPSharedCode.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Import LB_WSlot_general.F_m2s_b.
Section ZPORT.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable za : Z.
Variable d_284 : Z.
Variable d_288 : Z.
Variable c_312 : Z.
Variable s_got_p50 : Z.
Variable s__ZN6__asan28asan_flags_dont_use_directlyE : Z.
Variable s___asan_shadow_memory_dynamic_address : Z.
Variable s__ZN6__asan11kHighMemEndE : Z.
Variable s__ZN11__sanitizer21common_flags_dont_useE : Z.
Hypothesis ZCA : code_at segs za (fill za (m2s_items (s_got_p50 + 0x10) (s_got_p50 + 0x18) (s_got_p50 + 0x20) (s_got_p50
  + 0x28) (s_got_p50 + 0x8) d_284 d_288 c_312)).
Hypothesis ZOK : items_okb za 0 (m2s_items (s_got_p50 + 0x10) (s_got_p50 + 0x18) (s_got_p50 + 0x20) (s_got_p50 + 0x28)
  (s_got_p50 + 0x8) d_284 d_288 c_312) = true.
Hypothesis ZRG_s_got_p50 : (img_lo <= s_got_p50 /\ s_got_p50 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE : (img_lo <= s__ZN6__asan28asan_flags_dont_use_directlyE /\
  s__ZN6__asan28asan_flags_dont_use_directlyE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s___asan_shadow_memory_dynamic_address : (img_lo <= s___asan_shadow_memory_dynamic_address /\
  s___asan_shadow_memory_dynamic_address + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asan11kHighMemEndE : (img_lo <= s__ZN6__asan11kHighMemEndE /\ s__ZN6__asan11kHighMemEndE + 0x1000
  <= img_hi)%Z.
Hypothesis ZRG_s__ZN11__sanitizer21common_flags_dont_useE : (img_lo <= s__ZN11__sanitizer21common_flags_dont_useE /\
  s__ZN11__sanitizer21common_flags_dont_useE + 0x1000 <= img_hi)%Z.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, d_284, d_288, c_312, s_got_p50,
  s__ZN6__asan28asan_flags_dont_use_directlyE, s___asan_shadow_memory_dynamic_address,
  s__ZN6__asan11kHighMemEndE, s__ZN11__sanitizer21common_flags_dont_useE, ZCA, ZOK, ZRG_s_got_p50,
    ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE, ZRG_s___asan_shadow_memory_dynamic_address,
    ZRG_s__ZN6__asan11kHighMemEndE, ZRG_s__ZN11__sanitizer21common_flags_dont_useE, ZIMG) as ZU; clear ZU.
Local Ltac zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments m2s_items : simpl never.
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

Section CANSEC2. Context {rc : runConstT}.
Definition m2s_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t1 t2 t3 t4 t5 t6 : word) (a0 : word) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 a1 a2 a3 a4 a5 a6 a7,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (shad (bv_unsigned a0))) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom segs)
    /\ munch [] m m /\ wmono segs m m /\ mem_inv segs m.

Lemma m2s_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  mem_inv segs m ->
  rt_got m -> rt_shbase m -> rt_layout m ->
  ((bv_unsigned a0 + 1 <= KLOW) \/ (KHIGH <= bv_unsigned a0 /\ bv_unsigned a0 + 1 <= KEND))%Z ->
  rng RNG img_lo (img_hi - img_lo) ->
  evtF segs RNG (m2s_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t1 t2 t3 t4 t5 t6 a0 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za d_284 d_288 c_312 s_got_p50 s__ZN6__asan28asan_flags_dont_use_directlyE
  s___asan_shadow_memory_dynamic_address s__ZN6__asan11kHighMemEndE s__ZN11__sanitizer21common_flags_dont_useE ZCA ZOK
  ZRG_s_got_p50
  ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_s___asan_shadow_memory_dynamic_address
    ZRG_s__ZN6__asan11kHighMemEndE ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZIMG. ltac2:(PinC.pin_clear [@segs;
    @img_lo; @img_hi; @za; @d_284;
  @d_288; @c_312; @s_got_p50; @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address;
    @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer21common_flags_dont_useE; @ZCA; @ZOK; @ZRG_s_got_p50;
    @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
  @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZIMG]). zport_use.
  intros until m. intros MI GOT SHB LAY APP RI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl segs m) as WM.
  unfold KLOW, KHIGH, KEND in APP.
  do 5 zstep. fold_lits. zsimp. do 3 zstep.
  if_cases K; zify_cond K.
  -
    do 3 zstep. finish.
  - do 7 zstep. fold_lits. zsimp. zstep.
    if_cases K2; zify_cond K2. 2: { exfalso; lia. }
    do 6 zstep.
    if_cases K3; zify_cond K3. { exfalso; lia. }
    zstep.
    if_cases K4; zify_cond K4. { exfalso; lia. }
    do 3 zstep.
    finish.
Qed.
End CANSEC2.
End ZPORT.
