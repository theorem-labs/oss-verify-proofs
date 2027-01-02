(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: extenddftf2_spec of F_extenddftf2.v restated for any image and code address (1
   function stepped by the shared step from code hypotheses; no per-build address), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_extenddftf2.v (lines 17-94: its
   definitions, tactics and lemmas, extenddftf2_spec among them), at theorem-labs/oss-verify-proofs@07c9dc0b0c67;
   SFModel Required here, whose tactics it used through SFW1_lemmas before; its description comment names no ticket or
   script now; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires);
   tlia likewise; Proof using lines that clear unused section variables on 1 section lemma; closing theorem
   extenddftf2_c_w (the contract over the family's symbol record); Local copies of the Tactic Notations model_reg and
   name_reg, made Local in StepF. *)
(* Modified by Theorem Labs, 2026-12: 18 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the local redefinitions of flia and blia run flia_fast and blia_fast directly,
   without gdisp, as these do more than lia. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; comments that gave a merged file's
   path give its new place; lines that got too long are broken; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/ExtendShared.v, SHA-256
   ae737b7a77b20850e9f2f8c756078244bedb7f7a573a4c3c063f402b7dbf1c65; without its lists of instruction words, which have
   a file of their own; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: one theorem that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/ExtendShared.v,
   SHA-256 86bf191433100e164ea3d17370c9776ea35667bd88d57b78b7989d18b0e60b3f; with the module paths of this target. *)
(* ExtendShared.v: from AsanW/AsanStatementsAndOutput.v (module F_extenddftf2), the same proofs for any image [segs] and
   base address [a] where the code hypothesis holds; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SFModel_generalAndF_memset_general.
Import SFModel_generalAndF_memset_general.SFModel_general.SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
Import SFW1_lemmasAnd2More.SF_buildtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymStepAndSymAcc
  SharedWalkSteps SymAmoAddAnd5More.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymStepAndSymAcc.SymAcc SymAmoAddAnd5More.SymStore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require __extenddftf2_c.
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
Local Ltac zs_idioms ::= zs_idioms_sf.
Local Ltac zs_idioms_in H ::= zs_idioms_sf_in H.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zs_wrap_in e H ::= zs_wrap_land_in e H.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P9CodeAnd13More.
Export P9CodeAnd13More.ExtendSharedCode.
Local Tactic Notation "name_reg" constr(n) ident(X) := StepFAndExecF.StepF.name_reg_tn_StepF n X.
Local Tactic Notation "model_reg" constr(n) ident(X) constr(mexpr) :=
  StepFAndExecF.StepF.model_reg_tn_StepF n X mexpr.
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
Variable a : Z.
Hypothesis CA : code_at segs a (fill a __extenddftf2_items).
Hypothesis OK : items_okb a 0 __extenddftf2_items = true.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, a, CA, OK) as ZU; clear ZU.
Local Ltac zstep ::= pcnorm; sstep8 CA OK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr CA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __extenddftf2_items : simpl never.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac flia ::= flia_fast.
Local Ltac blia ::= blia_fast.
Local Ltac zsimp ::= zsimp_fast.
Local Ltac sf_finish ::=
  apply evtF_done;
  lazymatch goal with |- ?P ?ms => try unfold P end; hnf;
  rewrite ?lo64_mk128, ?hi64_mk128 by zrange;
  repeat (lazymatch goal with |- ex _ => eexists end);
  split; [ ms_eq | repeat match goal with |- _ /\ _ => split end; try assumption ].

Section CANSEC1. Context {rc : runConstT}.
Definition extenddftf2_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (R : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 R)) (Z_to_bv 64 (hi64 R)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [] m m' /\ wmono segs m m' /\ mem_inv segs m'.

End CANSEC1.
Local Ltac extend_tail shM64 :=
  zstep; zstep; rewrite (srai63_word shM64) by lia; decide_tests_b;
  do 11 zstep.

Section CANSEC2. Context {rc : runConstT}.
Lemma extenddftf2_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  mem_inv segs m ->
  evtF segs RNG (extenddftf2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (f128_of_d (bv_unsigned (reg_get F 10))) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (a + 0x0)) fc None m (seg_rom segs)).
Proof using segs a CA OK. ltac2:(PinC.pin_clear [@segs; @a; @CA; @OK]). zport_use.
  intros until m. intros MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl segs m) as WM.
  unfold f128_of_d.
  cbv beta delta [add64 sub64 shl64 not64 is_neg64 sra63 lo64 hi64 wrap64 b2z ONES64 IMPLICIT_HI INF_HI]. zb_fold_lits.
  zstep. remember (reg_get F 10) as dw eqn:Edw.
  assert (Rdw : (0 <= bv_unsigned dw < 2^64)%Z) by apply (zr_word dw).
  rewrite (land_W64_small (bv_unsigned dw)) by lia.
  do 4 zstep. name_reg 12%Z aExp. name_reg 10%Z aSig.
  zstep. if_cases K0; zify_cond K0; decide_tests_b.
  -
    zstep. if_cases K2; zify_cond K2; decide_tests_b.
    + do 6 zstep. sf_finish.
    +
      zstep. model_reg 12%Z half (Z.shiftr aSig 1).
      do 5 zstep. model_reg 17%Z x1 (Z.lor aSig half).
      do 6 zstep. model_reg 17%Z x2 (Z.lor x1 (Z.shiftr x1 2)).
      do 10 zstep. model_reg 17%Z x3 (Z.lor x2 (Z.shiftr x2 4)).
      do 2 zstep. model_reg 17%Z x4 (Z.lor x3 (Z.shiftr x3 8)).
      do 2 zstep. model_reg 17%Z x5 (Z.lor x4 (Z.shiftr x4 16)).
      do 2 zstep. model_reg 17%Z x6 (Z.lor x5 (Z.shiftr x5 32)).
      zstep. model_reg 17%Z y (Z.lxor x6 W64).
      do 3 zstep. model_reg 13%Z c1 (Z.land (y - Z.land (Z.shiftr y 1) 6148914691236517205) W64).
      do 4 zstep. model_reg 13%Z c2 (Z.land (Z.land c1 3689348814741910323 + Z.land (Z.shiftr c1 2) 3689348814741910323) W64).
      do 4 zstep. model_reg 13%Z c3 (Z.land (Z.land (c2 + Z.shiftr c2 4) W64) 1085102592571150095).
      do 2 zstep. model_reg 13%Z c4 (Z.shiftr (Z.land (c3 * 72340172838076673) W64) 56).
      replace (Z_to_bv 64 c4) with (Z_to_bv 64 (clz64_mirror aSig)) by (f_equal; model_eval; reflexivity).
      name_as_by clz (clz64_mirror aSig) (apply clz64_mirror_range).
      zstep. zstep. model_reg 16%Z shM64 (Z.land (clz - 15) W64).
      zstep. model_reg 15%Z sh (Z.land (clz + 49) W64).
      zstep. if_cases K3; zify_cond K3; decide_tests_b.
      *
        zstep. zstep. rewrite Z_to_bv_swrap32. rewrite (sext32_land64 (14 - clz)).
        name_as_by t14 (sext32 (14 - clz)) (apply sext32_range).
        zstep. name_as_by hi0 (Z.shiftr half (Z.land t14 63))
          (change (inr64 (Z.shiftr half (Z.land t14 63))); apply zr_shiftr; [zrange | apply Z.land_nonneg; right; lia]).
        extend_tail shM64. sf_finish.
      *
        zstep. zstep.
        extend_tail shM64. sf_finish.
  -
    zstep. zstep. if_cases K1; zify_cond K1; decide_tests_b.
    + do 11 zstep. sf_finish.
    + do 10 zstep. sf_finish.
Qed.
End CANSEC2.
End ZPORT.

