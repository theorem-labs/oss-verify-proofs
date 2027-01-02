(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_declen.v, SHA-256
   cbb73c8a075d495c61e1d84633ea7a4cf1bb97ff1bd151780c202e51912cc810 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_head.v, SHA-256
   a199614296c9dce6964883e85660af30a33f3dabe3471abfbe9657e51231cab5 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/ItA_here.v, SHA-256
   462971c58beb034aec84610d09af268a99ea03882f0a8773ec91f34554c997d8 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/ItA_count.v, SHA-256
   4850869ad1a531fcfd50adcc0b7b711b38ebc292a5c6ce6959e3314237e4f9e9 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/ItA_switch.v, SHA-256
   8053519efb61d271b727e533a0c329e30e58182352bb5ba4d7466a3ecab6e2b5 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/ItA_max.v, SHA-256
   a07f8eff8ecfa15ed2672989bf519b6a75ce4678bb4298d59b68745fa382f476 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/ItA_min.v, SHA-256
   5ddee3f203cc9689f0c08f923756641a0da6902824520989adf011230f558b47 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/ItA_offs.v, SHA-256
   d9698b7247c943c5e19da99a0f101034b38342760c1416d8a22555d5339b3f04 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/ItA_sort.v, SHA-256
   1fcf1d4ff2f597b7d5ede5905129522396cbe861a0dd4e1df9a9dfb336ba7b12; 9 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; comments added
   or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/ItA_minAnd8More.v, SHA-256
   5f81bdeace508630dec7ef55fa98f474c23c369f33a74314a75470387d53a93b; 3 modules of that file joined in this one; repeated
   notations left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/ItA_hereAnd2More.v, SHA-256
   bdfcba978c17b25ce2e73de18ded7baff1dc1c10ee745654039b17c565bd9106; with the module paths and addresses of this target.
   *)
(* 3 modules, each named after the file that it was; other files name them ItA_hereAnd2More.<module>: ItA_here,
   ItA_switch, ItA_offs. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More
  MachineStepsAndNumberGoals LiaTuning ZifyLit Tac MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees ItCovMathAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More U2AKit ItAKit ItAPureAndItBridgeA It_baseAndIt_ldefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module ItA_here.
(* inflate_state arrays at their 1.4 offsets (lens 168, work 808, codes 1384, sane 7160; 1.3.1: 152, 792, 1368, 7144) *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  ItCovMathAnd3More.ItableModel.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit ItAKit ItAPureAndItBridgeA.ItAPure It_baseAndIt_ldefs.ItA_base
  It_baseAndIt_ldefs.ItA_ldefs.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP SPA S F PB top : Z) (m1 : amem).
  Variables (ty : codetype) (lf wf cf : Z -> Z) (lo codes nx bits : Z).
  Hypothesis CX : itb_ctx RNG SP SPA S F PB top m1.
  Hypothesis C : itc ty lf lo codes nx bits cf wf.

  Notation LP := (S + 168 + 2 * lo).
  Notation mx := (mxA lf lo codes).
  Notation rt := (rootA lf lo codes bits).
  Notation work1Ar := (work1A lf lo codes wf).
  Notation w1 := (arr_get (work1A lf lo codes wf)).
  Notation X := (itm_ctx ty (lensA lf) lo nx rt mx).
  Notation MST := (mst SP SPA S F PB LP gp tp FR fc rt mx).
  Notation MINV := (fun m st => minv SPA S F PB m1 m ty rt nx bits lf w1 st).

  Definition tr_opw (st : ItSt) : Z :=
    let w := tr_w st in
    if w + 1 <? it_match ty then 0
    else if it_match ty <=? w then it_extra ty (t_work st) (w - it_match ty) else 96.
  Lemma tr_op_opw : forall st, tr_op X st = (if (tr_w st + 1 <? it_match ty) then 0 else if (it_match ty <=? tr_w st) then wrap8 (tr_opw st) else 96).
  Proof.
    intros st. unfold tr_op, tr_ov, tr_opw. cbn [x_ty itm_ctx]. cbv zeta.
    destruct (tr_w st + 1 <? it_match ty); [reflexivity|]. destruct (it_match ty <=? tr_w st); reflexivity.
  Qed.

  Lemma tr_op_wrap8 : forall st, tr_op X st = wrap8 (tr_opw st).
  Proof.
    intros st. rewrite tr_op_opw. unfold tr_opw. cbv zeta.
    destruct (tr_w st + 1 <? it_match ty); [reflexivity|]. destruct (it_match ty <=? tr_w st); reflexivity.
  Qed.

  Definition here_post (st : ItSt) (m : amem) (x16 x17 x25 x29 : word) : machine_state -> Prop :=
    fun ms' => exists (q6 q7 q10 q11 q16 q17 : word),
      ms' = MST st (Z_to_bv 64 (tr_opw st)) q6 q7 q10 q11 q16 q17 x25 (Z_to_bv 64 (tr_val X st)) x29 0x9630c m.

  Lemma work1_range : forall j, 0 <= j < 288 -> 0 <= w1 j < 65536.
  Proof.
    intros j Hj. pose proof C as C'. open_itc C'. unfold work1A. rewrite itm_work_eq.
    apply (sort_k_work_range (lensA lf) lo codes (offsA lf lo codes) (workA wf) 288); [|exact Hj].
    intros i Hi. rewrite workA_get. apply Hwf. exact Hi.
  Qed.

  Lemma it_here : forall (st : ItSt) (m : amem) (v0 v96 v104 v112 : word) (of : Z -> Z)
      (x1 x6 x7 x10 x11 x16 x17 x25 x28 : word),
    MINV m st v0 v96 v104 v112 of -> spure work1Ar rt nx st ->
    0 <= t_sym st < 288 -> 0 <= tr_w st < 65536 ->
    (it_match ty <= tr_w st -> tr_w st - it_match ty < NE ty) ->
    (* 1.4's CODES base / extra are NULL, so here's extra / base arm must be unreachable for CODES: the caller passes w
       < 20 (ItA_safe20, from codes <= 19) *)
    (ty = CODES -> tr_w st < 20) ->
    (* 1.4 keeps match in t4 across here (bgeu a0,t4; 1.3.1 loaded it from frame slot 72) *)
    evtF asegs RNG (here_post st m x16 x17 x25 (Z_to_bv 64 (it_match ty)))
      (MST st x1 x6 x7 x10 x11 x16 x17 x25 x28 (Z_to_bv 64 (it_match ty)) 0x96280 m).
  Proof using All.
    intros until x28. intros INV HU Hsym Hw Hwm Hw20. open_ctx CX. unfold minv in INV. open_inv INV. open_spure HU. unfold mst, bst.
    pose proof C as C'. open_itc C'.
    assert (MT : 0 <= it_match ty <= 257) by (clear; destruct ty; cbn; lia).
    unfold tr_w in Hw, Hwm, Hw20. rewrite WK in Hw, Hwm, Hw20. box Hwm. box Hw20. clear HtyC HtyD LOWR DROPR.
    zs. zs. setreg 10 (Z_to_bv 64 (2 * t_sym st)) ltac:(rewrite zext32_x2 by lia; reflexivity).
    zs. do 4 zs.
    pose proof (f16arr_read asegs m (S + 808) 288 _ (t_sym st) _ WORK ltac:(lia) eq_refl) as RD.
    zs. rewrite (zx16_small (w1 (t_sym st))) by lia. clear RD.
    zs. zs. zbr0 K1. (* 1.4 compares with t4 directly: one load fewer than 1.3.1's ld a1,72(s1) *)
    -
      zs. zbr0 K2.
      +
        unbox Hwm. specialize (Hwm ltac:(lia)).
        zs. setreg 11 (Z_to_bv 64 (w1 (t_sym st) - it_match ty)) ltac:(rewrite swrap32_small by lia; f_equal; lia).
        zs. zs. setreg 10 (Z_to_bv 64 (2 * (w1 (t_sym st) - it_match ty))) ltac:(rewrite zext32_x2 by lia; reflexivity).
        zs. zs.
        pose proof (it_tabsh_mu _ m1 m SHT MU DJT) as (TSH1 & TSH2 & TSH3 & TSH4).
        destruct (ty_cases ty S) as [(ET & ECT & EM & EEX & EBS & ENE & EL & ED) | [(ET & ECT & EM & EEX & EBS & ENE & EL & ED) | (ET & ECT & EM & EEX & EBS & ENE & EL & ED)]];
          rewrite ?EEX, ?EBS, ?EM in *; rewrite ENE in Hwm.
        * (* CODES. 1.4 stores NULL base / extra, and this arm (w >= 20) is unreachable:
             the caller's bound gives w < 20 (1.3.1 read work[w - 20] here) *)
          unbox Hw20. specialize (Hw20 ET). exfalso. lia.
        *
          pose proof (lext_range (w1 (t_sym st) - 257) ltac:(lia)) as XR. pose proof (lbase_range (w1 (t_sym st) - 257) ltac:(lia)) as BR.
          destruct (tab62_check m 149312 2147469544 (w1 (t_sym st) - 257) TSH2 eq_refl ltac:(lia) eq_refl ltac:(lia)) as (b1 & RD1 & CK1).
          zs. zs. zs. rewrite sxb_sval. clear RD1.
          ck_branchJ 5 0x962e4 CK1. (* the slow path reuses t0 at 1.4 (1.3.1: a7) *)
          zs. zs. setreg 11 (Z_to_bv 64 (2 * (w1 (t_sym st) - 257))) ltac:(rewrite Z.mod_small by lia; rewrite shl1_2x; reflexivity).
          zs. zs.
          destruct (tab62_check m 149216 2147469532 (w1 (t_sym st) - 257) TSH1 eq_refl ltac:(lia) eq_refl ltac:(lia)) as (b2 & RD2 & CK2).
          zs. zs. zs. rewrite sxb_sval. clear RD2.
          pose proof (lext_read m (w1 (t_sym st) - 257) _ MI ltac:(lia) eq_refl) as RDX.
          zs. rewrite (zx16_small (arr_get lext_a (w1 (t_sym st) - 257))) by lia. clear RDX.
          ck_branchJ 10 0x96308 CK2.
          pose proof (lbase_read m (w1 (t_sym st) - 257) _ MI ltac:(lia) eq_refl) as RDB.
          zs. rewrite (zx16_small (arr_get lbase_a (w1 (t_sym st) - 257))) by lia. clear RDB.
          apply evtF_done. unfold here_post. do 6 eexists.
          unfold tr_opw, tr_val, tr_ov, tr_w. cbn [x_ty itm_ctx]. cbv zeta. rewrite WK, ET. cbn [it_match it_extra it_base].
          destruct (Z.ltb_spec (w1 (t_sym st) + 1) 257); [lia|].
          destruct (Z.leb_spec 257 (w1 (t_sym st))); [|lia]. cbn [snd]. reflexivity.
        *
          pose proof (dext_range (w1 (t_sym st) - 0) ltac:(lia)) as XR. pose proof (dbase_range (w1 (t_sym st) - 0) ltac:(lia)) as BR.
          pose proof (tab64_check m 149504 2147469568 (w1 (t_sym st) - 0) TSH4 eq_refl ltac:(lia) eq_refl ltac:(lia)) as RD1.
          zs. zs. zs. zs. clear RD1.
          zs. zs. setreg 11 (Z_to_bv 64 (2 * (w1 (t_sym st) - 0))) ltac:(rewrite Z.mod_small by lia; rewrite shl1_2x; reflexivity).
          zs. zs.
          pose proof (tab64_check m 149408 2147469556 (w1 (t_sym st) - 0) TSH3 eq_refl ltac:(lia) eq_refl ltac:(lia)) as RD2.
          zs. zs. zs. clear RD2.
          pose proof (dext_read m (w1 (t_sym st) - 0) _ MI ltac:(lia) eq_refl) as RDX.
          zs. rewrite (zx16_small (arr_get dext_a (w1 (t_sym st) - 0))) by lia. clear RDX.
          zs.
          pose proof (dbase_read m (w1 (t_sym st) - 0) _ MI ltac:(lia) eq_refl) as RDB.
          zs. rewrite (zx16_small (arr_get dbase_a (w1 (t_sym st) - 0))) by lia. clear RDB.
          apply evtF_done. unfold here_post. do 6 eexists.
          unfold tr_opw, tr_val, tr_ov, tr_w. cbn [x_ty itm_ctx]. cbv zeta. rewrite WK, ET. cbn [it_match it_extra it_base].
          destruct (Z.ltb_spec (w1 (t_sym st) + 1) 0); [lia|].
          destruct (Z.leb_spec 0 (w1 (t_sym st))); [|lia]. cbn [snd]. reflexivity.
      +
        zs. zs. zs.
        apply evtF_done. unfold here_post. do 6 eexists.
        unfold tr_opw, tr_val, tr_ov, tr_w. cbn [x_ty itm_ctx]. cbv zeta. rewrite WK.
        destruct (Z.ltb_spec (w1 (t_sym st) + 1) (it_match ty)); [lia|].
        destruct (Z.leb_spec (it_match ty) (w1 (t_sym st))); [lia|]. cbn [snd]. reflexivity.
    -
      zs. zs.
      apply evtF_done. unfold here_post. do 6 eexists.
      unfold tr_opw, tr_val, tr_ov, tr_w. cbn [x_ty itm_ctx]. cbv zeta. rewrite WK.
      destruct (Z.ltb_spec (w1 (t_sym st) + 1) (it_match ty)); [|lia]. cbn [snd]. reflexivity.
  Qed.
End P.
End CANSEC1.
End ItA_here.

Module ItA_switch.
(* inflate_state arrays at their 1.4 offsets (lens 168, work 808, codes 1384, sane 7160; 1.3.1: 152, 792, 1368, 7144) *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  ItCovMathAnd3More.ItableModel.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit ItAKit ItAPureAndItBridgeA.ItAPure It_baseAndIt_ldefs.ItA_base
  It_baseAndIt_ldefs.ItA_ldefs.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP SPA S F PB top : Z) (m1 : amem).
  Variables (ty : codetype) (lf wf cf : Z -> Z) (lo codes nx bits : Z).
  Hypothesis CX : itb_ctx RNG SP SPA S F PB top m1.
  Hypothesis C : itc ty lf lo codes nx bits cf wf.

  Notation LP := (S + 168 + 2 * lo).
  Notation ST := (bst SP SPA S F PB LP gp tp FR fc).
  Notation cntAr := (cntA lf lo codes).
  Notation cA := (arr_get (cntA lf lo codes)).
  Notation mx := (mxA lf lo codes).
  Notation mn := (mnA lf lo codes).
  Notation rt := (rootA lf lo codes bits).
  Notation w1 := (arr_get (work1A lf lo codes wf)).
  Notation SHPB := (Z_to_bv 64 (Z.shiftr PB 3 + 2147450880)).
  Notation MST := (mst SP SPA S F PB LP gp tp FR fc rt mx).
  Notation MINV := (fun m st => minv SPA S F PB m1 m ty rt nx bits lf w1 st).

  (* zlib 1.4's switch(type) / table init. 1.4 checks root > 9 before it stores anything, stores null base / extra for
     CODES, sets match in t4 (stored to frame slot 72 by init), keeps the constant 1 in s9 (1.3.1: t3), and enters the
     loop head with match still in t4. *)
  Definition head_post (st : ItSt) (v0 v96 v104 v112 : word) (of : Z -> Z) : machine_state -> Prop :=
    fun ms' => exists (m : amem) (q1 q6 q7 q10 q11 q16 q17 q25 q28 : word),
      ms' = MST st q1 q6 q7 q10 q11 q16 q17 q25 q28 (Z_to_bv 64 (it_match ty)) 0x96280 m /\ MINV m st v0 v96 v104 v112 of.

  Lemma it_reenter : forall (st : ItSt) (m : amem) (v0 v64 v80 v96 v104 v112 : word) (of : Z -> Z)
      (x1 x10 x11 x16 x17 x28 : word),
    1 <= t_curr st <= 15 -> (t_low st = 4294967295 \/ 0 <= t_low st < 32768) ->
    itb_inv SPA S F PB m1 m v0 (Z_to_bv 64 (isD ty)) (Z_to_bv 64 (isL ty)) (Z_to_bv 64 (Z.shiftr (S + 160) 3 + 2147450880))
            (Z_to_bv 64 (t_used st)) (Z_to_bv 64 (EXA ty S)) (Z_to_bv 64 (BSA ty S)) (Z_to_bv 64 (2 ^ rt - 1))
            v64 (Z_to_bv 64 (it_match ty)) v80 (Z_to_bv 64 (S + 160))
            v96 v104 v112 (arr_get (t_count st)) of lf w1 (arr_get (t_tbl st))
            (Z_to_bv 64 (S + 1384 + 4 * nx)) (Z_to_bv 64 bits) ->
    evtF asegs RNG (head_post st v0 v96 v104 v112 of)
      (MST st x1 (Z_to_bv 64 (t_curr st)) (Z_to_bv 64 (lowS (t_low st))) x10 x11 x16 x17 (Z_to_bv 64 1) x28 (Z_to_bv 64 (it_match ty)) 0x96270 m).
  Proof using All.
    intros until x28. intros HC HL INV. open_ctx CX. open_inv INV. unfold mst, bst.
    pose proof (pow2_le15 (t_curr st) ltac:(lia)) as PC.
    zs. setreg 10 (Z_to_bv 64 (2 ^ t_curr st)) ltac:(rewrite sllw_1 by lia; reflexivity).
    zs. zs. rewrite (sextw_lowS (t_low st) HL).
    zs.
    apply evtF_done. unfold head_post. eexists. do 9 eexists. split; [reflexivity|]. unfold minv. close_inv.
  Qed.

  Notation st0 := (itm_st0 mn nx rt cntAr (tblA cf) (work1A lf lo codes wf)).

  Lemma it_init : forall (m : amem) (v0 v24 v32 v56 v64 v72 v80 v96 v104 v112 : word) (of : Z -> Z)
      (x1 x5 x6 x7 x10 x16 x17 x24 x25 x28 x29 x30 x31 : word),
    1 <= mx ->
    itb_inv SPA S F PB m1 m v0 (Z_to_bv 64 (isD ty)) (Z_to_bv 64 (isL ty)) v24 v32 (Z_to_bv 64 (EXA ty S)) (Z_to_bv 64 (BSA ty S)) v56
            v64 v72 v80 (Z_to_bv 64 (S + 160))
            v96 v104 v112 cA of lf w1 cf (Z_to_bv 64 (S + 1384 + 4 * nx)) (Z_to_bv 64 bits) ->
    (* match in t4, stated as an equation so a caller with a literal match (after its ty case split) can supply it *)
    x29 = Z_to_bv 64 (it_match ty) ->
    evtF asegs RNG (head_post st0 v0 v96 v104 v112 of)
      (ST x1 x5 x6 x7 x10 (Z_to_bv 64 (S + 160)) SHPB (Z_to_bv 64 rt) (Z_to_bv 64 mx) (Z_to_bv 64 mn) x16 x17 x24 x25 x28
          x29 x30 x31 0x9622c m).
  Proof using All.
    intros until x31. intros Hmx INV HM. subst x29. open_ctx CX. open_inv INV. unfold bst.
    pose proof C as C'. open_itc C'.
    pose proof (rt_facts lf lo codes bits Hmx) as (RT & RT2 & RT3).
    pose proof (pow2_le15 rt ltac:(lia)) as PRT.
    zs. zs. zs. zs. zs.     (* srl / add / sd 24 / lbu / bnez: the table-pointer shadow *)
    zs. zs. zs. zs.         (* sym, drop, huff, the constant 1 *)
    zs.                     (* next = *table *)
    zs. setreg 10 (Z_to_bv 64 (2 ^ rt)) ltac:(rewrite sllw_1 by lia; reflexivity).
    zs. zs. setreg 10 (Z_to_bv 64 (2 ^ rt - 1)) ltac:(rewrite swrap32_small by lia; f_equal; lia).
    zs. zs. zs. zs.         (* sd 56 / curr / low / sd t4,72 *)
    apply (fun H => f32arr_ext asegs _ _ _ _ (arr_get (tblA cf)) H (fun j _ => eq_sym (tblA_get cf j))) in CDS.
    eapply (it_reenter st0); cbn [t_curr t_low t_used t_count t_tbl itm_st0].
    - lia.
    - left. reflexivity.
    - rewrite itm_used_pow2 by lia. unfold itb_inv, itb_W, frm15. do 10 (split; [eassumption|]). eassumption.
  Qed.

  Definition switch_post (v0 v96 v104 v112 : word) (of : Z -> Z) : machine_state -> Prop :=
    fun ms' => (head_post st0 v0 v96 v104 v112 of ms' /\ it_not_enough ty (itm_used rt) = false)
      \/ (ret_pre SP SPA S F PB LP gp tp FR fc m1 1 lf w1 cf (Z_to_bv 64 (S + 1384 + 4 * nx)) (Z_to_bv 64 bits) ms'
          /\ it_not_enough ty (itm_used rt) = true).

  Lemma it_switch : forall (m : amem) (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v96 v104 v112 : word) (of : Z -> Z)
      (x1 x5 x6 x7 x10 x11 x16 x17 x25 x28 x29 x30 x31 : word),
    1 <= mx ->
    itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 (Z_to_bv 64 (S + 160))
            v96 v104 v112 cA of lf w1 cf (Z_to_bv 64 (S + 1384 + 4 * nx)) (Z_to_bv 64 bits) ->
    evtF asegs RNG (switch_post v0 v96 v104 v112 of)
      (ST x1 x5 x6 x7 x10 x11 SHPB (Z_to_bv 64 rt) (Z_to_bv 64 mx) (Z_to_bv 64 mn) x16 x17 (Z_to_bv 64 (cty ty)) x25 x28 x29 x30 x31 0x96178 m).
  Proof using All.
    intros until x31. intros Hmx INV. pose proof INV as INV0. open_ctx CX. open_inv INV. unfold bst.
    pose proof (rt_facts lf lo codes bits Hmx) as (RT & RT2 & RT3).
    pose proof (ne_pow ty rt RT) as NEP.
    destruct (ty_cases ty S) as [(ET & ECT & EM & EEX & EBS & ENE & EL & ED) | [(ET & ECT & EM & EEX & EBS & ENE & EL & ED) | (ET & ECT & EM & EEX & EBS & ENE & EL & ED)]];
      rewrite ECT.
    - (* CODES *)
      zrunb [0x9622c].
      eapply evtF_mono; [eapply (it_init _ v0); [exact Hmx| | rewrite EM; reflexivity] | intros ms' HP; left; split; [exact HP | rewrite NEP, ET; first [reflexivity | destruct (Z.leb_spec rt 9); [reflexivity | lia]]]].
      rewrite ?ED, ?EL, ?EBS, ?EEX, ?EM. unfold itb_inv, itb_W, frm15. do 10 (split; [eassumption|]). eassumption.
    - (* LENS: root > 9 returns 1 before any store *)
      zrunb [0x961ac]. zs. zbr0 K9.
      + apply evtF_done. right. split; [| rewrite NEP, ET; destruct (Z.leb_spec rt 9); [lia | reflexivity]].
        unfold ret_pre. exists m. do 17 eexists. do 15 eexists. exists cA, of. split; [reflexivity | exact INV0].
      + zrunb [0x9622c].
        eapply evtF_mono; [eapply (it_init _ v0); [exact Hmx| | rewrite EM; reflexivity] | intros ms' HP; left; split; [exact HP | rewrite NEP, ET; first [reflexivity | destruct (Z.leb_spec rt 9); [reflexivity | lia]]]].
        rewrite ?ED, ?EL, ?EBS, ?EEX, ?EM. unfold itb_inv, itb_W, frm15. do 10 (split; [eassumption|]). eassumption.
    - (* DISTS: root > 9 returns 1 before any store *)
      zrunb [0x961e4]. zs. zbr0 K9.
      + apply evtF_done. right. split; [| rewrite NEP, ET; destruct (Z.leb_spec rt 9); [lia | reflexivity]].
        unfold ret_pre. exists m. do 17 eexists. do 15 eexists. exists cA, of. split; [reflexivity | exact INV0].
      + zrunb [0x9622c].
        eapply evtF_mono; [eapply (it_init _ v0); [exact Hmx| | rewrite EM; reflexivity] | intros ms' HP; left; split; [exact HP | rewrite NEP, ET; first [reflexivity | destruct (Z.leb_spec rt 9); [reflexivity | lia]]]].
        rewrite ?ED, ?EL, ?EBS, ?EEX, ?EM. unfold itb_inv, itb_W, frm15. do 10 (split; [eassumption|]). eassumption.
  Qed.
End P.
End CANSEC1.
End ItA_switch.

Module ItA_offs.
(* inflate_state arrays at their 1.4 offsets (lens 168, work 808, codes 1384, sane 7160; 1.3.1: 152, 792, 1368, 7144) *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  ItCovMathAnd3More.ItableModel.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit ItAKit ItAPureAndItBridgeA.ItAPure It_baseAndIt_ldefs.ItA_base.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP SPA S F PB top : Z) (m1 : amem).
  Variables (lf wf cf : Z -> Z) (lo codes : Z).
  Hypothesis CX : itb_ctx RNG SP SPA S F PB top m1.
  Hypothesis Hcodes : 0 <= codes <= 288.

  Notation LP := (S + 168 + 2 * lo).
  Notation ST := (bst SP SPA S F PB LP gp tp FR fc).
  Notation cntAr := (cntA lf lo codes).
  Notation cA := (arr_get (cntA lf lo codes)).
  Notation O k := (OZ (cntA lf lo codes) k).

  Lemma cA_range3 : forall j, 0 <= cA j <= codes.
  Proof. intros j. rewrite cntA_eq. apply cntK_le; lia. Qed.

  Definition offs_post (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 : word) (next bitsw : word)
      (x1 x5 x6 x7 x12 x13 x14 x15 x17 x24 x25 x28 x29 x30 x31 : word) : machine_state -> Prop :=
    fun ms' => exists (m : amem) (q10 q11 : word) (of : Z -> Z),
      ms' = ST x1 x5 x6 x7 q10 q11 x12 x13 x14 x15 (Z_to_bv 64 (F + 96)) x17 x24 x25 x28 x29 x30 x31 0x960c0 m
      /\ itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 cA of lf wf cf next bitsw
      /\ (forall k, 1 <= k <= 15 -> of k = arr_get (offsA lf lo codes) k).

  Lemma it_offs : forall (m : amem)
      (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 : word) (offs : Z -> Z) (next bitsw : word)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x25 x28 x29 x30 x31 : word),
    itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 cA offs lf wf cf next bitsw ->
    evtF asegs RNG (offs_post v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 next bitsw
                              x1 x5 x6 x7 x12 x13 x14 x15 x17 x24 x25 x28 x29 x30 x31)
      (ST x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x25 x28 x29 x30 x31 0x96014 m).
  Proof using All.
    intros until x31. intros INV. open_ctx CX. open_inv INV. unfold bst.
    pose proof (f16arr_to_cells asegs m (F + 32) 16 _ CNT) as CC.
    cbv [fws map seq Z.of_nat Pos.of_succ_nat Pos.succ] in CC.
    pose proof (f16arr_to_cells asegs m (F + 96) 16 _ OFFS) as OC.
    cbv [fws map seq Z.of_nat Pos.of_succ_nat Pos.succ] in OC.
    clear CNT OFFS.
    assert (HRa : forall j, 0 <= cA j <= codes) by apply cA_range3.
    assert (OR : forall k, 1 <= k <= 15 -> 0 <= O k <= 14 * 288).
    { intros k Hk. pose proof (OZ_range cntAr 288 k ltac:(lia) ltac:(intros j; pose proof (HRa j); lia) ltac:(lia)). lia. }
    pose proof (HRa 1) as HR1. pose proof (OR 2 ltac:(lia)) as OR2.
    pose proof (HRa 2) as HR2. pose proof (OR 3 ltac:(lia)) as OR3.
    pose proof (HRa 3) as HR3. pose proof (OR 4 ltac:(lia)) as OR4.
    pose proof (HRa 4) as HR4. pose proof (OR 5 ltac:(lia)) as OR5.
    pose proof (HRa 5) as HR5. pose proof (OR 6 ltac:(lia)) as OR6.
    pose proof (HRa 6) as HR6. pose proof (OR 7 ltac:(lia)) as OR7.
    pose proof (HRa 7) as HR7. pose proof (OR 8 ltac:(lia)) as OR8.
    pose proof (HRa 8) as HR8. pose proof (OR 9 ltac:(lia)) as OR9.
    pose proof (HRa 9) as HR9. pose proof (OR 10 ltac:(lia)) as OR10.
    pose proof (HRa 10) as HR10. pose proof (OR 11 ltac:(lia)) as OR11.
    pose proof (HRa 11) as HR11. pose proof (OR 12 ltac:(lia)) as OR12.
    pose proof (HRa 12) as HR12. pose proof (OR 13 ltac:(lia)) as OR13.
    pose proof (HRa 13) as HR13. pose proof (OR 14 ltac:(lia)) as OR14.
    pose proof (HRa 14) as HR14. pose proof (OR 15 ltac:(lia)) as OR15.
    zs. zs.
    zs. rewrite (sx16_small (cA 1)) by lia.
    setreg 10 (Z_to_bv 64 (O 2)) ltac:(rewrite (OZ_S' cntAr 2) by lia; change (2 - 1) with 1; rewrite OZ_1; f_equal; lia).
    zs.
    zs. rewrite (sx16_small (cA 2)) by lia. zs.
    setreg 10 (Z_to_bv 64 (O 3)) ltac:(rewrite (OZ_S' cntAr 3) by lia; change (3 - 1) with 2; f_equal; lia).
    zs.
    zs. rewrite (sx16_small (cA 3)) by lia. zs.
    setreg 10 (Z_to_bv 64 (O 4)) ltac:(rewrite (OZ_S' cntAr 4) by lia; change (4 - 1) with 3; f_equal; lia).
    zs.
    zs. rewrite (sx16_small (cA 4)) by lia. zs.
    setreg 10 (Z_to_bv 64 (O 5)) ltac:(rewrite (OZ_S' cntAr 5) by lia; change (5 - 1) with 4; f_equal; lia).
    zs.
    zs. rewrite (sx16_small (cA 5)) by lia. zs.
    setreg 10 (Z_to_bv 64 (O 6)) ltac:(rewrite (OZ_S' cntAr 6) by lia; change (6 - 1) with 5; f_equal; lia).
    zs.
    zs. rewrite (sx16_small (cA 6)) by lia. zs.
    setreg 10 (Z_to_bv 64 (O 7)) ltac:(rewrite (OZ_S' cntAr 7) by lia; change (7 - 1) with 6; f_equal; lia).
    zs.
    zs. rewrite (sx16_small (cA 7)) by lia. zs.
    setreg 10 (Z_to_bv 64 (O 8)) ltac:(rewrite (OZ_S' cntAr 8) by lia; change (8 - 1) with 7; f_equal; lia).
    zs.
    zs. rewrite (sx16_small (cA 8)) by lia. zs.
    setreg 10 (Z_to_bv 64 (O 9)) ltac:(rewrite (OZ_S' cntAr 9) by lia; change (9 - 1) with 8; f_equal; lia).
    zs.
    zs. rewrite (sx16_small (cA 9)) by lia. zs.
    setreg 10 (Z_to_bv 64 (O 10)) ltac:(rewrite (OZ_S' cntAr 10) by lia; change (10 - 1) with 9; f_equal; lia).
    zs.
    zs. rewrite (sx16_small (cA 10)) by lia. zs.
    setreg 10 (Z_to_bv 64 (O 11)) ltac:(rewrite (OZ_S' cntAr 11) by lia; change (11 - 1) with 10; f_equal; lia).
    zs.
    zs. rewrite (sx16_small (cA 11)) by lia. zs.
    setreg 10 (Z_to_bv 64 (O 12)) ltac:(rewrite (OZ_S' cntAr 12) by lia; change (12 - 1) with 11; f_equal; lia).
    zs.
    zs. rewrite (sx16_small (cA 12)) by lia. zs.
    setreg 10 (Z_to_bv 64 (O 13)) ltac:(rewrite (OZ_S' cntAr 13) by lia; change (13 - 1) with 12; f_equal; lia).
    zs.
    zs. rewrite (sx16_small (cA 13)) by lia. zs.
    setreg 10 (Z_to_bv 64 (O 14)) ltac:(rewrite (OZ_S' cntAr 14) by lia; change (14 - 1) with 13; f_equal; lia).
    zs.
    zs. rewrite (sx16_small (cA 14)) by lia. zs.
    setreg 10 (Z_to_bv 64 (O 15)) ltac:(rewrite (OZ_S' cntAr 15) by lia; change (15 - 1) with 14; f_equal; lia).
    zs.
    pose (of := fun k : Z => if k =? 0 then offs 0 else if k =? 1 then 0 else O k).
    assert (OFFS : f16arr asegs m0 (F + 96) 16 of) by (apply f16arr_of_cells_fws; exact OC).
    assert (CNT : f16arr asegs m0 (F + 32) 16 cA) by (apply f16arr_of_cells_fws; exact CC).
    clear OC CC.
    apply evtF_done. unfold offs_post. exists m0. do 2 eexists. exists of. split; [reflexivity|]. split; [close_inv|].
    intros k Hk. unfold offsA. rewrite (offs_spec cntAr) by (first [ intros j; pose proof (HRa j); lia | lia ]).
    unfold of. destruct (Z.eqb_spec k 0); [lia|]. destruct (Z.eqb_spec k 1) as [->|]; [rewrite OZ_1; reflexivity | reflexivity].
  Qed.
End P.
End CANSEC1.
End ItA_offs.
