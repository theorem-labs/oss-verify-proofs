(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_iter.v, SHA-256
   d0c6f1f5779d6a43596b1f60e2b37a1ca14fef22cf8f2c1e8d1b2862d61d0df6; loads name the new library's files; tactic settings
   that came from other files are Local lines; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_iter.v, SHA-256
   f7d23de79cb030b77aed14e7462525b0f36dadf4a4d8f0c13a70e7b13fe8ab1a; with the module paths and addresses of this target.
   *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More.
Import Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
Import Shadow StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees InflateInvTabAndInflateInv.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More.
Import U2AShadow U2AArrAnd3More.U2AArr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require Import
  U2AObj.
Import U2AArrAnd3More.IfAPure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  IfB_baseAndIfB_wdefs IfBKit It_minAnd4More IfB_declen If_lenbAnd2More IfB_decdist IfB_direct IfB_err.
Import U2BObj IfB_baseAndIfB_wdefs.IfB_base IfBKit IfB_baseAndIfB_wdefs.IfB_wdefs It_minAnd4More.IfB_head IfB_declen
  If_lenbAnd2More.IfB_lit If_lenbAnd2More.IfB_lenb IfB_decdist If_lenbAnd2More.IfB_distb IfB_direct IfB_err.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_FastStepsAndStepDiet MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.

Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Variables (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word).
  Hypothesis CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1.
  Hypothesis WINF : if_window_stmt RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1
                                   sd id ni ai no ao msg mode hw bw.
  Notation ST := (fms SP Zs S D n OB osz la da gp tp FR fc).
  Notation LST := (lst FR fc gp tp SP Zs S D n OB osz la da).
  Notation INV m fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m sd id ni ai no ao msg mode hw bw fo).
  Notation AT_LATCH := (at_latch FR fc gp tp SP Zs S D n OB osz Wd wsz whave wnext lb db la da bo m1 sd id ni ai no ao msg mode hw bw).
  Notation ERR_POST := (err_post FR fc gp tp SP Zs S D n OB osz Wd wsz whave wnext lb db la da bo m1 sd id ni ai no ao hw bw).
  Notation K7 L := (L RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 CX).
  Notation K8 L := (L RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 sd id ni ai no ao msg mode hw bw CX).
  Notation KE L := (L RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 sd id ni ai no ao hw bw CX).

  Definition iter_post (ci co A Q : Z) : machine_state -> Prop :=
    fun ms' => exists ci' co' hold' bits' : Z,
      ci <= ci' <= n /\ co <= co' <= osz /\ 0 <= bits' <= 40 /\ 0 <= hold' < 2 ^ bits'
      /\ 8 * (n - ci') + bits' <= A /\ Q <= 8 * ci' - bits'
      /\ (AT_LATCH ci' co' hold' bits' ms' \/ ERR_POST ci' co' hold' bits' ms').

  Lemma if_iter_dist : forall (m : amem) (fo : Z -> Z) (x5 x6 x7 x10 x24 x28 x29 x30 : word) (len ci co hold bits k ci0 A Q : Z),
    INV m fo ->
    0 <= k < nd -> 16 <= code_op (rdD k) <= 29 -> 1 <= code_val (rdD k) -> code_val (rdD k) + 2 ^ (code_op (rdD k) - 16) - 1 <= 32768 ->
    3 <= len <= 258 -> 0 <= ci0 <= ci -> ci <= n -> 0 <= bits <= 40 -> 0 <= hold < 2 ^ bits -> 13 <= 8 * (n - ci) + bits ->
    bo <= co -> co + 258 <= osz -> 8 * (n - ci) + bits <= A -> Q <= 8 * ci - bits ->
    evtF bsegs RNG (iter_post ci0 co A Q)
      (LST x5 x6 x7 x10 (Z_to_bv 64 (da + 4 * k)) (Z_to_bv 64 (code_op (rdD k))) x24 x28 x29 x30 len ci co hold bits 0x984f4 m).
  Proof using All.
    intros until Q. intros INV0 HK HOP HV1 HV LEN CI0 CIN BITS HOLD HA BCO CO258 AB QB.
    open_fctx CX.
    eapply evtF_cut.
    { eapply (K8 if_distb m fo x5 x6 x7 x10 x24 x28 x29 x30 len ci co hold bits k INV0); lia. }
    cbv beta. intros ms2 (y5 & y6 & y7 & y10 & y11 & y14 & y24 & y28 & y29 & dist & ci2 & hold2 & bits2 & DIST & CI2 & BITS2 & HOLD2 & A2 & Q2 & CIN2 & CASE).
    destruct CASE as [[-> DCO] | [(-> & E14 & E28 & DCO & OPW) | [-> TOO]]].
    -
      eapply evtF_mono.
      { eapply (K8 if_direct m fo y5 y6 y7 y10 y11 y14 y24 y28 y29 len dist ci2 co hold2 bits2 INV0); lia. }
      cbv beta. intros ms3 HL. exists ci2, (co + len), hold2, bits2.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. left. exact HL.
    -
      assert (WNZ : wsz <> 0) by lia.
      eapply evtF_mono.
      { eapply (WINF CX m fo y5 y6 y7 y10 y11 y24 y29 len dist (dist - (co - bo)) ci2 co hold2 bits2 INV0); lia. }
      cbv beta. intros ms3 HL. exists ci2, (co + len), hold2, bits2.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. left. exact HL.
    -
      eapply evtF_mono.
      { eapply (KE if_baddist 0x98ec0 m msg mode fo y5 y6 y7 y10 y11 y14 _ y24 y28 y29 _ ci2 co hold2 bits2 INV0). right. reflexivity. }
      cbv beta. intros ms4 HE. exists ci2, co, hold2, bits2.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. right. exact HE.
  Qed.

  Lemma if_iter_len : forall (m : amem) (fo : Z -> Z) (x6 x10 x14 x15 x24 x28 x29 x30 : word) (ci co hold bits k ci0 A Q : Z),
    INV m fo ->
    0 <= k < na -> 16 <= code_op (rdL k) <= 21 -> 3 <= code_val (rdL k) -> code_val (rdL k) + 2 ^ (code_op (rdL k) - 16) - 1 <= 258 ->
    0 <= ci0 <= ci -> ci <= n -> 0 <= bits <= 40 -> 0 <= hold < 2 ^ bits -> 33 <= 8 * (n - ci) + bits ->
    bo <= co -> co + 258 <= osz -> 8 * (n - ci) + bits <= A -> Q <= 8 * ci - bits ->
    evtF bsegs RNG (iter_post ci0 co A Q)
      (ST x6 (Z_to_bv 64 (la + 4 * k)) x10 (Z_to_bv 64 (code_op (rdL k))) x14 x15 x24 x28 x29 x30 ci co hold bits 0x98338 m).
  Proof using All.
    intros until Q. intros INV0 HK HOP HV3 HV CI0 CIN BITS HOLD HA BCO CO258 AB QB.
    open_fctx CX.
    eapply evtF_cut.
    { eapply (K8 if_lenb m fo x6 x10 x14 x15 x24 x28 x29 x30 ci co hold bits k INV0); lia. }
    cbv beta. intros ms2 (y5 & y6 & y7 & y10 & y11 & y14 & y24 & y28 & y29 & y30 & len & ci2 & hold2 & bits2 & -> & LEN & CI2 & BITS2 & HOLD2 & A2 & A2' & Q2 & CIN2).
    eapply evtF_cut.
    { eapply (K8 if_decdist m fo y5 y6 y7 y10 y11 y14 y24 y28 y29 y30 len ci2 co hold2 bits2 INV0); lia. }
    cbv beta. intros ms4 (u5 & u6 & u7 & u10 & u11 & u14 & u24 & u28 & u29 & u30 & hold4 & bits4 & BITS4 & DROP4 & HOLD4 & CASE).
    destruct CASE as [(kd & -> & _ & _ & HKD & HOPD & HVD1 & HVD) | ->].
    - eapply (if_iter_dist m fo u5 u6 u7 u10 u24 u28 u29 u30 len ci2 co hold4 bits4 kd ci0 A Q INV0); lia.
    - eapply evtF_mono.
      { eapply (KE if_baddist 0x98d20 m msg mode fo u5 u6 u7 u10 u11 u14 _ u24 u28 u29 u30 ci2 co hold4 bits4 INV0). left. reflexivity. }
      cbv beta. intros ms5 HE. exists ci2, co, hold4, bits4.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. right. exact HE.
  Qed.

  Lemma if_iter : forall (m : amem) (fo : Z -> Z) (x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 : word) (ci co hold bits : Z),
    INV m fo ->
    0 <= ci -> ci + 6 <= n -> 0 <= bits <= 40 -> bits <= 8 * ci -> 0 <= hold < 2 ^ bits -> bo <= co -> co + 258 <= osz ->
    evtF bsegs RNG (iter_post ci co (8 * (n - ci) + bits - 1) (8 * ci - bits))
      (ST x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 ci co hold bits 0x981a8 m).
  Proof using All.
    intros until bits. intros INV0 CI0 CI6 BITS B8 HOLD BCO CO258.
    open_fctx CX.
    eapply evtF_cut.
    { eapply (K7 if_head m sd id ni ai no ao msg mode hw bw fo x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 ci co hold bits INV0); lia. }
    cbv beta. intros ms2 (y6 & y7 & y10 & y11 & y14 & y15 & y24 & y28 & y29 & y30 & ci2 & hold2 & bits2 & -> & CI2 & BITS2 & B82 & HOLD2 & A2).
    eapply evtF_cut.
    { eapply (K7 if_declen m sd id ni ai no ao msg mode hw bw fo y6 y7 y10 y11 y14 y15 y24 y28 y29 y30 ci2 co hold2 bits2 INV0); lia. }
    cbv beta. intros ms3 (z6 & z10 & z14 & z15 & z24 & z28 & z29 & z30 & k & hold3 & bits3 & HK & BITS3 & DROP3 & HOLD3 & CASE).
    destruct CASE as [[-> HV] | [[-> (HOP & HV3 & HV)] | (op & -> & OPR)]].
    -
      eapply evtF_mono.
      { eapply (K8 if_lit m fo z6 z10 (Z_to_bv 64 0) z14 z15 z24 z28 z29 z30 ci2 co hold3 bits3 k INV0); lia. }
      cbv beta. intros ms4 HL. exists ci2, (co + 1), hold3, bits3.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. left. exact HL.
    -
      eapply (if_iter_len m fo z6 z10 z14 z15 z24 z28 z29 z30 ci2 co hold3 bits3 k ci _ _ INV0); lia.
    -
      eapply evtF_mono.
      { eapply (KE if_eob m msg mode fo (Z_to_bv 64 14) z6 (Z_to_bv 64 (la + 4 * k)) z10 z14 z15 z24 z28 z29 z30 op ci2 co hold3 bits3 INV0 OPR). }
      cbv beta. intros ms4 HE. exists ci2, co, hold3, bits3.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. right. exact HE.
  Qed.
End P.
End CANSEC1.
