(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_lenb.v, SHA-256
   4fb979ec3281a125e74d7edca886117320dad763c4e82583ce3b934d480776cd and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_distb.v, SHA-256
   76b121ef4cf88a920cb98b2c518539bbe44a0a75b05564b1ba44ce64fe1c277d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_err.v, SHA-256
   5853e514ee83ade235f719ea746b628a4a060c41a4c57022f9e0a4e370308b8f and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_lit.v, SHA-256
   b355320ab7ea7167bf998dd04875ce27c2b2842d7025b1c473ff95b4da85bd98; 4 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_lenbAnd3More.v, SHA-256
   b0eb9ef05644034ed85c721d30a2fa95adbfa72a0399be7c9c186621f5d0472a; one module of it, as a file of its own; one item
   that nothing uses left out; loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_err.v, SHA-256
   4a7eab6f37bed8d6e29023a9f66fbeac179b993b0afb873ea1d793fd3ca91148; with the module paths and addresses of this target.
   *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More.
Import Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees InflateInvTabAndInflateInv.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More U2AKit.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require Import
  U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require ItAKit IfAStore.
Import ItAKit U2AArrAnd3More.IfAPure IfAStore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  IfBTac
  IfB_baseAndIfB_wdefs IfBKit If_lenbAnd2More.
Import U2BObj IfBTac IfB_baseAndIfB_wdefs.IfB_base IfBKit If_lenbAnd2More.IfB_lenb If_lenbAnd2More.IfB_distb.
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
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_image ].
Local Ltac acc_hint ::= first [ acc_hint_sh | acc_hint_var ].

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Variables (sd : sdc) (id : idc) (ni ai no ao hw bw : word).
  Hypothesis CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1.
  Notation GST := (gms SP Zs S D n OB osz la da gp tp FR fc).
  Notation OST := (oms SP Zs S D n OB osz la da gp tp FR fc).
  Notation INVM m msg mode fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m sd id ni ai no ao msg mode hw bw fo).

  Definition at_exit (mode' : word) (ci' co' hold' bits' : Z) : machine_state -> Prop :=
    fun ms' => exists (m' : amem) (x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 msg' : word) (fo' : Z -> Z),
      ms' = OST x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 ci' co' hold' bits' 0x98d84 m' /\ INVM m' msg' mode' fo'.

  Lemma if_e318 : forall (m : amem) (msg mode : word) (fo : Z -> Z) (x5 x6 x7 x10 x14 x15 x24 x28 x29 x30 : word) (ci co hold bits : Z),
    INVM m msg mode fo ->
    evtF bsegs RNG (at_exit (Z_to_bv 64 16209) ci co hold bits)
      (GST x5 x6 x7 x10 (Z_to_bv 64 (Zs + 48)) x14 x15 x24 x28 x29 x30 ci co hold bits 0x98d3c m).
  Proof using All.
    intros until bits. intros INV0.
    open_fctx CX. open_finv INV0. unfold gms, xms, at_exit.
    clear WSZ WNX WIN TOKL TOKD SANE FWR WH WN DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHO DJO ROB RSOB.
    zrunu [0x98d84].
    apply evtF_done. eexists. do 12 eexists. exists fo. split; [unfold oms, xms; reflexivity|]. close_finv.
  Qed.

  Definition err_post (ci co hold bits : Z) : machine_state -> Prop :=
    fun ms' => exists mode' : word, (mode' = Z_to_bv 64 16191 \/ mode' = Z_to_bv 64 16209) /\ at_exit mode' ci co hold bits ms'.

  Lemma if_eob : forall (m : amem) (msg mode : word) (fo : Z -> Z) (x5 x6 x7 x10 x14 x15 x24 x28 x29 x30 : word) (op ci co hold bits : Z),
    INVM m msg mode fo -> 0 <= op < 256 ->
    evtF bsegs RNG (err_post ci co hold bits) (GST x5 x6 x7 x10 (Z_to_bv 64 op) x14 x15 x24 x28 x29 x30 ci co hold bits 0x98cf8 m).
  Proof using All.
    intros until bits. intros INV0 OP. pose proof INV0 as INV1.
    open_fctx CX. open_finv INV0. unfold gms, xms, err_post.
    clear WSZ WNX WIN TOKL TOKD SANE FWR WH WN DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHO DJO ROB RSOB.
    zs. zs. zbr0 K.
    -
      zrunu [0x98d84].
      apply evtF_done. exists (Z_to_bv 64 16191). split; [left; reflexivity|].
      unfold at_exit. eexists. do 12 eexists. exists fo. split; [unfold oms, xms; reflexivity|]. close_finv.
    - zrunu [0x98d3c].
      eapply evtF_mono; [eapply (if_e318 m msg mode fo _ _ _ _ _ _ _ _ _ _ ci co hold bits INV1)|].
      cbv beta. intros ms' HP. exists (Z_to_bv 64 16209). split; [right; reflexivity| exact HP].
  Qed.

  Lemma if_baddist : forall (pc : Z) (m : amem) (msg mode : word) (fo : Z -> Z) (x5 x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 : word) (ci co hold bits : Z),
    INVM m msg mode fo -> pc = 0x98d20 \/ pc = 0x98ec0 ->
    evtF bsegs RNG (err_post ci co hold bits) (GST x5 x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 ci co hold bits pc m).
  Proof using All.
    intros until bits. intros INV0 PC. pose proof INV0 as INV1.
    open_fctx CX. open_finv INV0. unfold gms, xms, err_post.
    clear WSZ WNX WIN TOKL TOKD SANE FWR WH WN DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHO DJO ROB RSOB.
    destruct PC as [-> | ->].
    - zrunu [0x98d3c].
      eapply evtF_mono; [eapply (if_e318 m msg mode fo _ _ _ _ _ _ _ _ _ _ ci co hold bits INV1)|].
      cbv beta. intros ms' HP. exists (Z_to_bv 64 16209). split; [right; reflexivity| exact HP].
    - zrunu [0x98d3c].
      eapply evtF_mono; [eapply (if_e318 m msg mode fo _ _ _ _ _ _ _ _ _ _ ci co hold bits INV1)|].
      cbv beta. intros ms' HP. exists (Z_to_bv 64 16209). split; [right; reflexivity| exact HP].
  Qed.
End P.
End CANSEC1.
