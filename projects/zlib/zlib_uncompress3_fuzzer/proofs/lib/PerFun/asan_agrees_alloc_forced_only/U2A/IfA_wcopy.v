(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_wcopy.v, SHA-256
   860cb21d2c03d2f8a74b0aba07c6f0a1c01bd847c026e2598504de15ff209eea; loads name the new library's files; tactic settings
   that came from other files are Local lines; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_wcopy.v, SHA-256
   a3ec1d9e49e6590c37de6edeaeacae2f7bbde0d9e55e0e3dc89620df9416615c; with the module paths and addresses of this target.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees InflateInvTabAndInflateInv.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More U2AKit U2AObj ItAKit IfA_base IfAKit IfAStore If_lenbAnd2More IfA_direct.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj ItAKit
  U2AArrAnd3More.IfAPure IfA_base IfAKit IfAStore If_lenbAnd2More.IfA_lit IfA_direct.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_f8 | solve_load_image ].
Local Ltac acc_hint ::= first [ acc_hint_sh | acc_hint_var ].

Ltac byte_in b RB R1 R2 :=
  lazymatch goal with |- context [bv_unsigned (Z_to_bv 8 ?v)] =>
    let E := fresh "EB" in
    remember v as b eqn:E;
    assert (RB : 0 <= b < 256) by (rewrite E; first [apply R1; lia | apply R2; lia]);
    clear E; rewrite (u8_val b RB) end.

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Variables (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word).
  Hypothesis CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1.
  Hypothesis WNZ : wsz <> 0.
  Notation GST := (gms SP Zs S D n OB osz lb la da gp tp FR fc).
  Definition winv (m : amem) (v0 : word) (fo : Z -> Z) : Prop :=
    if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m v0 (Z_to_bv 64 (Z.shiftr Zs 3 + 2147450880))
           (Z_to_bv 64 (Z.shiftr (Zs + 32) 3 + 2147450880)) (Z_to_bv 64 (Zs + 24)) sd id ni ai no ao msg mode hw bw fo
    /\ f8arr asegs m Wd 32768 fw.

  Definition cst (x10 x11 x13 x15 x16 x21 x29 : word) (fa cob rem ci ca hold bits pc : Z) (m : amem) : machine_state :=
    GST (Z_to_bv 64 (Zs + 8)) (Z_to_bv 64 fa) (Z_to_bv 64 (OB + cob)) (Z_to_bv 64 rem) x10 x11 x13 x15 x16
        (Z_to_bv 64 (Z.shiftr Zs 3 + 2147450880)) x21 (Z_to_bv 64 (Zs + 32)) x29 (Z_to_bv 64 (Z.shiftr (Zs + 8) 3 + 2147450880))
        ci ca hold bits pc m.
  Definition src_ok (fa k : Z) : Prop := (Wd <= fa /\ fa + k <= Wd + 32768) \/ (OB <= fa /\ fa + k <= OB + osz).

  Definition c3_post (v0 : word) (fa cob len ci hold bits : Z) : machine_state -> Prop :=
    fun ms' => exists (m' : amem) (x10 x11 x15 x16 x21 x29 : word) (fo' : Z -> Z) (i rem : Z),
      ms' = cst x10 x11 (Z_to_bv 64 i) x15 x16 x21 x29 fa cob rem ci (cob + i - 3) hold bits 0x9762c m' /\ winv m' v0 fo'
      /\ 0 <= rem <= 2 /\ i + rem = len /\ 3 <= i.

  Lemma if_c3loop : forall (N : nat) (m : amem) (v0 : word) (fo : Z -> Z) (x10 x11 x15 x16 x21 x29 : word) (fa cob len i rem ci ca hold bits : Z),
    winv m v0 fo -> (Z.to_nat rem <= N)%nat ->
    3 <= rem -> 0 <= i -> i + rem = len -> len <= 258 -> 0 <= cob -> cob + len <= osz -> src_ok fa len ->
    evtF asegs RNG (c3_post v0 fa cob len ci hold bits)
      (cst x10 x11 (Z_to_bv 64 i) x15 x16 x21 x29 fa cob rem ci ca hold bits 0x97544 m).
  Proof using All.
    induction N as [|N IH]; intros until bits; intros [INV0 WINC] HN REM I0 ILEN LEN CO0 CO258 SRC; [lia|].
    open_fctx CX. open_finv INV0. unfold cst, gms.
    destruct (WIN WNZ) as (_ & WD8 & WD0 & WDL & RWD & RSWD & DJW & SHW & DJSW). unfold ifW in DJW, DJSW.
    assert (DWO : Wd + 32768 <= OB \/ OB + osz <= Wd) by (cbn [disjoint_from] in DJW; lia).
    pose proof FWR as FWR0.
    clear ZSD WSZ WNX WIN TOKL TOKD SANE FWR WH WN DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD DJW
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHZ DJZ SHS DJS RZ RSZ RS RSS.
    assert (E32 : Z.of_nat 32768 = 32768) by reflexivity.
    destruct SRC as [SRC|SRC].
    all: zrunb [0x97570]; remember (OB + cob + i) as C0 eqn:EC0; cbv beta; byte_in b0 RB0 FWR0 FOR;
         out_store OUT FOR (cob + i) C0 b0 OUT1 FOR1;
         pose proof (fupd8_range fo (cob + i) b0 osz FOR RB0) as FOR1;
         zrunb [0x975a0]; cbv beta; byte_in b1 RB1 FWR0 FOR1;
         out_store OUT1 FOR1 (cob + i + 1) (C0 + 1) b1 OUT2 FOR2;
         pose proof (fupd8_range _ (cob + i + 1) b1 osz FOR1 RB1) as FOR2;
         zrunb [0x975d0]; cbv beta; byte_in b2 RB2 FWR0 FOR2;
         out_store OUT2 FOR2 (cob + i + 2) (C0 + 2) b2 OUT3 FOR3;
         pose proof (fupd8_range _ (cob + i + 2) b2 osz FOR2 RB2) as FOR3;
         zs; rewrite swrap32_small by lia; zs; subst C0;
         (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
            assert (INV' : winv mx v0 (fupd8 (fupd8 (fupd8 fo (cob + i) b0) (cob + i + 1) b1) (cob + i + 2) b2))
              by (split; [close_finv| eassumption]) end);
         zs; zbr K;
         [ setreg 17 (Z_to_bv 64 (OB + (cob + i))) ltac:(f_equal; lia);
           eapply (IH _ v0 _ _ _ _ _ _ _ fa cob len (i + 3) (rem + -3) ci (cob + i) hold bits INV'); first [lia | left; lia | right; lia]
         | zs; setreg 17 (Z_to_bv 64 (OB + (cob + (i + 3) - 3))) ltac:(f_equal; lia);
           apply evtF_done; eexists; do 6 eexists; eexists; exists (i + 3), (rem + -3);
           split; [unfold cst, gms; reflexivity|]; split; [exact INV'|]; lia ].
  Qed.

  Notation AT_LATCH := (at_latch FR fc gp tp SP Zs S D n OB osz Wd wsz whave wnext lb db la da bo m1 sd id ni ai no ao msg mode hw bw).

  Lemma if_wtail0 : forall (m : amem) (v0 : word) (fo : Z -> Z) (x10 x11 x13 x15 x16 x21 x29 : word) (fa cob rem ci ca hold bits : Z),
    winv m v0 fo -> 0 <= cob <= osz ->
    evtF asegs RNG (AT_LATCH ci cob hold bits) (cst x10 x11 x13 x15 x16 x21 x29 fa cob rem ci ca hold bits 0x97638 m).
  Proof using All.
    intros until bits. intros [INV0 WINC] COB. open_fctx CX. open_finv INV0. unfold cst, gms, at_latch.
    destruct (WIN WNZ) as (_ & WD8 & WD0 & WDL & RWD & RSWD & DJW & SHW & DJSW). unfold ifW in DJW, DJSW.
    assert (DWO : Wd + 32768 <= OB \/ OB + osz <= Wd) by (cbn [disjoint_from] in DJW; lia).
    pose proof FWR as FWR0.
    clear ZSD WSZ WNX WIN TOKL TOKD SANE FWR WH WN DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD DJW
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHZ DJZ SHS DJS RZ RSZ RS RSS.
    assert (E32 : Z.of_nat 32768 = 32768) by reflexivity.
    zrunb [0x96eac].
    apply evtF_done. eexists. do 12 eexists. exists fo. split; [unfold fms; reflexivity|]. close_finv.
  Qed.

  Lemma if_wtail12 : forall (m : amem) (v0 : word) (fo : Z -> Z) (x10 x11 x13 x15 x16 x21 x29 : word) (fa cob rem ci ca hold bits : Z),
    winv m v0 fo -> 1 <= rem <= 2 -> src_ok fa rem -> 0 <= cob -> cob + rem <= osz ->
    evtF asegs RNG (AT_LATCH ci (cob + rem) hold bits) (cst x10 x11 x13 x15 x16 x21 x29 fa cob rem ci ca hold bits 0x974b8 m).
  Proof using All.
    intros until bits. intros [INV0 WINC] REM SRC COB COB258. open_fctx CX. open_finv INV0. unfold cst, gms, at_latch.
    destruct (WIN WNZ) as (_ & WD8 & WD0 & WDL & RWD & RSWD & DJW & SHW & DJSW). unfold ifW in DJW, DJSW.
    assert (DWO : Wd + 32768 <= OB \/ OB + osz <= Wd) by (cbn [disjoint_from] in DJW; lia).
    pose proof FWR as FWR0.
    clear ZSD WSZ WNX WIN TOKL TOKD SANE FWR WH WN DB LB D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD DJW
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHZ DJZ SHS DJS RZ RSZ RS RSS.
    assert (E32 : Z.of_nat 32768 = 32768) by reflexivity.
    remember (OB + cob) as C0 eqn:EC0.
    destruct SRC as [SRC|SRC].
    all: zrunb [0x974e0]; cbv beta; byte_in b0 RB0 FWR0 FOR;
         out_store OUT FOR cob C0 b0 OUT1 FOR1;
         pose proof (fupd8_range fo cob b0 osz FOR RB0) as FOR1;
         zs; zbr K2;
         [ zrunb [0x96eac]; subst C0;
           setreg 17 (Z_to_bv 64 (OB + (cob + rem))) ltac:(f_equal; lia);
           apply evtF_done; eexists; do 12 eexists; eexists; split; [unfold fms; reflexivity|]; close_finv
         | zrunb [0x9751c]; cbv beta; byte_in b1 RB1 FWR0 FOR1;
           out_store OUT1 FOR1 (cob + 1) (C0 + 1) b1 OUT2 FOR2;
           pose proof (fupd8_range _ (cob + 1) b1 osz FOR1 RB1) as FOR2;
           zrunb [0x96eac]; subst C0;
           setreg 17 (Z_to_bv 64 (OB + (cob + rem))) ltac:(f_equal; lia);
           apply evtF_done; eexists; do 12 eexists; eexists; split; [unfold fms; reflexivity|]; close_finv ].
  Qed.

End P.
End CANSEC1.
