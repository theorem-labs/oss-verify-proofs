(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_top.v, SHA-256
   44c767f2817acbfded10eeba75c477123a5bfd09fcbea3abd036011bc53d3d99; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_top.v, SHA-256
   a76e404430dd098bb8838df9c5280ebe4a55bd7e696b7878bce8db2e0ceeb2a6; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  RegsEquivAnd2More.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require SysStepAndMonadX
  ITree Nodes Decode Arr MemAnd3More.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
  MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  STree AsanCtrl AsanEmbed AsanProgDepsAnd2More.
Import Prelim StdioAnd5More.Monad STree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.AsanProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  ITreeA
  NodesAAndSysStepF Shadow.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  Stdio_kitAndRtCells.
Import BImg Stdio_kitAndRtCells.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface.
Import C8_Iface.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  AProtoAnd2More.
Import AProtoAnd2More.AProto.

Import C8_Iface.AProto.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABase.
Import C8_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothStatementsAndWalkKit.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require
  ItAPureAndItBridgeA.
Import ItAPureAndItBridgeA.ItAPure U2AArrAnd3More.IfAPure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  U2IfaceAnd2More IfB_baseAndIfB_wdefs IfBKit IfB_pro IfB_err IfB_exit IfB_loop U2Iface_fit2AndIt_glue.
Import U2BObj U2IfaceAnd2More.U2BIface IfB_baseAndIfB_wdefs.IfB_base IfBKit IfB_baseAndIfB_wdefs.IfB_wdefs IfB_pro
  IfB_err OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B.IfB_exit
    IfB_loop
  U2Iface_fit2AndIt_glue.U2BIface_fit2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More STRW_memsetAndRunDraw.
Import SFW1_lemmasAnd2More.DrvAgree STRW_memsetAndRunDraw.RunDraw.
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
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

Lemma djf_ifW : forall SP Zs S OB osz a k,
  disjoint_from (ifast_W SP Zs S OB osz) a k -> disjoint_from (ifW SP Zs S OB osz) a k.
Proof. intros SP Zs S OB osz a k H. unfold ifast_W, IFAST_STACK, ifW in *. cbn [disjoint_from] in *. repeat split; try exact I; lia. Qed.

Lemma sub_fp_pro : forall SP Zs S OB osz, sub_fp [(SP - 272, SP)] (ifast_W SP Zs S OB osz).
Proof. intros SP Zs S OB osz a Ha. unfold ifast_W, IFAST_STACK in Ha. cbn [outside] in *. repeat split; try exact I; lia. Qed.
Lemma sub_fp_body : forall SP Zs S OB osz, sub_fp (ifW SP Zs S OB osz ++ [(SP - 104, SP)]) (ifast_W SP Zs S OB osz).
Proof. intros SP Zs S OB osz a Ha. unfold ifast_W, IFAST_STACK, ifW in *. cbn [outside app] in *. repeat split; try exact I; lia. Qed.

Section Top.
Hypothesis WINF : forall RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 sd id ni ai no ao msg mode hw bw,
  if_window_stmt RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 sd id ni ai no ao msg mode hw bw.

Theorem inflate_fast_proofA : inflate_fast_stmtA.
Proof.
  unfold inflate_fast_stmtA. intros until pad.
  intros MI GOT SHB ST LOC LOS SPT A0 A1 STRM SSC TAIL Z8 S16 SHZ RZ RSZ (SHS & RS & RSS) TABL TABD LB DB TOKL TOKD
         PAYB PAYR PAYN D1 D8 NR UNP RD RSD OUT FOR OB8 OSZ SHO ROB RSOB WINC FWR
         Z0 ZL S0 SL DL OB0 OBL LAL DAL WDL DJTL DJTD DJD DJW ZSD ZOD SOD BZ BS BO CIN CIN6 COUT COUT258 BITS HOLD B8 OUTR OUTB
         WH0 WN0 WD0 WDN RI RSTK.
  subst a0 a1. unfold IFAST_STACK in LOS. unfold KHIGH in LOC. unfold KEND in SPT.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. change (2 ^ Z.of_N 64) with (2^64) in RSP.
  set (wsz := if Wd =? 0 then 0 else 32768) in *.
  set (bo := cout - (out - (osz - cout))).
  assert (WSZC : (Wd = 0 /\ wsz = 0) \/ (Wd <> 0 /\ wsz = 32768)).
  { subst wsz. destruct (Z.eqb_spec Wd 0); [left| right]; lia. }
  assert (WHB : 0 <= whave <= wsz /\ 0 <= wnext <= wsz /\ (wnext = 0 \/ whave = wsz \/ wnext = whave)).
  { destruct WSZC as [[E1 E2]|[E1 E2]]; [destruct (WD0 E1)| destruct (WDN E1) as (X1 & X2 & X3)]; lia. }
  assert (WDR : 0 <= Wd < 2 ^ 47).
  { destruct WDL as [->|[X1 X2]]; lia. }
  eapply evtF_cut.
  { eapply (if_pro ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo RNG Zs S ltac:(lia) ltac:(unfold KHIGH; lia) ltac:(unfold KEND; lia) RSTK RI Z8 S16
                   ltac:(lia) ltac:(lia) RZ RSZ RS RSS
                   t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m D OB n osz cin cout out hold bits whave wnext Wd wsz lb db la da bo
                   zti zto zmsg zalloc zfree zopq zdt zadl zres zp1 zp2 zp3
                   strm (Z_to_bv 64 LEN) last wrap havedict flags dmax check total head wbits length_ offset extra ncode nlen ndist have next
                   ST MI GOT SHB STRM SSC SHZ SHS); try lia; try reflexivity.
    all: destruct TABL as (_ & _ & X & X' & _); destruct TABD as (_ & _ & Y & Y' & _); lia. }
  cbv beta. intros ms1 (m1 & x6 & x7 & x10 & x11 & x14 & x15 & x24 & x28 & x29 & x30 & -> & MU1 & WM1 & MI1 & STK1 & SAV1 & FRM1 & STRM1 & SSC1).
  set (SP := bv_unsigned sp) in *.
  assert (DJ1 : forall a k, a + k <= lo -> disjoint_from [(SP - 272, SP)] a k) by (intros a k H; cbn [disjoint_from]; split; [lia| exact I]).
  assert (BAND : forall s k, 2147446784 <= s -> s + k <= 17594333495296 -> disjoint_from (ifW SP Zs S OB osz) s k).
  { intros s k B1 B2. clear - BZ BS BO LOC LOS B1 B2. unfold ifW, app_band in *. cbn [disjoint_from]. repeat split; try exact I; lia. }
  assert (SHB1 : forall X k, 0 <= X -> X + 8 * k <= lo -> 0 <= k ->
                 2147446784 <= Z.shiftr X 3 + 2147450880 /\ Z.shiftr X 3 + 2147450880 + k <= 17594333495296).
  { intros X k X0 XL K0. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  assert (TABX : forall A na rd, ctab_at RNG m A na rd -> A + 4 * na <= lo -> disjoint_from (ifast_W SP Zs S OB osz) A (4 * na) ->
                 if_tab RNG (ifW SP Zs S OB osz) m1 A na rd).
  { intros A na0 rd (TB & T4 & T0 & TN0 & RT & TR & t1' & t2' & SHT & RST & SB1 & SB2 & TS1 & TS2) AL DJT.
    unfold if_tab.
    split. { eapply bytes_at_transport; [exact TB| exact MU1|]. apply DJ1. rewrite u32s_length, fws_length. lia. }
    split; [exact T4|]. split; [exact T0|]. split; [exact TN0|]. split; [lia|]. split; [exact RT|]. split; [exact TR|].
    split; [apply djf_ifW; exact DJT|].
    exists t1', t2'. split. { eapply sh0_mu; [exact SHT| exact MU1|]. apply DJ1. lia. }
    split; [exact RST|]. split; [apply BAND; lia|]. split; [exact TS1| exact TS2]. }
  assert (CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1).
  { unfold if_ctx. cbv zeta.
    split. { repeat split; try assumption; try lia. }
    split. { subst bo. repeat split; try assumption; try lia. }
    split. { split; [eapply rng_sub'; [exact RSTK| lia]|]. split; [exact RZ|]. split; [exact RSZ|]. split; [exact RS|]. split; [exact RSS|].
             split; [exact RD|]. split; [exact RSD|]. split; [exact ROB|]. split; [exact RSOB| exact RI]. }
    split.
    { destruct (SHB1 Zs 14 ltac:(lia) ltac:(lia) ltac:(lia)) as [BZ1 BZ2].
      destruct (SHB1 S 897 ltac:(lia) ltac:(lia) ltac:(lia)) as [BS1 BS2].
      assert (BOX : 2147446784 <= Z.shiftr OB 3 + 2147450880 /\ Z.shiftr OB 3 + 2147450880 + (osz + 7) / 8 <= 17594333495296)
        by (clear - OB0 OBL LOS SPT RSP OSZ; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      destruct BOX as [BO1 BO2].
      split; [eapply sh0_mu; [exact SHZ| exact MU1| apply DJ1; lia]|].
      split; [eapply sh0_mu; [exact SHS| exact MU1| apply DJ1; lia]|].
      split; [eapply sh0_mu; [exact SHO| exact MU1| apply DJ1; lia]|].
      split; [apply BAND; lia|]. split; [apply BAND; lia|]. apply BAND; lia. }
    split; [apply TABX; assumption|]. split; [apply TABX; assumption|]. split; [exact TOKL|]. split; [exact TOKD|].
    split. { eapply bytes_at_transport; [exact PAYB| exact MU1|]. apply DJ1. rewrite length_map. lia. }
    split; [exact PAYR|]. split; [exact PAYN|].
    assert (SHD : 2147446784 <= shad D /\ shad (D + n - 1) + 1 <= 17594333495296 /\ shad D <= shad (D + n - 1) + 1).
    { unfold shad, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    split. { eapply unpoisoned_munch; [exact UNP| exact MU1|]. replace (D + n - 1) with (D + n - 1) by lia. apply DJ1; lia. }
    split; [apply djf_ifW; exact DJD|].
    split; [apply BAND; lia|].
    split.
    { unfold itail_cells in TAIL. rw_split TAIL 1%nat T1 T2. eapply rw_cells_transport; [exact T1| exact MU1| exact WM1|].
      apply DJ1. cbn [cells_size csize Nat.add]. lia. }
    split; [exact FWR|].
    intros WNZ. destruct WSZC as [[E1 E2]|[E1 E2]]; [lia|].
    destruct WINC as [->|(WARR & W16 & RW & RSW & SHW)]; [lia|].
    destruct WDL as [->|[W0 WL]]; [lia|]. destruct DJW as [->|DJW]; [lia|].
    assert (E32 : Z.of_nat 32768 = 32768) by reflexivity.
    destruct (SHB1 Wd 4096 ltac:(lia) ltac:(lia) ltac:(lia)) as [BW1 BW2].
    split. { eapply f8arr_transport; [exact WARR| exact MU1| exact WM1|]. apply DJ1; lia. }
    split; [Z.div_mod_to_equations; lia|]. split; [lia|]. split; [lia|]. split; [exact RW|]. split; [exact RSW|].
    split; [apply djf_ifW; exact DJW|].
    split; [eapply sh0_mu; [exact SHW| exact MU1| apply DJ1; lia]|]. apply BAND; lia. }
  pose (sd := SDC zti zto zalloc zfree zopq zdt zadl zres zp1 zp2 zp3).
  pose (id := IDC strm last wrap havedict flags dmax check total head wbits length_ offset extra ncode nlen ndist have next).
  assert (INV1 : if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m1 sd id
                        (Z_to_bv 64 (D + cin)) (Z_to_bv 64 (n - cin)) (Z_to_bv 64 (OB + cout)) (Z_to_bv 64 (osz - cout)) zmsg (Z_to_bv 64 LEN)
                        (Z_to_bv 64 hold) (Z_to_bv 64 bits) fo).
  { unfold if_inv. split; [exact MI1|]. split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact FRM1|].
    split; [exact STRM1|]. split; [exact SSC1|].
    split; [| exact FOR]. eapply f8arr_transport; [exact OUT| exact MU1| exact WM1|]. apply DJ1. lia. }
  eapply evtF_cut.
  { eapply (if_loop RNG FR fc gp tp sp lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 sd id _ _ _ _ _ _ _ _ CX (WINF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
                    (Z.to_nat (fW n osz cin bits cout)) m1 fo x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 cin cout hold bits INV1); subst bo; lia. }
  cbv beta. intros ms2 (mode' & ci2 & co2 & hold2 & bits2 & HE & CI2 & CO2 & BITS2 & HOLD2 & A2 & Q2 & MODE').
  destruct HE as (m2 & y5 & y7 & y10 & y11 & y14 & y15 & y19 & y24 & y28 & y29 & y30 & msg' & fo2 & -> & INV2).
  eapply evtF_mono.
  { eapply (if_exit RNG FR fc gp tp ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1
                    sd id _ _ _ _ _ _ CX m2 msg' mode' fo2 y5 y7 y10 y11 y14 y15 y19 y24 y28 y29 y30 ci2 co2 hold2 bits2 INV2 SAV1 STK1); subst bo; lia. }
  cbv beta. intros ms3 (m3 & q0 & q1 & q2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & msg3 & fo3 & -> & MI3 & MU3 & WM3 & ST3 & STRM3 & SSC3 & OUT3 & FOR3).
  assert (QF : 0 <= bits2 / 8 /\ 0 <= bits2 mod 8 <= 7 /\ bits2 = 8 * (bits2 / 8) + bits2 mod 8) by (clear - BITS2; Z.div_mod_to_equations; lia).
  pose proof (mod_pow2_bound hold2 (bits2 mod 8) ltac:(lia)) as HB3.
  assert (MUF : munch (ifast_W SP Zs S OB osz) m m3).
  { eapply munch_trans; [eapply munch_weaken; [apply sub_fp_pro| exact MU1] | eapply munch_weaken; [apply sub_fp_body| exact MU3]]. }
  assert (WMF : wmono bsegs m m3) by (eapply wmono_trans; eassumption).
  unfold ifast_post.
  assert (FIN : forall modeZ : Z, mode' = Z_to_bv 64 modeZ -> (modeZ = LEN \/ modeZ = TYPE \/ modeZ = BAD) ->
            exists (cin' cout' hold' bits' mode'0 : Z) (fo' : Z -> Z) (zmsg' t7 t8 t9 a0 a1 a8 a9 a10 a11 a12 a13 t10 t11 t12 t13 : word) (m' : amem),
              MS (mkR ra sp gp tp q0 q1 q2 s0 s1 r0 r1 r2 r3 r4 r5 r6 r7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 q3 q4 q5 q6) FR (ret_pc ra) fc None m3 (seg_rom bsegs) =
              MS (mkR ra sp gp tp t7 t8 t9 s0 s1 a0 a1 a8 a9 a10 a11 a12 a13 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t10 t11 t12 t13) FR (ret_pc ra) fc None m' (seg_rom bsegs)
              /\ munch (ifast_W (bv_unsigned sp) Zs S OB osz) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
              /\ 0 <= cin' <= n /\ cout <= cout' <= osz /\ 0 <= bits' <= 7 /\ 0 <= hold' < 2 ^ bits' /\ bits' <= 8 * cin'
              /\ 8 * (n - cin') + bits' + (osz - cout') < 8 * (n - cin) + bits + (osz - cout)
              /\ 8 * (n - cin') + bits' <= 8 * (n - cin) + bits
              /\ (mode'0 = LEN \/ mode'0 = TYPE \/ mode'0 = BAD)
              /\ rw_cells bsegs m' Zs (strm_cells (Z_to_bv 64 (D + cin')) (Z_to_bv 64 (n - cin')) zti (Z_to_bv 64 (OB + cout'))
                                                  (Z_to_bv 64 (osz - cout')) zto zmsg' (Z_to_bv 64 S) zalloc zfree zopq zdt zadl zres zp1 zp2 zp3)
              /\ rw_cells bsegs m' S (istate_cells strm (Z_to_bv 64 mode'0) last wrap havedict flags dmax check total head wbits (Z_to_bv 64 wsz)
                                                   (Z_to_bv 64 whave) (Z_to_bv 64 wnext) (Z_to_bv 64 Wd) (Z_to_bv 64 hold') (Z_to_bv 64 bits') length_ offset extra
                                                   (Z_to_bv 64 la) (Z_to_bv 64 da) (Z_to_bv 64 lb) (Z_to_bv 64 db) ncode nlen ndist have next)
              /\ f8arr bsegs m' OB (Z.to_nat osz) fo' /\ (forall i, 0 <= i < osz -> 0 <= fo' i < 256)).
  { intros modeZ EM MZ. subst mode'.
    exists (ci2 - bits2 / 8), co2, (hold2 mod 2 ^ (bits2 mod 8)), (bits2 mod 8), modeZ, fo3, msg3.
    exists q0, q1, q2, r0, r1, r2, r3, r4, r5, r6, r7, q3, q4, q5, q6, m3.
    split; [reflexivity|]. split; [exact MUF|]. split; [exact WMF|]. split; [exact MI3|]. split; [exact ST3|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact HB3|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact MZ|].
    split; [exact STRM3|]. split; [exact SSC3|]. split; [exact OUT3| exact FOR3]. }
  destruct MODE' as [E|[E|E]].
  - apply (FIN LEN E). left. reflexivity.
  - apply (FIN TYPE E). right. left. reflexivity.
  - apply (FIN BAD E). right. right. reflexivity.
Qed.
End Top.
End CANSEC1.
