(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_loop.v, SHA-256
   a9c9919e9713c16a80ebcfdc1002eff630d6208d05d6870f23de65b0cbe86a1d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_top.v, SHA-256
   0b605c465caa554b443c195430c7f93ea035dbe0c433db4690d1f86759500e51; 2 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_topAndIfA_loop.v, SHA-256
   a4ff8b8bfc88779ffdeca8f2bd62a2b37e5ca0be8731b01ed2002449a30c0b42; with the module paths and addresses of this target.
   *)
(* 2 modules, each named after the file that it was; other files name them IfA_topAndIfA_loop.<module>: IfA_loop,
   IfA_top. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More
  MachineStepsAndNumberGoals LiaTuning ZifyLit Tac MachineSteps_FastStepsAndStepDiet RegsEquivAnd2More
  SysStepAndMonadX ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF
  ITreeA NodesAAndSysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg
  Stdio_kitAndRtCells MonadFAndAProto ABase ABytes AsanStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More U2AObj IfA_base IfAKit If_lenbAnd2More IfA_wwrapAnd6More IfA_exit IfA_iter U2IfaceAnd2More
  ItAPureAndItBridgeA It_baseAndIt_ldefs U2Iface_fit2AndIt_glue IfA_pro.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw SFW1_lemmasAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  STree AsanCtrl AsanEmbed AsanProgDepsAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module IfA_loop.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow StepFAndExecF.ExecF.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
Import U2AShadow U2AArrAnd3More.U2AArr
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
    U2AArrAnd3More.IfAPure
  IfA_base IfAKit If_lenbAnd2More.IfA_lit IfA_wwrapAnd6More.IfA_err IfA_exit IfA_iter.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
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
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word) (sp : word).
  Notation SP := (bv_unsigned sp).
  Variables (lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Variables (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word).
  Hypothesis CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1.
  Notation ST := (fms SP Zs S D n OB osz lb la da gp tp FR fc).
  Notation INV m v0 v24 v48 v56 fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m v0 v24 v48 v56 sd id ni ai no ao msg mode hw bw fo).
  Notation AT_EXIT := (at_exit FR fc gp tp SP Zs S D n OB osz Wd wsz whave wnext lb db la da bo m1 sd id ni ai no ao hw bw).

  Definition loop_post (ci co bits : Z) : machine_state -> Prop :=
    fun ms' => exists (mode' : word) (ci' co' hold' bits' : Z),
      AT_EXIT mode' ci' co' hold' bits' ms'
      /\ ci <= ci' <= n /\ co <= co' <= osz /\ 0 <= bits' <= 40 /\ 0 <= hold' < 2 ^ bits'
      /\ 8 * (n - ci') + bits' <= 8 * (n - ci) + bits - 1 /\ 8 * ci - bits <= 8 * ci' - bits'
      /\ (mode' = mode \/ mode' = Z_to_bv 64 16191 \/ mode' = Z_to_bv 64 16209).

  Lemma if_loop : forall (N : nat) (m : amem) (v0 v24 v48 v56 : word) (fo : Z -> Z) (x1 x6 x10 x11 x13 x15 x16 x21 : word) (ci co hold bits : Z),
    INV m v0 v24 v48 v56 fo -> (Z.to_nat (fW n osz ci bits co) <= N)%nat ->
    0 <= ci -> ci + 6 <= n -> 0 <= bits <= 40 -> bits <= 8 * ci -> 0 <= hold < 2 ^ bits -> bo <= co -> co + 258 <= osz ->
    evtF asegs RNG (loop_post ci co bits) (ST x1 x6 x10 x11 x13 x15 x16 x21 ci co hold bits 0x96d4c m).
  Proof using All.
    induction N as [|N IH]; intros until bits; intros INV0 HN CI0 CI6 BITS B8 HOLD BCO CO258.
    { unfold fW in HN. lia. }
    assert (BO0 : 0 <= bo) by (destruct CX as (_ & (_ & _ & _ & _ & X & _) & _); exact X).
    eapply evtF_cut.
    { eapply (if_iter RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1
                      sd id ni ai no ao msg mode hw bw CX m v0 v24 v48 v56 fo x1 x6 x10 x11 x13 x15 x16 x21 ci co hold bits INV0); lia. }
    cbv beta. intros ms2 (ci2 & co2 & hold2 & bits2 & CI2 & CO2 & BITS2 & HOLD2 & A2 & Q2 & CASE).
    destruct CASE as [(m2 & y1 & y6 & y10 & y11 & y13 & y15 & y16 & y21 & w0 & w24 & w48 & w56 & fo2 & -> & INV2) | (mode' & MODE' & HE)].
    -
      eapply (if_latch RNG FR fc gp tp sp lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 CX
                       m2 y1 y6 y10 y11 y13 y15 y16 y21 ci2 co2 hold2 bits2); [lia| lia| |].
      + intros C6 C258. eapply evtF_mono.
        { eapply (IH m2 w0 w24 w48 w56 fo2 y1 y6 y10 y11 y13 y15 y16 y21 ci2 co2 hold2 bits2 INV2); try lia. unfold fW in *. lia. }
        cbv beta. intros ms3 (mode3 & ci3 & co3 & hold3 & bits3 & HE3 & F1 & F2 & F3 & F4 & F5 & F6 & F7).
        exists mode3, ci3, co3, hold3, bits3. split; [exact HE3|]. do 6 (split; [lia|]). exact F7.
      + apply evtF_done. exists mode, ci2, co2, hold2, bits2.
        split; [unfold at_exit; exists m2, y1, y6, y10, y11, y13, y15, y16, y21, w0, w24, w48, w56, msg, fo2; split; [reflexivity| exact INV2]|].
        do 6 (split; [lia|]). left. reflexivity.
    - apply evtF_done. exists mode', ci2, co2, hold2, bits2. split; [exact HE|]. do 6 (split; [lia|]). right. exact MODE'.
  Qed.
End P.
End CANSEC1.
End IfA_loop.

Module IfA_top.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
  MemAnd3More.Bytes.
Import Prelim StdioAnd5More.Monad STree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.AsanProgDeps.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
Import MonadFAndAProto.AProto
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.

Import C7_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABytes.
Import AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
Import U2AShadow U2AArrAnd3More.U2AArr
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
    U2IfaceAnd2More.U2AIface
  ItAPureAndItBridgeA.ItAPure It_baseAndIt_ldefs.ItA_base U2Iface_fit2AndIt_glue.U2AIface_fit2 U2AArrAnd3More.IfAPure
  IfA_base IfAKit IfA_pro IfA_wwrapAnd6More.IfA_err IfA_exit IfA_loop.
Import SFW1_lemmasAnd2More.DrvAgree STRW_memsetAndRunDraw.RunDraw.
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

Section CANSEC1. Context {rc : runConstT}.

Lemma djf_ifW : forall SP Zs S OB osz a k,
  disjoint_from (ifast_W SP Zs S OB osz) a k -> disjoint_from (ifW SP Zs S OB osz) a k.
Proof. intros SP Zs S OB osz a k H. unfold ifast_W, IFAST_STACK, ifW in *. cbn [disjoint_from] in *. repeat split; try exact I; lia. Qed.

Lemma sub_fp_pro : forall SP Zs S OB osz, sub_fp [(SP - 240, SP)] (ifast_W SP Zs S OB osz).
Proof. intros SP Zs S OB osz a Ha. unfold ifast_W, IFAST_STACK in Ha. cbn [outside] in *. repeat split; try exact I; lia. Qed.
Lemma sub_fp_body : forall SP Zs S OB osz, sub_fp (ifW SP Zs S OB osz ++ [(SP - 104, SP)]) (ifast_W SP Zs S OB osz).
Proof. intros SP Zs S OB osz a Ha. unfold ifast_W, IFAST_STACK, ifW in *. cbn [outside app] in *. repeat split; try exact I; lia. Qed.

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
  cbv beta. intros ms1 (m1 & x1 & x6 & x10 & x11 & x13 & x15 & x16 & x21 & v0 & v24 & v48 & v56 & -> & MU1 & WM1 & MI1 & STK1 & SAV1 & FRM1 & STRM1 & SSC1).
  set (SP := bv_unsigned sp) in *.
  assert (DJ1 : forall a k, a + k <= lo -> disjoint_from [(SP - 240, SP)] a k) by (intros a k H; cbn [disjoint_from]; split; [lia| exact I]).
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
  assert (INV1 : if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m1 v0 v24 v48 v56 sd id
                        (Z_to_bv 64 (D + cin)) (Z_to_bv 64 (n - cin)) (Z_to_bv 64 (OB + cout)) (Z_to_bv 64 (osz - cout)) zmsg (Z_to_bv 64 LEN)
                        (Z_to_bv 64 hold) (Z_to_bv 64 bits) fo).
  { unfold if_inv. split; [exact MI1|]. split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact FRM1|].
    split; [exact STRM1|]. split; [exact SSC1|].
    split; [| exact FOR]. eapply f8arr_transport; [exact OUT| exact MU1| exact WM1|]. apply DJ1. lia. }
  eapply evtF_cut.
  { eapply (if_loop RNG FR fc gp tp sp lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 sd id _ _ _ _ _ _ _ _ CX
                    (Z.to_nat (fW n osz cin bits cout)) m1 v0 v24 v48 v56 fo x1 x6 x10 x11 x13 x15 x16 x21 cin cout hold bits INV1); subst bo; lia. }
  cbv beta. intros ms2 (mode' & ci2 & co2 & hold2 & bits2 & HE & CI2 & CO2 & BITS2 & HOLD2 & A2 & Q2 & MODE').
  destruct HE as (m2 & y1 & y6 & y10 & y11 & y13 & y15 & y16 & y21 & w0 & w24 & w48 & w56 & msg' & fo2 & -> & INV2).
  eapply evtF_mono.
  { eapply (if_exit RNG FR fc gp tp ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1
                    sd id _ _ _ _ _ _ CX m2 w0 w24 w48 w56 msg' mode' fo2 y1 y6 y10 y11 y13 y15 y16 y21 ci2 co2 hold2 bits2 INV2 SAV1 STK1); subst bo; lia. }
  cbv beta. intros ms3 (m3 & q0 & q1 & q2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & msg3 & fo3 & -> & MI3 & MU3 & WM3 & ST3 & STRM3 & SSC3 & OUT3 & FOR3).
  assert (QF : 0 <= bits2 / 8 /\ 0 <= bits2 mod 8 <= 7 /\ bits2 = 8 * (bits2 / 8) + bits2 mod 8) by (clear - BITS2; Z.div_mod_to_equations; lia).
  pose proof (mod_pow2_bound hold2 (bits2 mod 8) ltac:(lia)) as HB3.
  assert (MUF : munch (ifast_W SP Zs S OB osz) m m3).
  { eapply munch_trans; [eapply munch_weaken; [apply sub_fp_pro| exact MU1] | eapply munch_weaken; [apply sub_fp_body| exact MU3]]. }
  assert (WMF : wmono asegs m m3) by (eapply wmono_trans; eassumption).
  unfold ifast_post.
  assert (FIN : forall modeZ : Z, mode' = Z_to_bv 64 modeZ -> (modeZ = LEN \/ modeZ = TYPE \/ modeZ = BAD) ->
            exists (cin' cout' hold' bits' mode'0 : Z) (fo' : Z -> Z) (zmsg' t7 t8 t9 a0 a1 a8 a9 a10 a11 a12 a13 t10 t11 t12 t13 : word) (m' : amem),
              MS (mkR ra sp gp tp q0 q1 q2 s0 s1 r0 r1 r2 r3 r4 r5 r6 r7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 q3 q4 q5 q6) FR (ret_pc ra) fc None m3 (seg_rom asegs) =
              MS (mkR ra sp gp tp t7 t8 t9 s0 s1 a0 a1 a8 a9 a10 a11 a12 a13 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t10 t11 t12 t13) FR (ret_pc ra) fc None m' (seg_rom asegs)
              /\ munch (ifast_W (bv_unsigned sp) Zs S OB osz) m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
              /\ 0 <= cin' <= n /\ cout <= cout' <= osz /\ 0 <= bits' <= 7 /\ 0 <= hold' < 2 ^ bits' /\ bits' <= 8 * cin'
              /\ 8 * (n - cin') + bits' + (osz - cout') < 8 * (n - cin) + bits + (osz - cout)
              /\ 8 * (n - cin') + bits' <= 8 * (n - cin) + bits
              /\ (mode'0 = LEN \/ mode'0 = TYPE \/ mode'0 = BAD)
              /\ rw_cells asegs m' Zs (strm_cells (Z_to_bv 64 (D + cin')) (Z_to_bv 64 (n - cin')) zti (Z_to_bv 64 (OB + cout'))
                                                  (Z_to_bv 64 (osz - cout')) zto zmsg' (Z_to_bv 64 S) zalloc zfree zopq zdt zadl zres zp1 zp2 zp3)
              /\ rw_cells asegs m' S (istate_cells strm (Z_to_bv 64 mode'0) last wrap havedict flags dmax check total head wbits (Z_to_bv 64 wsz)
                                                   (Z_to_bv 64 whave) (Z_to_bv 64 wnext) (Z_to_bv 64 Wd) (Z_to_bv 64 hold') (Z_to_bv 64 bits') length_ offset extra
                                                   (Z_to_bv 64 la) (Z_to_bv 64 da) (Z_to_bv 64 lb) (Z_to_bv 64 db) ncode nlen ndist have next)
              /\ f8arr asegs m' OB (Z.to_nat osz) fo' /\ (forall i, 0 <= i < osz -> 0 <= fo' i < 256)).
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
End CANSEC1.
End IfA_top.
