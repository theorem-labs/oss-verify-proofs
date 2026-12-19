(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipGetsOneValueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsOneInputsAU GzipGetsOneWalkAU GzipGetsOneFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation image := psegsAUS.
Local Notation io := AddrAUS.d_sc_io.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Module Op := SA_A43_proof.
Section Site.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem call_with_frame (result:mem -> Prop) F FB R d s m c sv idx e g p lo mid ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
    s6 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
  dinv d -> ShadowGzipHandle.source d c idx e g p -> GzipBufferedGets.accepted g ->
  (forall mx, MemInvAc lr hp AI (arm_ctxA F FB) R d s mx c ->
    munch [(ac_s1 F-144,ac_s1 F);(io,io+1)] m mx -> wmono image m mx -> result mx) ->
  implMDA R (Op.mGG43 resv 1 g d) s
    (fun r sx Rx ms=>r=((Some [0],g),d) /\ sx=s /\ Rx=R /\ exists mx,
      ms=MS (arm_regsSAU F FB (wz 2) (pc 1140) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
          (wz io) (wz 0) (wz (-5)) a3 a4 a5 a6 a7 (wz 1) (wz p) (wz (FB+208)) s9 s10 s11 t3 t4 t5 t6)
        fr (pc 1140) fc None mx (seg_rom image) /\
      rw_cells image mx io [C1 (Z_to_bv 8 0)] /\ result mx /\
      dframeA F FB lo mid sv mx /\ dfkA FB mx /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx)
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz 1) a1 a2 a3 a4 a5 a6 a7
      s6 (wz p) s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 1104) fc None m (seg_rom image)).
Proof.
  intros ok sp fb len fp mem frame fake inv source accepted restore.
  pose proof source as (positive & index & _ & _ & payload & selected & pointed).
  assert (hslot:Op.hslot43 d c idx e p) by (repeat first [assumption|split|now exists g]).
  destruct (GzipGetsOneInputsAU.inputs F FB R d s m c sv idx e g p 144
    ltac:(unfold ARM_STACK_A,SAU_DS_FRAME;lia) ok sp fb len fp mem (ex_intro _ lo (ex_intro _ mid frame))
    fake inv hslot payload accepted) as (b & ptr & above & block & hfp & base & geo & entryfp & apart & valid &
    stack & mdcell & err & have & again & skip & e32 & h32 & normal & dest & shadow & sfp & topw).
  unfold implMDA. rewrite (GzipGetsOneValueA.model resv g d s accepted). cbn [retD mret].
  apply ITreeAU2.implF_ret_ok. unfold arm_regsSAU. zstep. brF_t present;clear present.
  do 7 zstep. eapply ExecF.evtF_mono.
  - eapply GzipGetsOneWalkAU.one with (p:=p)(old:=b)(err:=gz_err g)(have:=gz_have g)(lo:=ac_lo F);assumption.
  - intros ms (mx & -> & nul & written & valid' & stack' & wm).
    replace (ret_pc (pc 1140)) with (pc 1140) by (apply bv_eq;vm_compute;reflexivity). rewrite topw in written,stack'.
    split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
    exists mx. split;[reflexivity|]. split;[exact nul|].
    destruct (GzipGetsOneFrameAU.keep F FB R d s m mx c lo mid sv ok sp fb len fp mem frame fake nul written wm valid' stack') as (after & saved).
    exact (conj (restore mx after written wm) saved).
Qed.
Theorem call F FB R d s m c sv idx e g p lo mid ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
    s6 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
  dinv d -> ShadowGzipHandle.source d c idx e g p -> GzipBufferedGets.accepted g ->
  implMDA R (Op.mGG43 resv 1 g d) s
    (fun r sx Rx ms=>r=((Some [0],g),d) /\ sx=s /\ Rx=R /\ exists mx,
      ms=MS (arm_regsSAU F FB (wz 2) (pc 1140) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
          (wz io) (wz 0) (wz (-5)) a3 a4 a5 a6 a7 (wz 1) (wz p) (wz (FB+208)) s9 s10 s11 t3 t4 t5 t6)
        fr (pc 1140) fc None mx (seg_rom image) /\
      rw_cells image mx io [C1 (Z_to_bv 8 0)] /\ MemInvAc lr hp AI (arm_ctxA F FB) R d s mx c /\
      dframeA F FB lo mid sv mx /\ dfkA FB mx /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx)
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz 1) a1 a2 a3 a4 a5 a6 a7
      s6 (wz p) s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 1104) fc None m (seg_rom image)).
Proof.
  intros ok sp fb len fp mem frame fake inv source accepted.
  eapply call_with_frame with (c:=c)(idx:=idx)(e:=e);try eassumption.
  intros mx after _ _;exact after.
Qed.
End Site.
