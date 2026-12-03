(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFlagAU DriverAstrRepAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame RTlsA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU ArmLocalKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AKit ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFlagAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_flag_spec_r2.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Section Driver.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (c:vmc) (sv:list word).
Variables (p:Z) (Q:machine_state->Prop) (fr:bvmap 5 word) (fc:bv 32).
Variables (t1 t2 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word).
Local Notation ev mm ip rs := (ExecF.evtF image R Q (MS rs fr ip fc None mm (seg_rom image))).
Local Notation next := (fst (FlagModel.flagD d)).
Local Notation next_d := (snd (FlagModel.flagD d)).
Local Notation next_c := (flag_vmc c (to_bytes (d_prog d))).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Local Notation regs link temp v x1 x2 x3 x4 x5 x6 x7 rwide :=
  (arm_regsSAU F FB (wz 2) link (wz (ac_gp F)) (wz RATP_A) temp t1 t2 v x1 x2 x3 x4 x5 x6 x7
    s6 (wz p) rwide s9 s10 (wz (V_A F)) t3 t4 t5 t6).
Theorem dispatch m ra t0 wide a1 a2 a3 a4 a5 a6 a7 :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R ->
  length sv=13%nat -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) ->
  dfkA FB m -> 0<zlength (d_prog d) -> 0<=p<2^64 ->
  (forall mx ry y0 b1 b2 b3 b4 b5 b6 b7,
    MemInvAc lr hp AI (arm_ctxA F FB) R next_d s mx next_c -> (exists lo mid,dframeA F FB lo mid sv mx) ->
    dfkA FB mx -> pres m mx ->
    ev mx (if p=?0 then wz SAU_DEPI else pc 0x1160) (regs ry y0 (wz (Z.b2z next)) b1 b2 b3 b4 b5 b6 b7 wide)) ->
  ev m (pc 0x114c) (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 wide a1 a2 a3 a4 a5 a6 a7
    s6 (wz p) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6).
Proof.
  intros ok sp block fp len mem (lo & mid & frame) fake live address finish.
  unfold arm_regsSAU;do 3 zstep. eapply ExecF.evtF_cut.
  { eapply (DriverAstrFlagAU.call F FB R d s m c sv lo mid);eassumption. }
  intros ms (ry & y0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & mm & -> & valid & frame' & fake' & kept & writes & mono).
  replace (ret_pc _) with (pc 0x1158) by (apply bv_eq;vm_compute;reflexivity).
  zstep. destruct (Z.eq_dec p 0) as [->|nz].
  - if_false. zstep. change (0=?0) with true in finish. apply finish;try eassumption;now exists lo,mid.
  - brF_t live_file. rewrite (proj2 (Z.eqb_neq _ _) nz) in finish. apply finish;try eassumption;now exists lo,mid.
Qed.
End Driver.
