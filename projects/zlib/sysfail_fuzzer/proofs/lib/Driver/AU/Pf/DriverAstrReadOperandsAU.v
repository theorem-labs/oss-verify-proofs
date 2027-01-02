(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrBoundedAU DriverAstrReadFlagAU DriverAstrRepAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrReadFlagAU DriverAstrBoundedAU RealOutFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16 U_u8.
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
Variables (t1 t2 s6 s7 s8 s9 s10 t3 t4 t5 t6:word).
Local Notation ev mm ip rs := (ExecF.evtF image R Q (MS rs fr ip fc None mm (seg_rom image))).
Local Notation bs := (to_bytes (d_prog d)).
Local Notation count_v := ((H_u16.u16_val c bs) mod 32769).
Local Notation count_pc := (H_u16.u16_pc c bs).
Local Notation count_d := (sd_pc d count_pc).
Local Notation count_c := (set_pc c count_pc).
Local Notation next := (fst (FlagModel.flagD count_d)).
Local Notation next_d := (snd (FlagModel.flagD count_d)).
Local Notation next_c := (flag_vmc count_c bs).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Theorem operands m ra t0 a1 a2 a3 a4 a5 a6 a7 :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R ->
  length sv=13%nat -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) ->
  dfkA FB m -> 0<zlength (d_prog d) -> 0<=p<2^64 ->
  (forall mx ry y0 b1 b2 b3 b4 b5 b6 b7, 0<=count_v<=32768 ->
    MemInvAc lr hp AI (arm_ctxA F FB) R next_d s mx next_c -> (exists lo mid,dframeA F FB lo mid sv mx) ->
    dfkA FB mx -> pres m mx ->
    ev mx (if p=?0 then wz SAU_DEPI else pc 9924) (arm_regsSAU F FB (wz 2) ry (wz (ac_gp F)) (wz RATP_A) y0 t1 t2
      (wz (Z.b2z next)) b1 b2 b3 b4 b5 b6 b7 s6 (wz count_v) (wz p) s9 s10 (wz (V_A F)) t3 t4 t5 t6)) ->
  ev m (pc 9888) (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6).
Proof.
  intros ok sp block fp len mem frame fake live address finish.
  destruct (RealOutFrameAU.open_frame F FB sv m frame) as (w & l & j & front & cell & back).
  unfold arm_regsSAU; do 4 zstep. eapply ExecF.evtF_cut.
  { eapply (DriverAstrBoundedAU.read 32768 F FB R d s m c sv w); try solve [eassumption|lia]. }
  intros ms (r2 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & m2 & -> & cpc & cval & mem2 & frame2 & fake2 & cell2 & kept2).
  replace (ret_pc _) with (pc 9904) by (apply bv_eq;vm_compute;reflexivity).
  eapply (DriverAstrReadFlagAU.dispatch F FB R count_d s count_c sv p);try solve [eassumption].
  intros mx ry y0 b1 b2 b3 b4 b5 b6 b7 valid real head preserved. eapply finish;try eassumption.
  eapply ASpPresSAU.presFA_trans;eassumption.
Qed.
End Driver.
