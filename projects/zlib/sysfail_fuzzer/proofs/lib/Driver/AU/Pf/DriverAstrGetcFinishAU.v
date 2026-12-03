(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetcDiagnosticsAU DriverAstrGetcPrintAU DriverAstrRepAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSlotAU GzErrorCallAU DriverAstrEofCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A41_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetcDiagnosticsAU DriverAstrGetcPrintAU.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation image := psegsAUS.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Section Driver.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R0:footprint) (d0:DS) (m0:word->option byte) (sv:list word).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Definition post (x:Z*DS) (sx:PStateA) (Rx:footprint) (ms:machine_state) :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 Rx /\ arm_postSAU lr hp AI F FB 41%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) x sx Rx ms.
Lemma exit_at R d s m c k status ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> frm0 fc -> 0<=status<=2 -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> pres m0 m -> ArmKitPA.mfSA k d0 d -> 0<=k<=64 ->
  post (status,d) s R (MS (arm_regsSAU F FB (wz status) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz SAU_DEPI) fc None m (seg_rom image)).
Proof.
  intros fpk frm result mem (lo & mid & frame) fake kept model room. split;[exact fpk|].
  exists ra,t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,s6,s7,s8,s9,s10,s11,t3,t4,t5,t6,fr,fc,m,lo,mid.
  split;[reflexivity|]. split;[exact frm|]. split;[exact result|]. split;[exists c;exact mem|].
  split;[exact frame|]. split;[exact fake|]. split;[exact kept|]. eapply SA_A37_proof.mf_arm_frame37;eassumption.
Qed.
Local Notation status val := (if val <? 0 then DslState.DSL_LIBERR else DslState.DSL_OK).
Lemma tail R (Q:machine_state->Prop) bit val m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 p er (s9:word) s10 s11 t3 t4 t5 t6 fr fc :
  -2^31<=val<2^31 ->
  let regs:=fun rcw=>arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    (wz p) (wz val) (wz er) (wz (V_A F)) s10 s11 t3 t4 t5 t6 in
  ExecF.evtF image R Q (MS (regs (wz (status val))) fr (wz SAU_DEPI) fc None m (seg_rom image)) ->
  ExecF.evtF image R Q (MS (regs (wz bit)) fr (pc 0x39a4) fc None m (seg_rom image)).
Proof.
  intros width regs next. unfold regs,arm_regsSAU. do 2 zstep.
  assert (wrap:bv_wrap 32 (val mod 18446744073709551616)=val mod 2^32).
  { unfold bv_wrap,bv_modulus. change (2^Z.of_N 32) with (2^32). Z.div_mod_to_equations;lia. }
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite wrap,Z.shiftr_div_pow2 by lia.
  assert (sgn:(val mod 2^32)/2^31=status val) by (unfold DslState.DSL_LIBERR,DslState.DSL_OK;destruct (Z.ltb_spec val 0);Z.div_mod_to_equations;lia).
  rewrite sgn. destruct (val <? 0);exact next.
Qed.
Theorem finish R d s m c g idx k p bit val ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 (s9:word) s10 s11 t3 t4 t5 t6 fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> FB mod 64=0 ->
  length sv=13%nat -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> pres m0 m -> ArmKitPA.mfSA k d0 d -> 0<=k<64 ->
  d_pc d<=d_fe d -> d_out_bytes d+239<2^63 -> frm0 fc -> 0<p -> 0<=bit<2 -> -2^31<=val<2^31 ->
  (idx<16)%N -> DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g) -> DslBytes.nthN idx (pws c) 0=p ->
  impl R (bindD (znote psa_so set_so_psa (SU_A41_note.gc41_line (Z.to_N bit) val (gz_err g) (GzqS.gzeof_m g)))
                 (fun _=>retD (status val)) d) s post
    (MS (arm_regsSAU F FB (wz bit) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      (wz p) (wz val) s8 (wz (V_A F)) s10 s11 t3 t4 t5 t6) fr (pc 0x3954) fc None m (seg_rom image)).
Proof.
  intros ok sp block aligned len fpk fp mem frame fake inv pres0 model room limit space frm pos choice width valid source ptr.
  unfold impl. eapply ITreeAU2.implF_evtF;[|intros current result;exact result].
  eapply (DriverAstrGetcDiagnosticsAU.report F FB R d s c sv p bit val) with (g:=g) (idx:=idx);try solve [eassumption|exact (conj fp (conj mem (conj frame fake)))].
  intros mm b6 (fp' & mem' & frame' & fake') kept err eof. apply ExecF.evtF_done.
  unfold bindD at 1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
  { eapply DriverAstrGetcPrintAU.line;eassumption. }
  intros [u dx] sx Rx ms (fpk' & a & fy & mx & cx & ret & frm' & fp'' & mem'' & frame'' & fake'' & printed & step & inv').
  destruct ret as (ry & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6' & b7 & u3 & u4 & u5 & u6 & fr' & ->).
  unfold retD. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. eapply tail with (s9:=s9) (val:=val) (bit:=bit);[exact width|]. apply ExecF.evtF_done.
  eapply exit_at with (k:=k+1);try eassumption.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption.
  - unfold DslState.DSL_LIBERR,DslState.DSL_OK;destruct (val <? 0);lia.
  - eapply ASpPresSAU.presFA_trans;[exact pres0|]. eapply ASpPresSAU.presFA_trans;eassumption.
  - eapply ArmKitPA.mf_transA;eassumption || lia.
  - lia.
Qed.
End Driver.
