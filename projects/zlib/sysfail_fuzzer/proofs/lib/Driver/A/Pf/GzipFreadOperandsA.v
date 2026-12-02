(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame RTlsA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA ArmLocalKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AKit ABase AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadFlagA GzipFreadSizeByteA SA_A05_proof_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ProgramInputA LocalCursorA A_u16f.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16 U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_flag_spec_r2.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation pc off := (wz (AddrAS.f_dsl_step+off)).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Section Driver.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (c:vmc) (sv:list word).
Variables (p:Z) (Q:machine_state->Prop) (fr:bvmap 5 word) (fc:bv 32).
Variables (t1 t2 s6 s7 s8 s9 s10 t3 t4 t5 t6:word).
Local Notation ev mm ip rs := (ExecF.evtF image R Q (MS rs fr ip fc None mm (seg_rom image))).
Local Notation bs := (to_bytes (d_prog d)).
Local Notation byte_v := (U_u8.u8_val c bs).
Local Notation byte_pc := (U_u8.u8_pc c).
Local Notation byte_d := (sd_pc d byte_pc).
Local Notation byte_c := (set_pc c byte_pc).
Local Notation count_v := ((H_u16.u16_val byte_c bs) mod 4097).
Local Notation count_pc := (H_u16.u16_pc byte_c bs).
Local Notation count_d := (sd_pc byte_d count_pc).
Local Notation count_c := (set_pc byte_c count_pc).
Local Notation next := (fst (FlagModel.flagD count_d)).
Local Notation next_d := (snd (FlagModel.flagD count_d)).
Local Notation next_c := (flag_vmc count_c bs).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSA F FB)).
Theorem operands m ra t0 a1 a2 a3 a4 a5 a6 a7 :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) -> fpA F R ->
  length sv=13%nat -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) ->
  dfkA FB m -> 0<zlength (d_prog d) -> 0<=p<2^64 ->
  (forall mx ry y0 b1 b2 b3 b4 b5 b6 b7, 0<=byte_v<256 -> 0<=H_u16.u16_val byte_c bs<65536 ->
    MemInvAc lr hp AI (arm_ctxA F FB) R next_d s mx next_c -> (exists lo mid,dframeA F FB lo mid sv mx) ->
    dfkA FB mx -> pres m mx ->
    ev mx (if p=?0 then wz SA_DEPI else pc 0x3134) (arm_regsSA F FB (wz 2) ry (wz (ac_gp F)) (wz RATP_A) y0 t1 t2
      (wz (Z.b2z next)) b1 b2 b3 b4 b5 b6 b7 (wz p) s7 (wz (byte_v mod 17)) (wz (H_u16.u16_val byte_c bs)) s10 (wz SHB) t3 t4 t5 t6)) ->
  ev m (pc 0x1040) (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6).
Proof.
  intros ok sp block fp len mem (lo & mid & frame) fake live address finish.
  destruct (ProgramInputA.available lr hp AI F FB R d s m c ok sp block fp mem live) as
    (V & P & MI & PRE & _ & _ & _ & _ & _ & LP & _ & VSH & PSH & VA & PA & _ & _ & _ & RV & RS & RP & RHS & REL & WF).
  pose proof REL as (_ & _ & CP & _ & FE & _). pose proof (vw_cur _ WF) as cursor_bounds.
  assert (byte_limit:d_pc d<=byte_pc<=d_fe d) by (rewrite <-CP,<-FE;apply U_u8.u8_pc_mono;lia).
  unfold arm_regsSA. eapply (GzipFreadSizeByteA.select _ R (V_A F) c bs m);try eassumption.
  intros m1 y0 y1 y2 y3 VT PP MI1 VSH1 PSH1 writes mono.
  destruct (LocalCursorA.advance lr hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
    F FB R d s m m1 c sv lo mid byte_pc 0 ok sp block len mem frame fake ltac:(lia) byte_limit VT
    ltac:(intros a out;apply writes;unfold LocalCursorA.writes in out;cbv [outside] in *;tauto) mono MI1) as (mem1 & frame1 & fake1 & kept1).
  destruct (ProgramInputA.available lr hp AI F FB R byte_d s m1 byte_c ok sp block fp mem1 live) as
    (V1 & P1 & INV1 & PRE1 & ST & room & floor & apart & ending & positive & sb & sv1 & ps1 & va & pa & vi & rstack & ri & vr & vs & rp & rs & rel1 & wf1).
  do 2 zstep. eapply ExecF.evtF_cut.
  { eapply (A_u16f.dsl_u16_specA R (ac_s1 F) (V_A F) byte_c bs (ac_lo F) m1 fr fc);eassumption. }
  intros ms (r2 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & m2 & -> & mu & wm & mi & cells & _).
  replace (ret_pc _) with (pc 0x3120) by (apply bv_eq;vm_compute;reflexivity).
  destruct (SA_A05_proof_2.cursor16_model05 hp _ _ byte_d byte_c rel1 wf1) as (_ & count_limit & cval).
  destruct (LocalCursorA.advance lr hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
    F FB R byte_d s m1 m2 byte_c sv lo mid count_pc 16 ok sp block len mem1 frame1 fake1 ltac:(lia) count_limit cells mu wm mi)
    as (mem2 & frame2 & fake2 & kept2).
  eapply (GzipFreadFlagA.dispatch F FB R count_d s count_c sv p);try solve [eassumption|now exists lo,mid].
  intros mx ry u0 b1 b2 b3 b4 b5 b6 b7 valid real head preserved. eapply finish;try solve [eassumption|apply U_u8.u8_val_range].
  eapply ASpPresSA.presFA_trans;[exact kept1|]. eapply ASpPresSA.presFA_trans;eassumption.
Qed.
End Driver.
