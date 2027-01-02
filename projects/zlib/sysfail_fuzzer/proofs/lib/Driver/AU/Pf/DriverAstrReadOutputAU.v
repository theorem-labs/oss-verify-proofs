(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrNoteAU DriverAstrRepAU GzipQuerySlotFrameAU.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AFpZone ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ASpPresSAU A_nsiteS A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadQueriesAU DriverAstrNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A39_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation image := psegsAUS.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Lemma literal : DriverAstrNoteAU.format_ok 0x235c0 SU_A39_note.ZF_gz_read39.
Proof. vm_compute;reflexivity. Qed.

Section Output.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (initial:footprint) (entry:DS) (original:word->option byte) (sv:list word).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Definition post x s R ms :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) initial R /\ arm_postSAU lr hp AI F FB 39%N entry original sv (wz (ac_gp F)) (wz RATP_A) x s R ms.
Lemma exit_at R d s m c k status ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) initial R -> frm0 fc -> 0<=status<=2 -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> pres original m -> ArmKitPA.mfSA k entry d -> 0<=k<=64 ->
  post (status,d) s R (MS (arm_regsSAU F FB (wz status) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz SAU_DEPI) fc None m (seg_rom image)).
Proof.
  intros fpk frm result mem (lo & mid & frame) fake kept model budget. split;[exact fpk|].
  exists ra,t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,s6,s7,s8,s9,s10,s11,t3,t4,t5,t6,fr,fc,m,lo,mid.
  split;[reflexivity|]. split;[exact frm|]. split;[exact result|]. split;[now exists c|].
  split;[exact frame|]. split;[exact fake|]. split;[exact kept|]. eapply SA_A37_proof.mf_arm_frame37;eassumption.
Qed.

Definition output len result er eof : MD PStateA AsanCtrl.aptr zt zobj Z :=
  bindD (znote psa_so set_so_psa (SU_A39_note.rd39_line len result er eof))
        (fun _=>retD (if result <? 0 then DslState.DSL_LIBERR else DslState.DSL_OK)).
Theorem from_eof R d s m c k p len result err eof
  (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s10 t3 t4 t5 t6:word) fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) initial R -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> frm0 fc -> d_pc d<=d_fe d ->
  pres original m -> ArmKitPA.mfSA k entry d -> 0<=k<=63 -> d_out_bytes d+239<2^63 ->
  0<=len<=32768 -> (result=0 \/ result=(-1)) -> -2^31<=err<2^31 -> -2^31<=eof<2^31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (output len result err eof d) s post
   (MS (arm_regsSAU F FB (wz result) (pc 10000) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz eof) a1 a2 a3 a4 a5 a6 a7
        s6 (wz len) (wz p) (wz err) s10 (wz (V_A F)) t3 t4 t5 t6) fr (pc 10000) fc None m (seg_rom image)).
Proof.
  intros ok sp block size fk footprint memory frame fake inv frm cursor saved progress ticks room len_ok zero err_ok eof_ok.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. unfold arm_regsSAU. do 8 zstep. apply ExecF.evtF_done.
  unfold output,bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
  { eapply DriverAstrNoteAU.note with (fmt:=SU_A39_note.ZF_gz_read39)(args:=SU_A39_note.rd39_args len result err eof).
    all: try solve [eassumption|apply bv_eq;vm_compute;reflexivity|exact literal|apply SU_A39_note.rd39_line_len|
      apply SU_A39_note.rd39_line_bytes|apply SU_A39_note.rd39_fp_calls|apply SU_A39_note.rd39_renders;destruct zero;lia].
    cbn [A_nsiteS.args_staticA SU_A39_note.rd39_args]. repeat apply conj;first [apply SU_A39_note.arg_u39|apply SU_A39_note.arg_i39|exact I];destruct zero;lia. }
  intros [u dx] sx Rx ms (pk & v & fx & mm & cx & ret & form & fp & mem & real & head & kept & model & invariant).
  destruct ret as (ra & y0 & y1 & y2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & fr' & ->).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. unfold arm_regsSAU. destruct zero as [->| ->];zstep;if_true;do 2 zstep;apply ExecF.evtF_done.
  all:eapply exit_at with (k:=k+1);try eassumption;try lia.
  all:first [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption|eapply ASpPresSAU.presFA_trans;eassumption|eapply ArmKitPA.mf_transA;eassumption || lia].
Qed.
Theorem from_read R d s m c k p idx len g result
  (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s10 t3 t4 t5 t6:word) fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> FB mod 64=0 ->
  length sv=13%nat -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) initial R -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> frm0 fc -> d_pc d<=d_fe d ->
  pres original m -> ArmKitPA.mfSA k entry d -> 0<=k<=63 -> d_out_bytes d+239<2^63 ->
  0<=len<=32768 -> (result=0 \/ result=(-1)) -> 0<p -> (idx<16)%N ->
  DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g) -> DslBytes.nthN idx (pws c) 0=p ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (output len result (gz_err g) (GzqS.gzeof_m g) d) s post
   (MS (arm_regsSAU F FB s5 ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz result) a1 a2 a3 a4 a5 a6 a7
        s6 (wz len) (wz p) (wz (FB+272)) s10 (wz (V_A F)) t3 t4 t5 t6) fr (pc 9952) fc None m (seg_rom image)).
Proof.
  intros ok sp block aligned size fk footprint memory frame fake inv frm cursor saved progress ticks room len_ok zero pos slot selected pointed.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) memory) as [old buffer].
  eapply (GzipReadQueriesAU.queries F FB R d s c sv p len result) with (g:=g)(idx:=idx);
    try solve [eassumption|exact (conj footprint (conj old (conj frame fake)))].
  intros mx b1 b2 b3 b4 b5 b6 (fp' & mem' & frame' & fake') kept writes err eof.
  pose proof (GzipQuerySlotFrameAU.after_query F FB 272 m mx _ _ _ _ ok sp block ltac:(lia) writes buffer mem') as state'.
  apply ExecF.evtF_done. eapply from_eof with (k:=k);try eassumption.
  eapply ASpPresSAU.presFA_trans;eassumption.
Qed.
End Output.
