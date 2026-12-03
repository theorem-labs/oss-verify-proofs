(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFreadDataReportAU DriverAstrRepAU.
From Stdlib Require Import List ZArith Lia Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst MState PropExec ZBridge Image Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ArmStmtSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFreadDataReportAU GzipFreadTailAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation buf := AddrAUS.d_sc_io.
Local Notation what := (DslBytes.s "  data"%string).
Local Notation image := psegsAUS.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Section Driver.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R0:ExecF.footprint) (d0:DS) (m0:word->option byte) (sv:list word).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Definition post (x:Z*DS) (sx:PStateA) (Rx:ExecF.footprint) (ms:machine_state) :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 Rx /\ arm_postSAU lr hp AI F FB 40%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) x sx Rx ms.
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
Definition output overflow result size items err (bytes:list Z) : DslMonad.MD PStateA AsanCtrl.aptr zt zobj Z :=
  bindD (if negb overflow && (0 <? result) then zreport psa_so set_so_psa what 0 (firstn (Z.to_nat (result*size)) bytes) else retD tt)
        (fun _=>retD (GzipFreadTailAU.status overflow result size items err)).
Theorem after_note R d s m c k p (overflow:bool) result size items err bytes
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 s9 t3 t4 t5 t6:word) fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  List.length sv=13%nat -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> frm0 fc ->
  pres m0 m -> ArmKitPA.mfSA k d0 d -> 0<=k<=63 -> d_out_bytes d+239<2^63 ->
  0<=result<2^64 -> 0<=size<2^64 -> 0<=items<2^64 -> -2^31<=err<2^31 ->
  0<=ac_s1 F -> ac_s1 F+96<=2^64 -> ac_s1 F mod 8=0 -> mem_inv image m ->
  (overflow=false -> rw_cells image m (ac_s1 F+72) [C8 (wz items)]) -> ExecF.rng R (ac_s1 F+72) 8 ->
  (overflow=false -> rw_cells image m (ac_s1 F+80) [C8 (wz size)]) -> ExecF.rng R (ac_s1 F+80) 8 ->
  rw_cells image m (ac_s1 F+88) [C8 (wz (V_A F))] -> ExecF.rng R (ac_s1 F+88) 8 ->
  (overflow=false -> 0<result -> let bs:=firstn (Z.to_nat (result*size)) bytes in
    zlength bs=result*size /\ 0<=zlength bs<=32768 /\ Forall (fun x=>0<=x<256) bs /\ bytes_at image m buf (to_bytes bs)) ->
  impl R (output overflow result size items err bytes d) s post
    (MS (arm_regsSAU F FB s5 ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      (wz (Z.b2z overflow)) (wz p) s8 s9 (wz err) (wz result) t3 t4 t5 t6) fr (pc 0x3ac4) fc None m (seg_rom image)).
Proof.
  intros ok sp block len growing fp mem frame fake inv frm kept ticks budget room rr sr ir er low high align mi count cr width wr vm_cell vm_rng data.
  eapply ITreeAU2.implF_evtF;[|intros ms proof;exact proof]. unfold arm_regsSAU.
  eapply GzipFreadTailAU.after_note with (size:=size) (result:=result);try eassumption.
  - intros skip. apply ExecF.evtF_done. unfold output.
    assert (skip_report:negb overflow && (0 <? result)=false) by (destruct skip as [flag | zero];[rewrite flag;reflexivity|rewrite zero;apply Bool.andb_false_r]).
    rewrite skip_report. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret.
    eapply GzipFreadTailAU.return_status with (size:=size) (items:=items) (result:=result);try eassumption. intros x0 xerr. apply ExecF.evtF_done.
    eapply exit_at with (k:=k);try eassumption;try lia.
    unfold GzipFreadTailAU.status,DslState.DSL_OK,DslState.DSL_LIBERR;lazymatch goal with |- context[if ?b then _ else _] => destruct b;lia end.
  - intros normal positive. apply ExecF.evtF_done. unfold output. rewrite normal,(proj2 (Z.ltb_lt 0 result) positive).
    cbn [negb andb]. unfold bindD at 1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
    { set (bs:=firstn (Z.to_nat (result*size)) bytes). destruct (data normal positive) as (length_ok & bound & byte_ok & buffer). fold bs in length_ok,bound,byte_ok,buffer |- *. rewrite <-length_ok.
      eapply DriverAstrFreadDataReportAU.data;try eassumption. apply bv_eq;vm_compute;reflexivity. }
    intros [u dx] sx Rx ms ((fpk & val & fy & my & cy & ret & frm' & fp' & mem' & frame' & fake' & preserved & step & inv') & _).
    destruct ret as (ry & y0 & y1 & y2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & fr' & ->).
    assert (rc_ok:GzipFreadTailAU.status false result size items err=0) by (unfold GzipFreadTailAU.status;rewrite (proj2 (Z.eqb_neq result 0) ltac:(lia));reflexivity).
    rewrite rc_ok. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. unfold arm_regsSAU. eapply GzipFreadTailAU.returned_report. apply ExecF.evtF_done.
    eapply exit_at with (k:=k+1);try eassumption;try lia.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption.
    + eapply ASpPresSAU.presFA_trans;eassumption.
    + eapply ArmKitPA.mf_transA;eassumption || lia.
Qed.
End Driver.
