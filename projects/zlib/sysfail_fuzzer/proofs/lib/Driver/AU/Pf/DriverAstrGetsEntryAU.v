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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof SA_A43_proof SA_A29_proof SA_A28_proof SA_A05_proof_2
  GzipGetsOperandsA GzipGetsOneEntryA GzipGetsOneValueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrHandleAU DriverAstrBoundedAU RealOutFrameAU BufferContractAU
  GzipGetcReadTraceAU DriverAstrGetsCallAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation image := psegsAUS.
Local Notation io := AddrAUS.d_sc_io.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.

Section Entry.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition exit F FB R d m sv s6 s8 s9 s10 s11 item (dx:DS) sx Rx ms :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\ exists c fc mx,
    frm0 fc /\ fpA F Rx /\ MemInvAc lr hp AI (arm_ctxA F FB) Rx dx sx mx c /\
    (exists lo mid,dframeA F FB lo mid sv mx) /\ dfkA FB mx /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\ ArmKitPA.mfSA 0 d dx /\ dinv dx /\
    match item with
    | None => BufferContractAU.ret37 F FB (wz 2) SAU_DEPI (wz 1) s6 (wz 0) s8 s9 s10 s11 fc mx ms
    | Some (i,e,(out,g)) => exists p, ShadowGzipHandle.source dx c i e g p /\ gz_mode g=GZ_READ /\
        out=Some [0] /\ rw_cells image mx io [C1 (Z_to_bv 8 0)] /\
        BufferContractAU.ret37 F FB (wz 2) (AddrAUS.f_dsl_step+1140) (wz io) (wz 1) (wz p)
          (wz (FB+208)) s9 s10 s11 fc mx ms
    end.
Theorem enter F FB R d s m c sv ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists ll mid,dframeA F FB ll mid sv m) -> dfkA FB m -> dinv d ->
  d_pc d<=d_fe d -> 0<zlength (d_prog d) -> frm0 fc ->
  fst (GzipGetsOperandsA.length_arg d)=1%N -> GzipGetsOneEntryA.ordinary d ->
  implMDA R (GzipGetsOneEntryA.prefix resv d) s (fun r sx Rx ms=>exit F FB R d m sv s6 s8 s9 s10 (wz (V_A F)) (fst r) (snd r) sx Rx ms)
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr (wz (SAU_ARM_ENTRY 43)) fc None m (seg_rom image)).
Proof.
  intros ok stack fb len fp mem frame fake inv cursor live frm capacity ordinary.
  unfold GzipGetsOneEntryA.prefix,bindD at 1. eapply implMDA_bind.
  { eapply GzipGetcReadTraceAU.observe with (P:=fun w _=>w=fst (ArmKitM1SA.hgetDA K_GZ d)).
    - intros sy. unfold SA_A43_proof.mHG43. rewrite ArmKitM1SA.dsl_hget_runA. reflexivity.
    - eapply ITreeAU2.implF_evtF;[|intros now produced;exact produced].
      change (SAU_ARM_ENTRY 43) with (AddrAUS.f_dsl_step+1072). unfold arm_regsSAU.
      do 4 zstep. apply ExecF.evtF_done. eapply (DriverAstrHandleAU.get F FB R d s m c sv (AddrAUS.f_dsl_step+1088));try eassumption.
      apply bv_eq;vm_compute;reflexivity. }
  intros [w dx] sx Rx ms [selected drawn]. cbn [fst snd] in selected,drawn |- *.
  destruct selected as (grow & -> & -> & p & fx & first & at_hget & form & footprint & opened & frame2 &
    fake2 & pres2 & effect & inv2 & range & slot).
  set (i:=if d_pc d <? d_fe d then d_pc d+1 else d_pc d) in *.
  set (dx:=sd_pc d i) in *. set (cx:=set_pc c i) in *.
  destruct at_hget as (ra2 & j0 & j1 & j2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & j3 & j4 & j5 & j6 & fr2 & ->).
  pose proof opened as (la & lib & errno & _ & rel & wf & _).
  set (bs:=to_bytes (d_prog dx)) in *. set (off:=H_u16.u16_pc cx bs). set (v:=H_u16.u16_val cx bs) in *.
  destruct (SA_A05_proof_2.cursor16_model05 hp _ _ dx cx rel wf) as (word & bounds & width).
  change (0<=v<2^16) in width. change (d_pc dx<=off<=d_fe dx) in bounds.
  change (ArmKitM1SA.u16DA dx=(v,sd_pc dx off)) in word.
  assert (draw:ArmKitM1SA.boundedDA DslZlibS.SC_IO dx=(Z.to_N (v mod 32769),sd_pc dx off)).
  { unfold ArmKitM1SA.boundedDA. rewrite word. cbn [fst snd]. unfold DslZlibS.SC_IO.
    change ((Z.to_N v mod 32769)%N,sd_pc dx off) with ((Z.to_N v mod Z.to_N 32769)%N,sd_pc dx off).
    rewrite Z2N.inj_mod by lia. reflexivity. }
  change (fst (ArmKitM1SA.boundedDA DslZlibS.SC_IO dx)=1%N) in capacity.
  rewrite draw in capacity. apply (f_equal Z.of_N) in capacity. cbn [fst Z.of_N] in capacity.
  rewrite Z2N.id in capacity by (pose proof (Z.mod_pos_bound v 32769 ltac:(lia));lia).
  unfold implMDA,bindD at 1. unfold mbind at 1. unfold SA_A43_proof.mBD43. rewrite ArmKitM1SA.dsl_bounded_runA,draw.
  cbn [mbind mret ITree.ebind ITree.bind fst snd]. rewrite capacity. cbn [Z.to_N Z.of_N].
  eapply ITreeAU2.implF_evtF;[|intros now after;exact after].
  destruct (RealOutFrameAU.open_frame F FB sv first frame2) as (h & ll & mid & front & cell & back).
  unfold arm_regsSAU. do 4 zstep. eapply ExecF.evtF_cut.
  { eapply (DriverAstrBoundedAU.read 32768 F FB Rx dx s first cx sv h);try eassumption;unfold dx;cbn;lia. }
  intros ms (rb & q1 & q2 & q3 & q4 & q5 & q6 & q7 & mm & -> & pos & wn & mc & real & fk & cell' & keep).
  fold bs off v. change (32768+1) with 32769. rewrite capacity.
  replace (ret_pc _) with (pc 1104) by (apply bv_eq;vm_compute;reflexivity).
  set (dy:=sd_pc dx off) in *. set (cy:=set_pc cx off) in *.
  assert (inv3:dinv dy) by (apply SA_A28_proof.dinv_sd_pc28A;[exact inv2|pose proof (vw_cur _ (di_wf _ inv2));lia]).
  assert (mf:ArmKitPA.mfSA 0 d dy).
  { change 0 with (0+0). eapply ArmKitPA.mf_transA;[exact effect|apply SA_A29_proof.mf_sd_pc29;[lia|exact bounds]|lia|lia]. }
  assert (pre:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mm) by (eapply ASpPresSAU.presFA_trans;eassumption).
  destruct w as [[idx e]|].
  - destruct slot as (g & source). pose proof source as (positive & index & serial & kind & payload & table & mapped).
    pose proof (proj1 (ordinary idx e g (eq_sym drawn) payload)) as accepted.
    assert (source':ShadowGzipHandle.source dy cy idx e g p) by exact source.
    rewrite payload. apply ExecF.evtF_done.
    unfold bindD,mbind at 1. rewrite (GzipGetsOneValueA.model resv g dy s accepted).
    cbn [retD mret mbind ITree.ebind ITree.bind fst snd]. apply ITreeAU2.implF_ret_ok.
    destruct real as (low & middle & parent).
    pose proof (DriverAstrGetsCallAU.call resv F FB Rx dy s mm cy sv idx e g p low middle rb j0 j1 j2
      q1 q2 q3 q4 q5 q6 q7 s6 s8 s9 s10 (wz (V_A F)) j3 j4 j5 j6 fr2 fx
      ok stack fb len footprint mc parent fk inv3 source' accepted) as native.
    unfold implMDA in native. rewrite (GzipGetsOneValueA.model resv g dy s accepted) in native.
    cbn [retD mret] in native. eapply ExecF.evtF_mono;[exact native|].
    intros now (_ & _ & _ & last & -> & nul & mc' & df' & fk' & final). cbn [fst snd]. unfold exit.
    split;[exact grow|]. exists cy,fx,last. split;[exact form|]. split;[exact footprint|]. split;[exact mc'|].
    split;[now exists low,middle|]. split;[exact fk'|]. split;[eapply ASpPresSAU.presFA_trans;eassumption|].
    split;[exact mf|]. split;[exact inv3|]. exists p.
    split;[exact source'|]. split;[exact (proj1 accepted)|]. split;[reflexivity|]. split;[exact nul|].
    unfold BufferContractAU.ret37;repeat eexists.
  - subst p. zstep. if_false. zstep. apply ExecF.evtF_done,ITreeAU2.implF_ret_ok,ExecF.evtF_done. cbn [fst snd]. unfold exit.
    split;[exact grow|]. exists cy,fx,mm. split;[exact form|]. split;[exact footprint|]. split;[exact mc|].
    split;[exact real|]. split;[exact fk|]. split;[exact pre|]. split;[exact mf|]. split;[exact inv3|].
    unfold BufferContractAU.ret37,arm_regsSAU. repeat eexists.
Qed.
End Entry.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsOneModelA.

 
Section Operation.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition post F FB R d m sv r sx Rx ms :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\ arm_postSAU lr hp AI F FB 43%N d m sv (wz (ac_gp F)) (wz RATP_A) r sx Rx ms.

Theorem reduce F FB R d s m c sv ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists ll mid,dframeA F FB ll mid sv m) -> dfkA FB m -> dinv d ->
  d_pc d<=d_fe d -> 0<zlength (d_prog d) -> frm0 fc ->
  fst (GzipGetsOperandsA.length_arg d)=1%N -> GzipGetsOneModelA.accepted_selection d ->
  (forall idx e out g dx sx Rx ms,
    exit F FB R d m sv s6 s8 s9 s10 (wz (V_A F)) (Some (idx,e,(out,g))) dx sx Rx ms ->
    implMDA Rx (GzipGetsOneModelA.tail (Some (idx,e,(out,g))) dx) sx (post F FB R d m sv) ms) ->
  implMDA R (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 43%N d) s (post F FB R d m sv)
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr (wz (SAU_ARM_ENTRY 43)) fc None m (seg_rom image)).
Proof.
  intros ok stack fb len fp mem frame fake inv cursor live frm one accepts report.
  pose proof (GzipGetsOneModelA.ordinary d accepts) as ordinary.
  eapply (BufferContractAU.implMDA_ext37 R _ (bindD (GzipGetsOneEntryA.prefix resv) GzipGetsOneModelA.tail d)).
  { intros st. exact (GzipGetsOneModelA.operation resv d st one ordinary). }
  unfold bindD at 1. eapply implMDA_bind.
  { eapply enter with (c:=c);eassumption. }
  intros [item dx] sx Rx ms prefix. cbn [fst snd] in prefix |- *.
  destruct item as [[[idx e] [out g]]|];[apply report;exact prefix|].
  destruct prefix as (grow & cx & fx & mx & form & _ & mc & parent & fk & pres & mf & _ & at_exit).
  destruct at_exit as (rr & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & frx & ->).
  apply implMDA_ret,ExecF.evtF_done. unfold post. split;[exact grow|].
  destruct parent as (low & middle & parent).
  exists rr,u0,u1,u2,(wz 1),b1,b2,b3,b4,b5,b6,b7,s6,(wz 0),s8,s9,s10,(wz (V_A F)),u3,u4,u5,u6,frx,fx,mx,low,middle.
  split;[reflexivity|]. split;[exact form|]. split;[unfold DslState.DSL_SKIP;lia|].
  split;[now exists cx|]. split;[exact parent|]. split;[exact fk|]. split;[exact pres|].
  eapply SA_A37_proof.mf_arm_frame37;[exact mf|lia].
Qed.
End Operation.
