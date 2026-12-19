(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst PropExec MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof SA_A28_proof SA_A29_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA RTlsA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadLookupA GzipFreadOperandsA GetGzipA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA A_hsiteS ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Module ModelInput := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.
Module ModelByte := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation MD := (DslMonad.MD ModelA.PStateA AsanCtrl.aptr zt zobj).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadInputs.
Module I := GzipFreadInputs.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Section Driver.
Context {rc:runConstT}.
Theorem select {T:Type} F FB R (d:DS) s m c sv
    (body:option (N*DslState.handle zobj)->N->N->bool->MD T) Q
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6:word) (fr:bvmap 5 word) fc :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d -> 0<zlength (d_prog d) -> frm0 fc ->
  (forall w byte count overflow p dx cx Rx mx fy frx (ry u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6:word),
    0<=byte<256 -> 0<=count<65536 -> 0<=p<2^64 -> FP.fpk (ac_L F) R Rx -> fpA F Rx -> MemInvAc LR HP AI (arm_ctxA F FB) Rx dx s mx cx ->
    (exists lo mid,dframeA F FB lo mid sv mx) -> dfkA FB mx -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx ->
    ArmKitPA.mfSA 0 d dx -> dinv dx -> frm0 fy -> d_h dx=d_h d -> d_t dx=d_t d ->
    (match w with None=>p=0 | Some (idx,e)=>exists g,ShadowGzipHandle.source dx cx idx e g p end) ->
    impl Rx (body w (Z.to_N (byte mod 17)) (Z.to_N (count mod 4097)) overflow dx) s Q
      (MS (arm_regsSA F FB (wz 2) ry (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 (wz (Z.b2z overflow)) b1 b2 b3 b4 b5 b6 b7
        (wz p) s7 (wz (byte mod 17)) (wz count) s10 (wz ShadowA.SHB) u3 u4 u5 u6) frx (if p=?0 then wz SA_DEPI else wz (AddrAS.f_dsl_step+0x3134)) fy None mx (seg_rom image))) ->
  impl R (bindD SA_A37_proof.mHG37 (fun w=>I.arguments (body w)) d) s Q
    (MS (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      (wz FB) s7 s8 s9 s10 (wz ShadowA.SHB) t3 t4 t5 t6) fr (wz (SA_ARM_ENTRY 40)) fc None m (seg_rom image)).
Proof.
  intros ok stack block len fp mem frame fake inv cursor live frm next.
  unfold bindD at 1. eapply ImplAKit.implMDA_bind.
  { eapply GzipFreadLookupA.handle;eassumption. }
  intros [w dx] sx Rx ms after. cbn [fst snd] in after.
  destruct after as (fpk & state_eq & cursor_eq & p & fy & first & at_hget & frm' & fp' & mem' & frame' & fake' & pres & mf & inv' & address & found).
  cbn [fst snd] in state_eq,cursor_eq. subst sx dx. cbn [fst snd] in *.
  set (i:=if d_pc d <? d_fe d then d_pc d+1 else d_pc d) in *.
  set (dx:=sd_pc d i) in *. set (cx:=set_pc c i) in *.
  destruct at_hget as (ret & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & fr' & ->).
  pose proof mem' as (la & lb & er & _ & rel & wf & _).
  destruct (I.evaluate dx cx HP _ _ rel inv') as (eval & marks & valid & handles & target & words & byte_range & count_range).
  cbn [fst snd]. unfold impl. rewrite (eval T (body w) s).
  eapply ITreeAU2.implF_evtF;[|intros current result;exact result].
  eapply (GzipFreadOperandsA.operands F FB Rx dx s cx sv p);try solve [eassumption|unfold dx;cbn;exact live].
  intros mx ry u0 b1 b2 b3 b4 b5 b6 b7 wb wn memory' real' fake'' held.
  apply ExecF.evtF_done. eapply (next w (I.byte dx cx) (I.count dx cx) (I.overflow dx cx) p (I.final dx cx) (I.cells dx cx));try eassumption.
  - eapply ASpPresSA.presFA_trans;eassumption.
  - change 0 with (0+0). eapply ArmKitPA.mf_transA;eassumption || lia.
  - destruct w as [[idx e]|];[|exact found]. destruct found as (g & pv & slot & n & kind & payload & selected & pointed).
    exists g. split;[exact pv|]. split;[exact slot|]. split;[exact n|]. split;[exact kind|]. split;[exact payload|].
    split;[now rewrite handles|]. unfold ShadowGzipHandle.pointers in *. rewrite words;exact pointed.
Qed.
End Driver.
