(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetcChoiceAU DriverAstrGetcLookupAU DriverAstrRepAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetcLookupAU DriverAstrGetcChoiceAU DriverAstrHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA A_hsiteS ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation LR := DriverAstrRepAU.rep.
Local Notation HP := LibRepA.hpA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation MD := (DslMonad.MD ModelA.PStateA AsanCtrl.aptr zt zobj).
Section Driver.
Context {rc:runConstT}.
Theorem select_state {T:Type} F FB R (d:DS) s m c sv
    (body:option (N*DslState.handle zobj)->N->MD T) Q
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6:word) (fr:bvmap 5 word) fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d ->
  d_pc d<=d_fe d -> 0<zlength (d_prog d) -> frm0 fc ->
  (forall w bit p dx cx Rx mx fy frx (ry u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6:word),
    0<=bit<2 -> 0<=p<2^64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx -> fpA F Rx -> MemInvAc LR HP AI (arm_ctxA F FB) Rx dx s mx cx ->
    (exists lo mid,dframeA F FB lo mid sv mx) -> dfkA FB mx ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
    ArmKitPA.mfSA 0 d dx -> dinv dx -> frm0 fy ->
    d_h dx=d_h d -> d_t dx=d_t d -> d_nbits dx=d_nbits d ->
    (match w with None=>p=0 | Some (i,e)=>exists g,ShadowGzipHandle.source dx cx i e g p end) ->
    let target:=if p=?0 then 0x3c1c else if bit=?0 then 0x17d8 else 0x314c in
    impl Rx (body w (Z.to_N bit) dx) s Q (MS (arm_regsSAU F FB (if p=?0 then wz 2 else wz bit) ry
      (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 (wz p) s7 s8 s9 (wz ShadowA.SHB) (wz (V_A F))
      u3 u4 u5 u6) frx (wz (AddrAUS.f_dsl_step+target)) fy None mx (seg_rom image))) ->
  impl R (bindD SA_A37_proof.mHG37 (fun w=>bindD (DslPrimD.dsl_choice 2) (body w)) d) s Q
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 (wz ShadowA.SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz (SAU_ARM_ENTRY 41)) fc None m (seg_rom image)).
Proof.
  intros ok stack block len fp mem frame fake inv limit live frm next.
  unfold bindD at 1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
  { eapply DriverAstrGetcLookupAU.handle;eassumption. }
  intros [w dx] sx Rx ms after. cbn [fst snd] in after.
  destruct after as (fpk & state_eq & cursor_eq & p & fy & first & at_hget & frm' & fp' & mem' & frame' & fake' & pres & mf & inv' & bound & found).
  cbn [fst snd] in state_eq,cursor_eq. subst sx dx. cbn [fst snd] in *.
  set (i:=if d_pc d <? d_fe d then d_pc d+1 else d_pc d) in *.
  set (dx:=sd_pc d i) in *. set (cx:=set_pc c i) in *.
  destruct at_hget as (ret & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & fr' & ->).
  set (b:=U_u8.u8_val cx (to_bytes (d_prog dx))). set (k:=U_u8.u8_pc cx). set (bit:=b mod 2).
  pose proof mem' as (la & lb & er & _ & rel & wf & _).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.u8_simA HP _ _ dx cx rel wf)) as model_byte.
  pose proof rel as (_ & _ & cur & _ & fe & _). pose proof (vw_cur _ wf) as cursor_bounds.
  pose proof (SA_A28_proof.choice_state28A dx cx cur fe) as model_cursor.
  assert (width:0<=b<256) by apply U_u8.u8_val_range.
  assert (selected:0<=bit<2) by (unfold bit;apply Z.mod_pos_bound;lia).
  assert (progress:d_pc dx<=k<=d_fe dx) by (unfold k;rewrite <-cur,<-fe;apply U_u8.u8_pc_mono;lia).
  assert (choice:forall ss,@DslPrimD.dsl_choice PStateA AsanCtrl.aptr zt zobj 2 dx ss=mret (Z.to_N bit,sd_pc dx k) ss).
  { intros ss. rewrite ArmKitM1SA.dsl_choice_runAg. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA.
    change (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA dx)=b) in model_byte.
    change (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA dx)=sd_pc dx k) in model_cursor.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA dx) as [byte state]. cbn in model_byte,model_cursor.
    subst byte state. unfold bit. rewrite Z2N.inj_mod by lia. reflexivity. }
  cbn [fst snd]. unfold impl,bindD,mbind. rewrite choice. cbn [mret fst snd].
  eapply ITreeAU2.implF_evtF;[|intros current result;exact result].
  eapply (DriverAstrGetcChoiceAU.select F FB Rx dx s first cx sv p);try solve [eassumption|unfold dx;cbn;exact live].
  intros mx ry u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 memory' fr_ok fk_ok pres'.
  apply ExecF.evtF_done. eapply (next w bit p (sd_pc dx k) (set_pc cx k));try eassumption;try reflexivity.
  - eapply ASpPresSAU.presFA_trans;eassumption.
  - apply (ArmKitPA.mf_transA 0 0 d dx _ mf);try lia. apply SA_A29_proof.mf_sd_pc29;lia.
  - apply SA_A28_proof.dinv_sd_pc28A;[exact inv'|lia].
Qed.
Theorem select {T:Type} F FB R (d:DS) s m c sv
    (body:option (N*DslState.handle zobj)->N->MD T) Q
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6:word) (fr:bvmap 5 word) fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d ->
  d_pc d<=d_fe d -> 0<zlength (d_prog d) -> frm0 fc ->
  (forall w bit p dx cx Rx mx fy frx (ry u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6:word),
    0<=bit<2 -> 0<=p<2^64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx -> fpA F Rx -> MemInvAc LR HP AI (arm_ctxA F FB) Rx dx s mx cx ->
    (exists lo mid,dframeA F FB lo mid sv mx) -> dfkA FB mx ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
    ArmKitPA.mfSA 0 d dx -> dinv dx -> frm0 fy ->
    (match w with None=>p=0 | Some (i,e)=>exists g,ShadowGzipHandle.source dx cx i e g p end) ->
    let target:=if p=?0 then 0x3c1c else if bit=?0 then 0x17d8 else 0x314c in
    impl Rx (body w (Z.to_N bit) dx) s Q (MS (arm_regsSAU F FB (if p=?0 then wz 2 else wz bit) ry
      (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 (wz p) s7 s8 s9 (wz ShadowA.SHB) (wz (V_A F))
      u3 u4 u5 u6) frx (wz (AddrAUS.f_dsl_step+target)) fy None mx (seg_rom image))) ->
  impl R (bindD SA_A37_proof.mHG37 (fun w=>bindD (DslPrimD.dsl_choice 2) (body w)) d) s Q
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 (wz ShadowA.SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz (SAU_ARM_ENTRY 41)) fc None m (seg_rom image)).
Proof.
  intros ok stack block len fp mem frame fake inv limit live frm next.
  eapply (select_state F FB R d s m c sv body Q ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 fr fc);
    try eassumption. intros. eapply next;eassumption.
Qed.
End Driver.
