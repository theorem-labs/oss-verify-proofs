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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof SA_A28_proof SA_A29_proof SA_A39_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcReadTraceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadLookupAU GzipReadOperandsAU GetGzipAU.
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
Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Module ModelInput := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.
Module ModelByte := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation MD := (DslMonad.MD ModelA.PStateA AsanCtrl.aptr zt zobj).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_2 BoundedRunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16 H_bounded.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Section Inputs.
Variables (d:DS) (c:vmc).
Local Notation bs := (to_bytes (d_prog d)).
Definition size := (H_u16.u16_val c bs) mod 32769.
Definition after_size := sd_pc d (H_u16.u16_pc c bs).
Definition after_size_cells := set_pc c (H_u16.u16_pc c bs).
Definition flag := fst (FlagModel.flagD after_size).
Definition final := snd (FlagModel.flagD after_size).
Definition cells := dsl_flag_spec_r2.flag_vmc after_size_cells bs.
Definition arguments {T:Type} (body:N->bool->MD T) :=
  bindD (DslPrimD.dsl_bounded DslZlib.Lz 32768) (fun len=>bindD DslPrimD.dsl_flag (body len)).
Lemma evaluate hp pay cfg : vm_rel hp pay cfg d c -> dinv d ->
  (forall T (body:N->bool->MD T) s, arguments body d s = body (Z.to_N size) flag final s) /\
  ArmKitPA.mfSA 0 d final /\ dinv final /\ d_h final=d_h d /\ d_t final=d_t d /\ mv_h cells=mv_h c /\ 0<=size<=32768.
Proof.
  intros rel inv. pose proof (di_wf _ inv) as wf.
  destruct (SA_A05_proof_2.cursor16_model05 hp pay cfg d c rel wf) as (word & cursor & range).
  assert (draw:BoundedRunA.boundedDA 32768 d=(Z.to_N size,after_size)).
  { unfold BoundedRunA.boundedDA;rewrite word.
    change (((Z.to_N (H_u16.u16_val c bs) mod 32769)%N,after_size)=(Z.to_N size,after_size)).
    unfold size;rewrite Z2N.inj_mod by lia;reflexivity. }
  split.
  - intros T body s. unfold arguments,bindD,mbind. rewrite BoundedRunA.dsl_bounded_evalSA,draw.
    cbn [mret fst snd ITree.ebind ITree.bind]. rewrite FlagModel.dsl_flag_run;reflexivity.
  - assert (mf:ArmKitPA.mfSA 0 d after_size) by (apply SA_A29_proof.mf_sd_pc29;assumption || lia).
    assert (valid:dinv after_size).
    { apply SA_A28_proof.dinv_sd_pc28A;[exact inv|]. pose proof (vw_cur _ wf);lia. }
    split;[change 0 with (0+0);eapply ArmKitPA.mf_transA;[exact mf|apply FlagModel.flagD_mf;pose proof (vw_cur _ (di_wf _ valid));lia|lia|lia]|].
    split;[apply FlagModel.flagD_dinv;exact valid|].
    destruct (BoundedRunA.bounded_simA hp pay cfg 32768 d c rel wf) as (_ & rel' & wf' & _).
    rewrite draw in rel',wf'. cbn [snd] in rel',wf'.
    destruct (FlagModel.flag_sim hp pay cfg after_size after_size_cells rel' wf') as (_ & _ & _ & _ & _ & _ & handles & target & _).
    split;[exact handles|]. split;[exact target|]. split;[reflexivity|]. unfold size;pose proof (Z.mod_pos_bound (H_u16.u16_val c bs) 32769 ltac:(lia));lia.
Qed.
End Inputs.

Section Driver.
Context {rc:runConstT}.
Theorem select {T:Type} F FB R (d:DS) s m c sv
    (body:option (N*DslState.handle zobj)->N->bool->MD T) Q
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6:word) (fr:bvmap 5 word) fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d -> 0<zlength (d_prog d) -> frm0 fc ->
  (forall w n k p dx cx Rx mx fy frx (ry u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6:word),
    w=SA_A39_model.rd39_w d -> n=Z.of_N (SA_A39_model.rd39_b d) -> 0<=n<=32768 -> 0<=p<2^64 -> FP.fpk (ac_L F) R Rx -> fpA F Rx -> MemInvAc LR HP AI (arm_ctxA F FB) Rx dx s mx cx ->
    (exists lo mid,dframeA F FB lo mid sv mx) -> dfkA FB mx -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
    ArmKitPA.mfSA 0 d dx -> dinv dx -> frm0 fy -> d_h dx=d_h d -> d_t dx=d_t d ->
    (match w with None=>p=0 | Some (idx,e)=>exists g,ShadowGzipHandle.source dx cx idx e g p end) ->
    impl Rx (body w (Z.to_N n) k dx) s Q
      (MS (arm_regsSAU F FB (wz 2) ry (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 (wz (Z.b2z k)) b1 b2 b3 b4 b5 b6 b7
        s6 (wz n) (wz p) s9 (wz ShadowA.SHB) (wz (V_A F)) u3 u4 u5 u6) frx (if p=?0 then wz SAU_DEPI else wz (AddrAUS.f_dsl_step+9924)) fy None mx (seg_rom image))) ->
  impl R (bindD SA_A37_proof.mHG37 (fun w=>arguments (body w)) d) s Q
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 (wz ShadowA.SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz (SAU_ARM_ENTRY 39)) fc None m (seg_rom image)).
Proof.
  intros ok stack block len fp mem frame fake inv cursor live frm next.
  unfold bindD at 1. eapply ImplAKit.implMDA_bind.
  { eapply GzipGetcReadTraceAU.observe with (P:=fun w _=>w=SA_A39_model.rd39_w d).
    - intros sx. unfold SA_A37_proof.mHG37. rewrite SA_A39_model.rd39_run_hget. reflexivity.
    - eapply GzipReadLookupAU.handle;eassumption. }
  intros [w dx] sx Rx ms [after drawn]. cbn [fst snd] in after.
  destruct after as (fpk & state_eq & cursor_eq & p & fy & first & at_hget & frm' & fp' & mem' & frame' & fake' & pres & mf & inv' & address & found).
  cbn [fst snd] in state_eq,cursor_eq. subst sx dx. cbn [fst snd] in *.
  set (i:=if d_pc d <? d_fe d then d_pc d+1 else d_pc d) in *.
  set (dx:=sd_pc d i) in *. set (cx:=set_pc c i) in *.
  destruct at_hget as (ret & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & fr' & ->).
  pose proof mem' as (la & lb & er & _ & rel & wf & _).
  destruct (evaluate dx cx HP _ _ rel inv') as (eval & marks & valid & handles & target & words & count_range).
  cbn [fst snd]. unfold impl. rewrite (eval T (body w) s).
  eapply ITreeAU2.implF_evtF;[|intros current result;exact result].
  eapply (GzipReadOperandsAU.operands F FB Rx dx s cx sv p);try solve [eassumption|unfold dx;cbn;exact live].
  intros mx ry u0 b1 b2 b3 b4 b5 b6 b7 wn memory' real' fake'' held.
  pose proof mem as (la0 & lib0 & errno0 & _ & rel0 & wf0 & _).
  pose proof rel0 as (_ & _ & cursor0 & _ & end0 & _).
  pose proof (SA_A39_model.rd39_sim HP _ _ d c rel0 wf0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & value & _).
  assert (width:size dx cx=Z.of_N (SA_A39_model.rd39_b d)).
  { rewrite value. unfold size,dx,cx,i,SA_A39_model.rd39_c1,U_u8.u8_pc.
    unfold H_bounded.bounded_val. rewrite <-cursor0,<-end0;reflexivity. }
  apply ExecF.evtF_done. eapply (next w (size dx cx) (flag dx cx) p (final dx cx) (cells dx cx));try eassumption.
  - eapply ASpPresSAU.presFA_trans;eassumption.
  - change 0 with (0+0). eapply ArmKitPA.mf_transA;eassumption || lia.
  - destruct w as [[idx e]|];[|exact found]. destruct found as (g & pv & slot & n & kind & payload & selected & pointed).
    exists g. split;[exact pv|]. split;[exact slot|]. split;[exact n|]. split;[exact kind|]. split;[exact payload|].
    split;[now rewrite handles|]. unfold ShadowGzipHandle.pointers in *. rewrite words;exact pointed.
Qed.
End Driver.
