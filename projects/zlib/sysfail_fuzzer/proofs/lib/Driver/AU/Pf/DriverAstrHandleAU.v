(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS AFpZoneSAU LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hget0_siteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A54_cl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU HgetCallAU SAU_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU LiteralDataAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzEntA LibRepA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_note.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrQueryAU.
Section Get.
  Context {rc : runConstT}.
  Definition post F FB RNG (d:DS) (s:PStateA) m c (sv:list word) (ret:Z) (rcw s6 s7 s8 s9 s10 s11:word)
     (w : option (N*handle zobj)) (d':DS) (s':PStateA) RNG' ms' :=
    let pc1:=if d_pc d <? d_fe d then d_pc d+1 else d_pc d in
    let c':=set_pc c pc1 in
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG' /\ s'=s /\ d'=sd_pc d pc1 /\
    exists (pv:Z) (fc':bv 32) (m':mem),
      BufferContractAU.ret37 F FB rcw ret (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
      /\ frm0 fc' /\ fpA F RNG' /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG' d' s' m' c'
      /\ (exists ll mid,dframeA F FB ll mid sv m') /\ dfkA FB m'
      /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
      /\ mfSA 0 d d' /\ dinv d' /\ 0<=pv<2^64
      /\ match w with None=> pv=0 | Some (i,e)=>exists g, ShadowGzipHandle.source d' c' i e g pv end.
  Lemma get F FB RNG (d:DS) (s:PStateA) m c (sv:list word) (ret:Z)
      (rcw t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (FR:bvmap 5 word) fc :
    ret_pc (wz ret)=wz ret -> actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
    length sv=13%nat -> fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    (exists ll mid,dframeA F FB ll mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d -> 0<zlength (d_prog d) -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (SA_A37_proof.mHG37 d) s
      (fun r s' RNG' ms'=>post F FB RNG d s m c sv ret rcw s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB rcw (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 5) (wz 0)
       a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RPC AOK ESP BK LSV FPA MC (lo & mid & DF) DK DI LE LP FRM.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & _ & _ & _).
    pose proof (SAU_A54_cl.v_below_s1_54 F AOK ESP) as VB.
    assert (LRm : exists ps LA LBL, librep m d ps LA LBL).
    {  
      destruct MC as (LA & LBL & errv & MO).
      pose proof MO as (_ & _ & _ & _ & _ & _ & LR & _).
      do 3 eexists. exact LR. }
    unfold SA_A37_proof.mHG37.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { unfold arm_regsSAU.
      eapply (DriverAstrQueryAU.handle (arm_ctxA F FB) RNG d s m c OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ (ac_s1 F)).
      - exact SITE.
      - exact FPA.
      - exact MC.
      - exact LP.
      - cbn. tauto.
      - unfold arm_ctxA, push_fkA. cbn [ac_sp]. unfold ARM_STACK_A, SAU_DS_FRAME in *. lia.
      - unfold arm_ctxA, push_fkA. cbn [ac_sp]. unfold SAU_DS_FRAME in *. lia. }
     
    intros [w d'] s' RNG' ms' (FK & PO).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.hget0_siteSAU.hget0_postSAU in PO.
    cbn [fst snd] in PO.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & EMS & ES & ED & MC' & A0R & FOUND & MU & WM & PRW).
    cbn [fst snd] in *. subst s' d'.
    rewrite RPC in EMS.
    set (pc1 := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in *.
    assert (MF1 : mfSA 0 d (sd_pc d pc1)) by exact (SAU_A54_cl.mf_pc1_54 d LE).
    assert (DI1 : dinv (sd_pc d pc1)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep_dinv d _); [| exact LE| exact DI].
      unfold pc1. rewrite SAU_A54_cl.hg_next54. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.u8D_prstep. }
    assert (FPA' : fpA F RNG').
    { first [change (fpA (arm_ctxA F FB) RNG') | idtac].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc; [exact SITE| exact MC'| exact FK| exact FPA]. }
    assert (DF' : dframeA F FB lo mid sv m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA; [exact LSV| exact DF| exact MU| exact WM|].
      change (V_A (arm_ctxA F FB)) with (V_A F). cbn [disjoint_from fst snd].
      repeat (split; [lia|]); exact I. }
    assert (DK' : dfkA FB m') by exact (SAU_A54_cl.dfk_client54 librep hp AI F FB RNG d s m m' c AOK BK MC DK PRW).
    assert (PR' : presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA; [| exact PRW]. intros a H. unfold winArmSAU. right. exact H. }
    unfold post. cbn [fst snd]. cbv zeta. fold pc1.
    split; [exact FK|]. split; [reflexivity|]. split; [reflexivity|].
    destruct w as [[i e]|]; cbn [fst] in EMS,A0R,FOUND |- *.
    - destruct FOUND as (SL & EE & HK & HPN & HPV & PV0). destruct LRm as (ps & LA & LBL & LRm).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzEntA.gz_entA librep hp DriverAstrRepAU.kinds m d ps LA LBL i e LRm DI SL EE HK HPN) as ((g & HG) & HN).
      exists (nthN i (pws c) 0),fc,m'. split;[rewrite EMS;unfold BufferContractAU.ret37,arm_regsSAU;do 16 eexists;reflexivity|].
      split;[exact FRM|]. split;[exact FPA'|]. split;[exact MC'|]. split;[exists lo,mid;exact DF'|]. split;[exact DK'|].
      split;[exact PR'|]. split;[exact MF1|]. split;[exact DI1|]. split;[exact A0R|]. exists g.
      unfold ShadowGzipHandle.source. split;[lia|]. split;[exact SL|]. split;[exact HN|]. split;[exact HK|].
      split;[exact HG|]. split;[rewrite SAU_A54_cl.hg_dh54;symmetry;exact EE|reflexivity].
    - exists 0,fc,m'. split;[rewrite EMS;unfold BufferContractAU.ret37,arm_regsSAU;do 16 eexists;reflexivity|].
      split;[exact FRM|]. split;[exact FPA'|]. split;[exact MC'|]. split;[exists lo,mid;exact DF'|]. split;[exact DK'|].
      split;[exact PR'|]. split;[exact MF1|]. split;[exact DI1|]. split;[exact A0R|reflexivity].
  Qed.
  Definition query_payload (w:option (N*handle zobj)) : option (N*Z*GzStateS.gzst) :=
    match w with
    | Some (i,e) => match h_p e with Some (ZO_gz g) => Some (i,h_n e,g) | _ => None end
    | None => None
    end.
  Lemma query RNG (d:DS) s Q1 ms :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (SA_A37_proof.mHG37 d) s Q1 ms ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (ArmsGzqS.gzq_handle d) s
      (fun q s' R st => exists w, fst q=query_payload w /\ Q1 (w,snd q) s' R st) ms.
  Proof.
    intro H. unfold ArmsGzqS.gzq_handle. eapply BufferContractAU.implMDA_bindD37;[exact H|].
    intros w d' s' R ms' P. apply (BufferContractAU.implMDA_run37 R _ (fun x:DS=>(query_payload w,x))).
    - intros s0. unfold query_payload. destruct w as [[i e]|];[destruct (h_p e) as [obj|];[destruct obj|] |];reflexivity.
    - apply ExecF.evtF_done. exists w. exact (conj eq_refl P).
  Qed.
End Get.
