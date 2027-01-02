(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSourceFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hgetN_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SourceFrameAU SharedCallsAU.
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

Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.

Section Get.
  Context {rc : runConstT}.
  Definition out_value (sold:word) (res:option (N*handle zobj)) :=
    match res with Some (_,e) => wz (h_n e) | None => sold end.
  Lemma cell F FB RNG (d:DS) s m c sv w :
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> fpA F RNG ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> DriverAstrSourceFrameAU.frame F FB sv m w ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.hgetN_siteSA.hgetN_cellSA (arm_ctxA F FB) RNG m (ac_s1 F) (ac_s1 F+104) w.
  Proof.
    intros OK ESP (RG & RSH & _) MC (_ & C).
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & er & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _).
    change (shz0 psegsAUS m (ac_sp F-ARM_STACK_A) ARM_STACK_A) in SZ0.
    pose proof OK as (A32 & LO & DEP & AB & HI & _ & _ & TOP & _).
    pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *.
    split;[exact C|]. split;[Z.div_mod_to_equations;lia|].
    split;[right;change (ac_sp (arm_ctxA F FB)) with (ac_sp F);lia|]. split.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.shz_sub;[eapply shz0_shz;[| |exact SZ0];lia|lia|lia|lia|lia].
    - split; eapply ExecF.rng_sub;[exact RG|lia|lia|exact RSH| |];
      rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; Z.div_mod_to_equations;lia.
  Qed.
  Definition post F FB RNG (d:DS) (s:PStateA) m c (sv:list word) (kind ret:Z) (sold:word) (rcw s6 s7 s8 s9 s10 s11:word)
     (w : option (N*handle zobj)) (d':DS) (s':PStateA) RNG' ms' :=
    let pc1:=if d_pc d <? d_fe d then d_pc d+1 else d_pc d in
    let c':=set_pc c pc1 in
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG' /\ s'=s /\ d'=sd_pc d pc1 /\
    exists (pv:Z) (fc':bv 32) (m':mem),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferContractAU.ret37 F FB rcw ret (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
      /\ frm0 fc' /\ fpA F RNG' /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG' d' s' m' c'
      /\ DriverAstrSourceFrameAU.frame F FB sv m' (out_value sold w) /\ dfkA FB m'
      /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
      /\ mfSA 0 d d' /\ dinv d' /\ 0<=pv<2^64
      /\ match w with None=> pv=0 | Some (i,e)=>(i<16)%N /\ e=nthN i (d_h d) h_empty /\ h_kind e=kind /\ h_p e<>None /\ hp (h_p e) pv /\ 0<pv /\ nthN i (pws c) 0=pv end.
  Lemma get F FB RNG (d:DS) (s:PStateA) m c (sv:list word) (kind ret:Z) (sold:word)
      (rcw t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (FR:bvmap 5 word) fc :
    ret_pc (wz ret)=wz ret -> actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
    length sv=13%nat -> fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    DriverAstrSourceFrameAU.frame F FB sv m sold -> dfkA FB m -> dinv d -> d_pc d<=d_fe d -> 0<zlength (d_prog d) -> In kind [K_RAW;K_ZBUF;K_DEF;K_INF;K_GZ;K_FD] -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (dsl_hget Lz kind d) s
      (fun r s' RNG' ms'=>post F FB RNG d s m c sv kind ret sold rcw s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB rcw (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz kind) (wz (ac_s1 F+104))
       a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RPC OK ESP BK LEN FP MC DF DK DI LE LP KIND FRM.
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as SITE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { unfold arm_regsSAU. eapply (DriverAstrCallsAU.get_handle (arm_ctxA F FB) RNG d s m c kind (ac_s1 F) (ac_s1 F+104) sold).
      - exact SITE.
      - exact FP.
      - exact MC.
      - exact LP.
      - exact KIND.
      - change (ac_sp (arm_ctxA F FB)) with (ac_sp F). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.hgetN_siteSA.HGETN_DEPTH_SA,ARM_STACK_A,SAU_DS_FRAME in *;lia.
      - change (ac_sp (arm_ctxA F FB)) with (ac_sp F). unfold SAU_DS_FRAME in *;lia.
      - exact (cell F FB RNG d s m c sv sold OK ESP FP MC DF). }
    intros [w d'] s' RNG' ms' (FK & PO).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.hgetN_siteSA.hgetN_postSA in PO. cbn [fst snd] in PO.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & EMS & ES & ED & MC' & A0R & FOUND & MU & WM & _).
    subst s' d'. rewrite RPC in EMS. set (pc1:=if d_pc d <? d_fe d then d_pc d+1 else d_pc d) in *.
    assert (MF1 : mfSA 0 d (sd_pc d pc1)) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A54_cl.mf_pc1_54 d LE).
    assert (DI1 : dinv (sd_pc d pc1)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep_dinv d _); [| exact LE| exact DI].
      unfold pc1. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A54_cl.hg_next54. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.u8D_prstep. }
    assert (FPA' : fpA F RNG').
    { first [change (fpA (arm_ctxA F FB) RNG') | idtac].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc; [exact SITE| exact MC'| exact FK| exact FP]. }
    assert (WR:rw_cells psegsAUS m' (ac_s1 F+104) [C8 (out_value sold w)]).
    { destruct w as [[i e]|];cbn [out_value] in *;tauto. }
    replace (ac_s1 F+104+8) with (ac_s1 F+112) in MU by lia.
    destruct (DriverAstrSourceFrameAU.keep_after F FB RNG d s m m' c sv sold (out_value sold w) 64 OK ESP BK LEN ltac:(lia) MC DK DF MU WM WR) as (DF' & DK' & PR').
    unfold post. cbn [fst snd]. cbv zeta. fold pc1.
    split;[exact FK|]. split;[reflexivity|]. split;[reflexivity|].
    exists (match w with Some (i,_)=>nthN i (pws c) 0 | None=>0 end),fc,m'.
    split;[rewrite EMS;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferContractAU.ret37,arm_regsSAU;do 16 eexists;reflexivity|].
    split;[exact FRM|]. split;[exact FPA'|]. split;[exact MC'|]. split;[exact DF'|]. split;[exact DK'|].
    split;[exact PR'|]. split;[exact MF1|]. split;[exact DI1|]. split;[exact A0R|]. destruct w as [[i e]|];intuition.
  Qed.
End Get.
