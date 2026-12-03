(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewSpillAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require stage_siteSA_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DsFrameSAU ASpPresSAU AFpZoneSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS A_keepWA A_hgetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A16_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_hsiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A16_walk SAU_A22_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A16_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StageCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
Local Notation wz z := (Z_to_bv 64 z).

 

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A22_proof SAU_A22_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewSpillAU SyncSpillAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import InitMem.
Local Open Scope Z_scope.
Section Stage.
 Context {rc:runConstT}.
 Variables (RESV:list (Z*Z)).
 Local Notation AI:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
 Local Notation librep:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
 Local Notation hp:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
  Lemma stage :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.stage_siteSA_stmt librep hp AI ->
    ST22_stmt RESV librep hp AI.
  Proof.
    intros SITE F FB RNG d0 d s orig c sv scin pv entryra t0 t1 t2 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 FR fc
           CTX original RM FRM SDR oldptr PV.
    destruct CTX as (AOK & ESP & BK & LSV & AR).
    pose proof (conj AOK (conj ESP (conj BK LSV))) as context.
    set (m:=write_to_mem orig (wa (ac_s1 F+88)) (le8(wz (V_A F)))).
    destruct (DriverAstrDeflateNewSpillAU.cell F FB RNG d s orig c sv 88 context original ltac:(lia)) as (sp0 & al & mi & writable & range & _).
    destruct (DriverAstrDeflateNewSpillAU.store F FB RNG d s orig c sv 88 (wz(V_A F)) context original ltac:(lia)) as (ST & pres0 & pin & mu0 & wm0).
    fold m in ST,pres0,pin,mu0,wm0.
    eapply implMDA_prefix22. unfold arm_regsSAU. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SyncSpillAU.stage _ RNG orig FR fc (ac_s1 F));
      [exact sp0|exact al|exact mi|exact writable|exact range|].
    apply ExecF.evtF_done.
    assert (SDC:rw_cells psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [C8(wz scin)]).
    { eapply rw_cells_transport;[exact oldptr|exact mu0|exact wm0|];cbn [disjoint_from cells_size csize];split;[|exact I].
      pose proof AOK as (_ & floor & depth & _);pose proof (@ATOP_lo rc);unfold ATOP_MIN,ARM_STACK_A,SAU_DS_FRAME in *;lia. }
    destruct ST as (FPA & MC & (lo & mid & DF) & DK).
    pose proof MC as MO0. apply MemInvAc_iff in MO0. destruct MO0 as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    pose proof (actx_site_pushA F FB AOK BK) as ASITE.
    pose proof (actx_okA_site F AOK) as AS0.
    pose proof AS0 as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB & _).
    pose proof (v_below16 F AS0) as VLO.
    destruct RM as (AR0 & GZ0 & MF & DI).
    assert (bounds:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi<=scin /\ scin+8192<=ac_lo F).
    { pose proof MO as (_ & _ & _ & _ & scratch & _).
      destruct scratch as (_ & _ & _ & _ & la0 & p1 & p2 & p3 & p4 & a1 & a2 & a3 & scratch4 & _ & _ & _ & layout & c1 & _).
      assert (inside:In (p1,a1,8208%Z) (ac_lb (arm_ctxA F FB)++LA++LBL)) by (apply in_or_app;right;apply in_or_app;left;rewrite layout;apply in_or_app;right;cbn;tauto).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ HP inside) as (ab & _ & hi). change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk a1 (a1+8208)) in ab;change (a1+8208<=ATOP) in hi.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ ab) as (img & _). pose proof (@ATOP_hi rc). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_C8_eqHA _ _ _ _ SDC c1) as eqw.
      apply (f_equal bv_unsigned) in eqw;rewrite !MState.unsigned_lit in eqw by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in img;lia);unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in img;lia. }
    destruct bounds as [SDI SDL].
    assert (PLP : 0 < zlength (d_prog d)).
    { pose proof AR0 as (_ & P0). rewrite (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_progA _ _ _ MF).
      exact P0. }
    assert (CAP : Z.of_N (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.scr_capA 0) = 8192) by reflexivity.
    assert (SCD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (SCD0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (STK1 : ac_sp (arm_ctxA F FB) - ARM_STACK_A + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.STAGE_DEPTH_A
                   <= ac_s1 F).
    { change (ac_sp (arm_ctxA F FB)) with (ac_sp F).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.STAGE_DEPTH_A, ARM_STACK_A, SAU_DS_FRAME in *. lia. }
    assert (STK2 : ac_s1 F <= ac_sp (arm_ctxA F FB) - SAU_DS_FRAME) by (change (ac_sp (arm_ctxA F FB)) with (ac_sp F); lia).
    assert (STK3 : ac_s1 F mod 16 = 0).
    { clear - A32 ESP. unfold SAU_DS_FRAME in ESP. rewrite ESP in A32. Z.div_mod_to_equations. lia. }
    assert (SLO : ac_lo F + 8192 <= ac_s1 F) by (unfold ARM_STACK_A, SAU_DS_FRAME in *; lia).
    assert (RPE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc (wz SAU22_RET_STAGE) = wz SAU22_RET_STAGE).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even; unfold SAU22_RET_STAGE;
        [split; [apply Z.leb_le| apply Z.ltb_lt] | apply Z.eqb_eq]; vm_compute; reflexivity. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { exact (SITE (arm_ctxA F FB) RNG d s m c LA LBL errv (ac_s1 F) scin 0%nat K_ZBUF FR fc
               (wz SAU22_RET_STAGE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
               a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz pv) s8 (wz SAU22_STATICS) s9 s10 (wz (V_A F))
               t3 t4 t5 t6
               ASITE FPA MO DI PLP ltac:(lia) SDC ltac:(lia) (or_intror eq_refl) STK1 STK2 STK3). }
    intros [inb d'] s' RNG' ms' POST.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.stageA_post in POST. cbv beta iota zeta in POST.
    destruct POST as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & c'
                      & EMS & ES & FPLE & MO' & EMH & EMA & ED' & PCR & DI' & LEN & FB8 & BY & MU & WM & PR).
    subst ms' s'. rewrite CAP in LEN, MU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.stageWA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.STAGE_DEPTH_A in MU.
    change (V_A (arm_ctxA F FB)) with (V_A F) in MU.
    assert (FPK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG')
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_of_le _ _ _ FPLE).
    assert (FPA' : fpA (arm_ctxA F FB) RNG').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc; [exact ASITE| exact MC| exact FPK| exact FPA]. }
    cbn [fst snd]. unfold st_post22.
    split; [exact FPK|].
    exists fc, m', c'.
    split.
    { unfold ret22. exists (wz SAU22_RET_STAGE), y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR.
      rewrite RPE. reflexivity. }
    split; [exact FRM|].
    split.
    { split; [exact FPA'|]. split.
      { apply MemInvAc_iff. exists LA, LBL, errv. exact MO'. }
      split.
      { exists lo, mid. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA;
          [exact LSV| exact DF| exact MU| exact WM|].
        unfold SAU_V_SIZE in VLO. cbn [disjoint_from].
        repeat split; first [ exact I | (left; lia) | (right; lia) ]. }
      eapply dfk_pres16; [exact AOK| exact HP| exact PR| exact DK]. }
    split;[unfold pws;now rewrite EMH|]. split;[rewrite ED';destruct d;reflexivity|].
    split.
    { eapply presFA_trans22;[exact pres0|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken;[exact PR|];intros a ha;right;exact ha. }
    split.
    { split;[exact AR0|];split;[exact GZ0|];split;[rewrite ED';apply mf_stage16;[exact MF|exact PCR]|exact DI']. }
    split;[|split;[exact BY|];split;[exact FB8|];split;[exact LEN|];
      eapply rw_cells_transport;[exact pin|exact MU|exact WM|];
      unfold SAU_V_SIZE in VLO;cbn [disjoint_from cells_size csize];repeat split;first [exact I|left;lia|right;lia]].
    eapply rw_cells_transport; [exact SDC| exact MU| exact WM|].
    lazymatch goal with |- disjoint_from _ _ ?n => let v := eval vm_compute in n in change n with v end.
    unfold SAU_V_SIZE in VLO. cbn [disjoint_from].
    repeat split; first [ exact I | (left; lia) | (right; lia) ].
  Qed.

End Stage.
