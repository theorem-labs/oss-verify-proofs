(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_V_stmts SAU_S06_VOP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_VOP_read SAU_VOP_dispatch SAU_VOP_short SAU_VOP_allocs SAU_VOP_unknown.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU ASpKitSAU A_minvA ASpKitFSAU ArmReadLemA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section Compose.
  Context {rc : runConstT}.
   
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Definition VOP_compose_stmtSAU : Prop :=
    SAU_VOP_short.V_short_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI ->
    SAU_VOP_allocs.V_allocs_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI ->
    SAU_VOP_read.V_head_stmtSAU librep hp AI ->
    SAU_VOP_dispatch.V_chk_prefix_stmtSAU librep hp AI ->
    SAU_VOP_unknown.V_unknown_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI ->
    (forall sub, 1 <= sub <= 7 -> SAU_V_stmts.V_check_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI sub) ->
    SAU_V_stmts.V_snap_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI ->
    SAU_S06_VOP.frag_VOP_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI.
  Lemma VOP_composeSAU : VOP_compose_stmtSAU.
  Proof.
    intros SH AL HD DP UK HC SN. unfold SAU_S06_VOP.frag_VOP_stmtSAU.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc SP FP MI SPR SINV DC DI ROOM FRM.
    destruct (Z.eq_dec (d_fe d) (d_pc d)) as [EQ|NE].
    { exact (SH F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc SP FP MI SPR SINV DC ROOM FRM EQ). }
    destruct (Z.eq_dec (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (d_prog d) (d_pc d)) 8) as [S8|N8].
    { exact (AL F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc SP FP MI SPR SINV DC ltac:(unfold SAU_V_stmts.aroomSAU; unfold SegBaseSA.vroomA in ROOM; destruct ROOM as (? & ? & ? & ? & ?); lia) FRM NE S8). }
    pose proof MI as (c0 & MC0). apply MemInvAc_iff in MC0. destruct MC0 as (LA0 & LBL0 & errv0 & _ & _ & WF0 & _).
    pose proof (vw_cur _ WF0) as CUR. set (sub := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (d_prog d) (d_pc d)) in *.
    set (d1 := sd_pc d (d_pc d + 1)).
    assert (DC1 : dconstSAU K d1) by (subst d1; unfold dconstSAU in *; dvcbnA; exact DC).
    assert (DI1 : dinv d1).
    { subst d1. destruct DI as [W L A H0 HB HID]. constructor; [destruct W; constructor; dvcbnA; try assumption; lia| exact L| exact A| exact H0| exact HB| exact HID]. }
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    assert (AR1 : SAU_V_stmts.aroomSAU d1) by (subst d1; unfold SAU_V_stmts.aroomSAU; dvcbnA; lia).
    assert (POST : forall m0 m1, presFA AI F (winFSAU F SPE) m0 m1 -> forall r st' RNG' ms',
      SAU_V_stmts.vpostSAU librep hp AI F SPE RNG s sv m1 r st' RNG' ms' -> SAU_V_stmts.vpostSAU librep hp AI F SPE RNG s sv m0 r st' RNG' ms').
    { intros m0 m1 PR r st' RNG' ms' (LE & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y20 & y22 & y24 & y28 & y29 & y30 & y31 & FR' & fc' & m' & EMS & FRM' & MI' & SPR' & PR'). split; [exact LE|].
      exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y20, y22, y24, y28, y29, y30, y31, FR', fc', m'. split; [exact EMS|]. split; [exact FRM'|]. split; [exact MI'|]. split; [exact SPR'|]. eapply presFA_trans; eassumption. }
    unfold dsl_vopD, fr_avail. apply ASpKitTDSAU.implMDA_pure_bindA. cbn [fst snd].
    replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
    unfold dsl_u8. apply ASpKitTDSAU.implMDA_pure_bindA. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia).
    cbn [fst snd]. fold sub d1. unfold DSL_VOP_SNAP, DSL_VOP_ALLOCS.
    replace (sub =? 8) with false by (symmetry; apply Z.eqb_neq; exact N8).
    apply A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut; [exact (HD F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc SP FP MI SPR DC NE)|].
    cbv zeta. fold sub. replace (sub =? 8) with false by (symmetry; apply Z.eqb_neq; exact N8).
    intros ms1 (mra & a3 & a4 & a5 & m1 & -> & MI1 & SPR1 & PR1 & SB). fold d1 in MI1. apply ExecF.evtF_done.
    eapply ImplAKit.implMDA_mono; [|exact (POST m m1 PR1)]. destruct (Z.eq_dec sub 0) as [S0|N0].
    - rewrite S0. cbn [Z.eqb]. cbv iota. exact (SN F K SPE RNG d1 st m1 s sv mra x5 x6 x7 (wz 8) (wz 0) a3 a4 a5 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc SP FP MI1 SPR1 SINV DC1 DI1 AR1 FRM).
    - replace (sub =? 0) with false by (symmetry; apply Z.eqb_neq; exact N0). cbv iota.
      assert (ROOMCHK : d_n_chk d1 + 1 < 2^63) by (subst d1; dvcbnA; lia). set (d2 := sd_n_chk d1 (d_n_chk d1 + 1)). unfold chk_enter, DslPrimD.modify, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.modifyD.
      apply ASpKitTDSAU.implMDA_pure_bindA. cbn [fst snd]. fold d2. apply A_zallocA.implMDA_prefix.
      eapply ExecF.evtF_cut; [apply (DP F K SPE RNG d1 st m1 s sv sub mra x5 x6 x7 (wz 8) a3 a4 a5 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc SP FP MI1 SPR1); [subst d1; dvcbnA; lia|lia]|].
      intros ms2 (m2 & -> & MI2 & SPR2 & PR2). fold d2 in MI2. apply ExecF.evtF_done.
      eapply ImplAKit.implMDA_mono; [|exact (POST m1 m2 PR2)].
      assert (DC2 : dconstSAU K d2) by (subst d2; unfold dconstSAU in *; dvcbnA; exact DC1).
      destruct (sub <=? 7) eqn:LE.
      + apply Z.leb_le in LE. pose proof (HC sub ltac:(lia)) as CK.
        eapply (CK F K SPE RNG d2 st m2 s sv); try eassumption; try reflexivity.
        * clear - DI1 ROOMCHK. subst d2. destruct DI1 as [W L A H0 HB HID]. constructor; [destruct W; constructor; dvcbnA; try assumption; lia|exact L|exact A|exact H0|exact HB|exact HID].
        * subst d2 d1. unfold SAU_V_stmts.aroomSAU. dvcbnA; lia.
        * subst d2 d1. dvcbnA; lia.
        * subst d2 d1 sub. dvcbnA; f_equal; lia.
      + apply Z.leb_gt in LE. eapply (UK F K SPE RNG d2 st m2 s sv sub); try eassumption; subst d2 d1; dvcbnA; lia.
  Qed.
End Compose.
