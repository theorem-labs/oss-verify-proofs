(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes Mem Frame MState Exec Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsDef2S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiSymLoU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv PA_supd ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require deflateSetDictionary_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import deflateReset_siteOSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Module DSP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.deflateSetDictionary_siteOSU_proof.

Section DresetSiteSUProof.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Hypothesis LRSD : LR_SLOT_DEF_lawSU librep srep_def.
  Hypothesis LRBK : LR_BLKS_lawSU librep.
  Hypothesis LRZT : LR_ZTINV_lawSU librep.
  Hypothesis LRHS : LR_HP_SOME_lawSU hp.
  Hypothesis LRHN : LR_HP_NZ_lawSU hp.
  Hypothesis LRZS : LR_ZSTRM_lawSU librep.
  Hypothesis ZD2 : zd_lib2DU srep_def trep.

  Lemma dres_body : deflateReset_siteOSU_stmt librep hp.
  Proof.
    unfold deflateReset_siteOSU_stmt, dreset_postOSU.
    intros F sp frame d st m c slot z ds hnv x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK MC3 FRM3 FRB SP16 SPL DEP DI3 DBLK SLT NTH3 RAE FRM2.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, DEFLATERESET_DEPTH_SU, SU_DS_FRAME in *.
    pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CB3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23
                       & IB33 & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZ3). lazymatch type of GZ3 with _ /\ _ => destruct GZ3 as [GZ3 ASTRm] | _ => idtac end.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as NDL.
    assert (NDAL : List.NoDup (map blk_id (LA3 ++ LBL3))) by (pose proof NDL as N0; rewrite map_app in N0; apply NoDup_app_remove_l in N0; exact N0).
    assert (NDL3 : List.NoDup (map blk_id LBL3)) by (pose proof NDAL as N0; rewrite map_app in N0; apply NoDup_app_remove_l in N0; exact N0).
     
    assert (NTHp : h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite NTH3; reflexivity).
    destruct (LRSD m d (pws c) LA3 LBL3 slot z ds LR3 SLT NTHp (ex_intro _ st (ex_intro _ (ac_lb F) HP3))) as (HA3 & SREP3 & CLOSE).
    set (pv := nthN slot (pws c) 0) in *.
    destruct (LRZS m d (pws c) LA3 LBL3 slot (ZO_def z ds) LR3 SLT NTHp (or_introl (ex_intro _ z (ex_intro _ ds eq_refl))))
      as (sp_ & A_ & t_ & INsb & EPV & SBT).
    assert (INsbL : In (sp_, A_, t_) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arena _ _ INsb)).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 INsbL) as (QB1 & QB2 & QB3 & QB4 & QB5). cbn in QB1, QB2, QB3, QB4, QB5.
    assert (PVP : 0 < pv < 2^64) by lia.
    destruct (LRBK m d (pws c) LA3 LBL3 LR3) as [PERM3 LREL3].
    pose proof (proj2 (di_ids _ DI3)) as ND3.
    set (L3 := LibBlkMap.bmap (d_blocks d) LBL3) in *.
    set (XL := fun a => Spec.D17b.DslSpec.LibRepP.fp_strm pv a \/ Spec.D17b.DslSpec.LibRepP.fp_blks L3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a).
    assert (XDOM : libdom LA3 LBL3 XL).
    { intros a [Fs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      - right. exists (sp_, A_, t_). split; [exact INsb|]. unfold Spec.D17b.DslSpec.LibRepP.fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs. cbn. lia.
      - left. exists blk0. split; [eapply LibBlkMap.bmap_In; exact Hblk0| exact R0]. }
    assert (XH : forall a, XL a -> a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a)).
    { intros a Xa. destruct (XDOM a Xa) as [(b & Hb & Hr)|(b & Hb & Hr)].
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & R2 & R3 & R4 & R5). lia.
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; right; apply in_or_app; left; exact (In_lib_arena _ _ Hb))) as (R1 & R2 & R3 & R4 & R5). lia. }
    assert (NXF : forall a, ac_lo F <= a -> ~ XL a) by (intros a Ha X; pose proof (XH a X); lia).
     
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:ER.
    assert (EBLK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds)
      by exact (ZArmsDef2S.def_blks_of_bk _ _ (ZArmsDef2S.reset_bk true ds (mkZCall [] 0 z) ds' zr ER)).
    assert (GZH : ds_gzhead ds' = ds_gzhead ds \/ ds_gzhead ds' = 0) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp.A_deffU.reset_any_gzhead true _ _ _ _ ER).
    assert (HOK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.def_hdr_ok (d_t d) hnv ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.def_hdr_ok (d_t d) hnv ds').
    { intros D. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp.A_deffU.dho_reset_m _ _ ds (mkZCall [] 0 z) D) as X. rewrite ER in X. exact X. }
     
    assert (USP : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; lia).
    assert (ZDPRE : zd_pre m (ac_lo F) (Z_to_bv 64 sp) x1 fc).
    { unfold zd_pre. rewrite USP. split; [exact MEMI3|]. split; [exact (proj1 (stk_split psegsUS _ _ sp _ ST3 ltac:(lia)))|].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_STACK_U; lia|]. split; [exact SP16|]. split; [exact RAE| exact FRM2]. }
    assert (SIV3 : Forall (fun iv : Z * Z => 0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= AddrUS.img_lo \/ AddrUS.img_hi <= fst iv))
                     (strm_ivls L3 pv ds)).
    { unfold strm_ivls. constructor.
      + cbn [fst snd]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZSTRM_SIZE. lia.
      + apply DSP.blk_ivls_forallO. intros b blk Hb E.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; right; apply in_or_app; right; eapply LibBlkMap.bmap_In; exact E)) as (R1 & R2 & R3 & R4 & R5).
        cbn [fst snd]. lia. }
    assert (SAP : stk_apart L3 pv ds (ac_lo F) (Z_to_bv 64 sp)).
    { unfold stk_apart. rewrite USP. eapply Forall_impl; [| exact SIV3]. intros [l h] (H1 & H2 & H3). cbn [fst snd] in *. right. lia. }
    unfold wz.
    eapply evt_cut.
    { eapply (zd2_reset _ _ ZD2 L3 HA3 m FR fc _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _ (ac_lo F) pv z ds);
        [ exact SREP3 | exact ZDPRE | exact SAP | exact UR3 | exact CE
        | pose proof (Forall_inv SIV3) as H0; cbn [fst snd] in H0; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZSTRM_SIZE in H0; lia ]. }
    intros ms4 PO4. rewrite ER in PO4. cbn beta iota in PO4.
    destruct PO4 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc4 & m4 & -> & FRM4 & RCR & MU34 & WM34 & MI4 & ST4 & SREP4).
    rewrite USP in MU34, ST4.
    apply evt_done. cbv beta iota.
     
    pose proof NTH3 as NTH3n. rewrite nthN_nth in NTH3n.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (WIV : Forall (fun iv : Z * Z => (fst iv = ac_lo F /\ snd iv = sp)
                    \/ (exists b, In b (ac_lb F ++ LA3 ++ LBL3) /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b))
                  (strm_ivls L3 pv ds ++ [(ac_lo F, sp)])).
    { apply Forall_app. split.
      - unfold strm_ivls. constructor.
        + right. exists (sp_, A_, t_). split; [exact INsbL|]. cbn. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZSTRM_SIZE. lia.
        + apply Forall_forall. intros iv Hiv. destruct (DSP.blk_ivls_inv _ _ _ Hiv) as (b & blk & Hb & Eb & ->).
          right. exists blk. split; [apply in_or_app; right; apply in_or_app; right; eapply LibBlkMap.bmap_In; exact Eb| cbn [fst snd]; lia].
      - constructor; [left; cbn [fst snd]; split; reflexivity| constructor]. }
    assert (HP4 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m4).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof st _ m m4 _ HP3 MU34 WM34).
      eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|X]; [left; rewrite X1; exact CE| right; right; exact X]. }
    assert (OFFIMG : Forall (fun iv : Z * Z => snd iv <= AddrUS.img_lo \/ AddrUS.img_hi <= fst iv) (strm_ivls L3 pv ds ++ [(ac_lo F, sp)])).
    { eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|(b & Hb & X1 & X2)].
      - right. rewrite X1. lia.
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb) as (R1 & R2 & R3 & R4 & R5).
        destruct R5 as [R5|R5]; [left| right]; lia. }
    assert (BELOWSP : Forall (fun iv : Z * Z => snd iv <= sp) (strm_ivls L3 pv ds ++ [(ac_lo F, sp)])).
    { eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|(b & Hb & X1 & X2)].
      - rewrite X2. lia.
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb) as (R1 & R2 & R3 & R4 & R5). lia. }
    assert (ERR4 : rw_cells psegsUS m4 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { eapply rw_cells_transport; [exact ERR3| exact MU34| exact WM34|]. apply DSP.disj_off_img6; [exact OFFIMG| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (AUX4 : rauxv_ok m4 (ac_ab F)).
    { eapply (rauxv_ok_frame m m4 (ac_ab F) _ AUX3 MU34 WM34).
      eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|(b & Hb & X1 & X2)]; unfold RAUXV_CELL.
      - rewrite X1, X2. lia.
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb) as (R1 & R2 & R3 & R4 & R5). lia. }
    assert (ST4' : stk psegsUS m4 (ac_lo F) (ac_sp F)).
    { apply (stk_merge psegsUS m4 (ac_lo F) sp (ac_sp F)); [exact ST4| |lia].
      apply (stk_transport_disjoint psegsUS _ m m4 sp (ac_sp F) (proj2 (stk_split psegsUS _ _ sp _ ST3 ltac:(lia))) MU34 WM34).
      apply DSP.disj_below. exact BELOWSP. }
    assert (PR34 : rpres (ac_lb F ++ LA3 ++ LBL3) sp XL m m4).
    { eapply (rpres_of_munch st _ sp (ac_lo F) _ _ m m4 HP3 MU34 WM34); [| exact CE| lia].
      apply Forall_app. split.
      - unfold strm_ivls. constructor.
        + left. intros a Ra. left. unfold Spec.D17b.DslSpec.LibRepP.fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. cbn [fst snd] in Ra. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZSTRM_SIZE in Ra. lia.
        + apply Forall_forall. intros iv Hiv. destruct (DSP.blk_ivls_inv _ _ _ Hiv) as (b & blk & Hb & Eb & ->).
          left. intros a Ra. right. exists b, blk. split; [exact Hb|]. split; [exact Eb|]. cbn [fst snd] in Ra. exact Ra.
      - constructor; [right; cbn [fst snd]; lia| constructor]. }
    assert (PR34w : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - SU_DS_FRAME) (lupX (ac_lo F) (ac_sp F) XL) m m4).
    { eapply rpres_weaken; [exact PR34| unfold SU_DS_FRAME; lia| intros b0 Hb0; exact Hb0| intros a Xa; right; exact Xa]. }
    assert (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR34| exact V3| left; unfold SU_V_OFF; lia|]. intros a Ha. apply NXF. unfold SU_V_OFF in Ha. lia. }
    assert (FRM4' : rw_cells psegsUS m4 sp frame).
    { eapply rpres_rw_cells; [exact PR34| exact FRM3| left; lia|]. intros a Ha. apply NXF. lia. }
     
    set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |}).
    set (d5 := sd_h d (set_nthN slot (d_h d) e')).
    assert (HLEN : length (d_h d) = 16%nat) by exact (vw_h_len _ WF3).
    assert (DB' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds').
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiSymLoU.blk_reset14 ds (mkZCall [] 0 z) (DBLK slot z ds NTHp)) as BLK'.
      rewrite ER in BLK'. exact BLK'. }
    assert (ZT5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d5).
    { pose proof (LRZT _ _ _ _ _ LR3) as ZT3. subst d5. rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.ztinv_set; [exact ZT3|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.zt_slot_ok_def_keep0;
        [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.ztinv_slot d (N.to_nat slot) ZT3 ltac:(lia)) | rewrite NTH3n; reflexivity | subst e'; reflexivity
        | exact GZH
        | intros D; rewrite NTH3n in D; exact (HOK D) ]. }
    assert (FRAME : forall a, in_block (LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL3) a
                    \/ (in_block (lib_arena LA3) a /\ ~ (pv <= a < pv + 112))
                    \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m4 (wa a) = m (wa a)).
    { intros a Ha.
      destruct Ha as [(k' & Hk' & Rk')|[((k' & Hk' & Rk') & NPV)|HS]].
      - pose proof (DSP.lrems_sub _ _ _ _ Hk') as Hk3.
        assert (Hk'L : In k' (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact Hk3).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hk'L) as (R1 & R2 & R3 & R4 & R5).
        apply PR34; [lia| right; right; exists k'; split; [exact Hk'L| exact Rk']|].
        intros [Fs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
        + unfold Spec.D17b.DslSpec.LibRepP.fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs.
          apply (DSP.blocks_apart_contra st _ m k' (sp_, A_, t_) a HP3 Hk'L INsbL); [| exact Rk'| cbn; lia].
          intros E. apply (DSP.ids_app_apart LA3 LBL3 (sp_, A_, t_) k' NDAL (In_lib_arena _ _ INsb) Hk3). rewrite E. reflexivity.
        + assert (Hb0L : In blk0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; eapply LibBlkMap.bmap_In; exact Hblk0).
          exact (DSP.blocks_apart_contra st _ m k' blk0 a HP3 Hk'L Hb0L (DSP.lrems_apart _ _ _ _ _ _ LREL3 ND3 NDL3 Hk' Hb0 Hblk0) Rk' R0).
      - assert (Hk'L : In k' (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arena _ _ Hk')).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hk'L) as (R1 & R2 & R3 & R4 & R5).
        apply PR34; [lia| right; right; exists k'; split; [exact Hk'L| exact Rk']|].
        intros [Fs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
        + unfold Spec.D17b.DslSpec.LibRepP.fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs. exact (NPV Fs).
        + assert (Hb3 : In blk0 LBL3) by (eapply LibBlkMap.bmap_In; exact Hblk0).
          assert (Hb0L : In blk0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact Hb3).
          exact (DSP.blocks_apart_contra st _ m k' blk0 a HP3 Hk'L Hb0L
                   (DSP.ids_app_apart LA3 LBL3 k' blk0 NDAL (In_lib_arena _ _ Hk') Hb3) Rk' R0).
      - apply PR34; [unfold PDSL_STATICS in *; lia| right; left; split; [unfold PDSL_STATICS in *; lia|]|].
        + unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PDSL_STATICS in *; lia.
        + intros X. pose proof (XH a X). unfold PDSL_STATICS in *. lia. }
    assert (FPAPART : forall a b k, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds') -> LibBlkMap.bmap (d_blocks d5) LBL3 b = Some k ->
              blk_addr k <= a < blk_addr k + blk_size k ->
              ~ in_block (LibBlkMap.lrems (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) (d_blocks d) LBL3) a /\ ~ in_block (lib_arena LA3) a
              /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
    { intros a b k Hb Ek Ra. rewrite EBLK in Hb.
      assert (Hk3 : In k LBL3) by (eapply LibBlkMap.bmap_In; exact Ek).
      assert (HkL : In k (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact Hk3).
      split; [| split].
      - intros (k' & Hk' & Rk').
        assert (Hk'L : In k' (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact (DSP.lrems_sub _ _ _ _ Hk')).
        exact (DSP.blocks_apart_contra st _ m k' k a HP3 Hk'L HkL (DSP.lrems_apart _ _ _ _ _ _ LREL3 ND3 NDL3 Hk' Hb Ek) Rk' Ra).
      - intros (k' & Hk' & Rk').
        assert (Hk'L : In k' (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arena _ _ Hk')).
        exact (DSP.blocks_apart_contra st _ m k' k a HP3 Hk'L HkL (DSP.ids_app_apart LA3 LBL3 k' k NDAL (In_lib_arena _ _ Hk') Hk3) Rk' Ra).
      - intros HS. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 HkL) as (R1 & R2 & R3 & R4 & R5).
        unfold PDSL_STATICS in *. lia. }
    assert (PERM5 : Permutation (map fst (d_blocks d5)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d5))).
    { subst d5. cbn [sd_h d_blocks d_h].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks_set_nthN (d_h d) slot e' ltac:(rewrite HLEN; lia)) as P.
      rewrite NTH3 in P. cbn [h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks] in P. subst e'. cbn [h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks] in P. rewrite EBLK in P.
      apply Permutation_app_inv_r in P. eapply Permutation_trans; [exact PERM3| apply Permutation_sym; exact P]. }
    assert (LRX4 : librep m4 d5 (pws c) LA3 LBL3).
    { apply (CLOSE m4 d5 LBL3 (zr_strm zr) ds' (DslZlibS.zt_sys (d_t d)) (DslZlibS.zt_errno (d_t d)) [] [] []).
      - subst d5 e'. cbn [sd_h d_h]. rewrite NTH3. reflexivity.
      - subst d5. cbn [sd_h d_t]. destruct (d_t d); reflexivity.
      - subst d5. reflexivity.
      - intros x Hx; destruct Hx.
      - subst d5. reflexivity.
      - reflexivity.
      - exact I.
      - exact ND3.
      - subst d5. exact ND3.
      - exact PERM5.
      - exact ZT5.
      - exact DB'.
      - subst d5. exact SREP4.
      - exact FRAME.
      - exact FPAPART. }
     
    assert (HNR : 0 <= hnv < 2^64).
    { pose proof (vw_h _ (di_wf _ DI3)) as VH. rewrite Forall_forall in VH.
      assert (INs : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite HLEN; lia).
      rewrite NTH3n in INs. pose proof (VH _ INs) as X. cbn in X. lia. }
    assert (DI5 : dinv d5) by (subst d5 e'; apply DSP.hstore_dinv; [exact DI3| reflexivity| unfold K_DEF; lia| exact HNR]).
    assert (WF5 : vm_wf d5) by exact (di_wf _ DI5).
    assert (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c).
    { pose proof REL3 as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      subst d5. unfold vm_rel. cbn -[zlength set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. eapply DSP.hs_rel_same_s; [exact HSR| rewrite HLEN; exact SLT'| exact NTH3n| reflexivity| reflexivity|].
      intros pv0 R0 Hp. subst e'. cbn [h_p] in Hp |- *. apply LRHS. split; [exact (LRHN _ _ Hp)| lia]. }
     
    assert (GZ5 : forall i g, (i < 16)%N -> h_p (nthN i (d_h d5) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d5) g).
    { intros i g Hi Hg. subst d5. cbn [sd_h d_h d_steps] in Hg |- *. rewrite !nthN_nth, set_nthN_set_nth in Hg.
      destruct (N.eq_dec i slot) as [->|NE].
      - rewrite nth_set_nth_same in Hg by (rewrite HLEN; lia). subst e'. cbn [h_p] in Hg. discriminate Hg.
      - rewrite nth_set_nth_other in Hg by lia. apply (GZ3 i g Hi). rewrite nthN_nth. exact Hg. }
    assert (MC5 : MemInvSUc librep hp F d5 st m4 c).
    { eapply (minvc_close_supd librep hp F d d5 st m m4 XL c c LA3 LBL3);
        [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact SCR3 | exact HP3 | exact AEF3 | exact PAY3 | exact CFG3 | exact IB13
        | exact IB23 | exact IB33 | exact UP3 | exact UR3 | exact SO3 | exact SYS3 | exact SB3 | exact AOK | exact PR34w | exact XDOM
        | exact MI4 | exact ST4' | exact HP4 | exact CB3 | exact ERR4 | exact AUX4 | exact LRX4 | exact V4 | exact REL5 | exact WF5
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | (lazymatch goal with |- _ /\ _ => split; [ exact GZ5 | exact ASTRm ] | _ => exact GZ5 end) ]. }
    assert (PR34U : presSU F (winVSU F) m m4)
      by exact (DSP.presVS_of_rpres F st LA3 LBL3 XL m m4 sp HP3 AOK XDOM ltac:(unfold SU_DS_FRAME; lia) XH PR34).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc4, m4.
    split; [reflexivity|]. split; [exact FRM4|]. split; [exact RCR|]. split; [unfold def_slot_set; exact MC5|].
    split; [unfold def_slot_set; exact DI5|]. split; [exact FRM4'| exact PR34U].
  Qed.
End DresetSiteSUProof.

 
Theorem deflateReset_siteOSU_proof {rc : runConstT} :
  forall (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlibS.zobj -> Z -> Prop)
         (srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop)
         (trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop),
    LR_SLOT_DEF_lawSU librep srep_def -> LR_BLKS_lawSU librep -> LR_ZTINV_lawSU librep ->
    LR_HP_SOME_lawSU hp -> LR_HP_NZ_lawSU hp -> LR_ZSTRM_lawSU librep ->
    zd_lib2DU srep_def trep ->
    deflateReset_siteOSU_stmt librep hp.
Proof.
  intros librep hp srep_def trep LRSD LRBK LRZT LRHS LRHN LRZS ZD2.
  eapply dres_body; eassumption.
Qed.
