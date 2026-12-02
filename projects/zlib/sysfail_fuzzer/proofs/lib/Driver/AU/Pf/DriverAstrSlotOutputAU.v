(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ArmNoteRetSA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation rd_keep:=RtCellsHeapA.rd_keep.
Local Notation rw_cells_keep:=RtCellsHeapA.rw_cells_keep.
Section Slot.
 Context {rc:runConstT}.
 Lemma output F FB RNG R' d d' s s' m m' c c' sv off sb w :
   actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
   length sv=13%nat -> off mod 8=0 -> LK.slot_okA off 4 (off/8) 1 ->
   DriverAstrSlotAU.at_slot F FB RNG d s c sv off m sb w ->
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG R' -> MemInvAc librep hp AI (arm_ctxA F FB) R' d' s' m' c' ->
   presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' -> wmono psegsAUS m m' ->
   (forall a, ac_s1 F<=a<2^64 -> m' (wa a)=m (wa a)) ->
   DriverAstrSlotAU.at_slot F FB R' d' s' c' sv off m' sb w /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
 Proof.
   intros AOK ESP BK LSV O8 SLOT (FPA & MC0 & (lo & mid & DF) & REST & C & SH) FK MC PV WM KP.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & _ & _ & INF).
    assert (AP : FB <> ac_fr F /\ (FB + 1024 <= V_A F \/ V_A F + SAU_V_SIZE <= FB)).
    { destruct MC as (LA & LBL & errv & MO).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA; [exact AOK| exact MO]. }
    destruct AP as (_ & APV).
     
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in BK.
    pose proof BK as BK'.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in BK'.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
     
    assert (NW : forall x, FB <= x < FB + 864 -> ~ winVA (arm_ctxA F FB) x).
    { intros x Hx. unfold winVA. change (V_A (arm_ctxA F FB)) with (V_A F). lia. }
    assert (KA : forall x, FB <= x < FB + 864 -> rd_keep psegsAUS m m' x).
    { intros x Hx.
      assert (CL : aclientA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) x).
      { unfold aclientA. right; right; left. exists (ds_fkblkA FB). split; [exact INF|].
        unfold ds_fkblkA.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024.
        split; [lia| exact (NW x Hx)]. }
      destruct (PV x ltac:(lia) CL) as [E WV]. apply ArmNoteRetSA.rd_keep_eqNR; assumption. }
     
    assert (KS : forall j, 0 <= j < 108 -> rd_keep psegsAUS m m' (shadow_of FB + j)).
    { intros j Hj.
      assert (ESJ : shadow_of (FB + 8 * j) = shadow_of FB + j).
      { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
      assert (CL : aclientA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) (shadow_of FB + j)).
      { unfold aclientA. right; right; right; right. exists (FB + 8 * j). split.
        - right. exists (ds_fkblkA FB). split; [exact INF|].
          unfold ds_fkblkA.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
          change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024. lia.
        - split; [apply NW; lia| symmetry; exact ESJ]. }
      assert (R64 : 0 <= shadow_of FB + j < 2 ^ 64) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
      destruct (PV _ R64 CL) as [E WV]. apply ArmNoteRetSA.rd_keep_eqNR; assumption. }
    split;[|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact PV];intros a H;right;exact H].
    split;[change (fpA (arm_ctxA F FB) R');eapply AFpZoneSAU.fpA_fpk_minvc;[exact SITE|exact MC|exact FK|exact FPA]|].
    split;[exact MC|]. split.
    { exists lo,mid. unfold dframeA in *.
      do 13 (destruct sv as [|? sv];[discriminate LSV|]); destruct sv;[|discriminate LSV].
      eapply rw_cells_keep;[exact DF|]. intros x Hx. ArmNoteRetSA.nr_size Hx.
      apply ArmNoteRetSA.rd_keep_eqNR;[apply KP;unfold SAU_DS_FRAME in *;lia|intros W;exact (WM (wa x) W)]. }
    pose proof SLOT as (L & _ & H & KL & _ & KH). unfold SAU_DS_LOC, SAU_DS_FKN in L,H.
    split.
    { destruct REST as (HD & (l & BL) & (r & BR) & S1 & S2).
      unfold LK.dfk_rest2A. cbn [cells_size csize length Nat.add] in *.
      split;[|split;[|split;[|split]]].
      - eapply rw_cells_keep;[exact HD|]. intros x HX. ArmNoteRetSA.nr_size HX. apply KA;lia.
      - exists l. eapply rw_cells_keep;[exact BL|]. intros x HX. cbn [cells_size csize] in HX. unfold SAU_DS_LOC in HX. apply KA;lia.
      - exists r. eapply rw_cells_keep;[exact BR|]. intros x HX. cbn [cells_size csize] in HX. unfold SAU_DS_FKN in HX. apply KA;lia.
      - eapply rw_cells_keep;[exact S1|]. intros x HX. rewrite LK.cells_size_mapC1LK,length_firstn,LK.SAU_DS_SHPAT_len108 in HX.
        replace x with (shadow_of FB+(x-shadow_of FB)) by lia. apply KS;lia.
      - eapply rw_cells_keep;[exact S2|]. intros x HX. rewrite LK.cells_size_mapC1LK,length_skipn,LK.SAU_DS_SHPAT_len108 in HX.
        replace x with (shadow_of FB+(x-shadow_of FB)) by lia. apply KS;lia. }
    split.
    - eapply rw_cells_keep;[exact C|]. intros x HX. cbn [cells_size csize] in HX. apply KA;lia.
    - eapply rw_cells_keep;[exact SH|]. intros x HX. cbn [map cells_size csize] in HX.
      replace x with (shadow_of FB+(x-shadow_of FB)) by lia. apply KS;lia.
 Qed.
End Slot.
