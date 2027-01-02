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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS AFpZoneSAU ArmFrameKitSA ArmNoteRetStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rd_keep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep.
#[local] Abbreviation rw_cells_keep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep.

 
Ltac nr_size H :=
  repeat match type of H with
         | context [Z.of_nat ?n] =>
             lazymatch n with
             | context [cells_size] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in H
             end
         end.

 
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation vnote_dA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.vnote_dA.

 
Lemma mf_vnoteA : forall (l : list Z) (d : DS), zlength l <= 239 -> 0 <= zlength l -> d_pc d <= d_fe d ->
  mfSA 1 d (vnote_dA true l d).
Proof.
  intros l d HL HL0 HPC. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.vnote_dA.
  destruct (d_terse d) eqn:ET; [| match goal with |- context [if ?b then _ else _] => destruct b eqn:EW end];
    (constructor; cbn; try reflexivity; try lia).
  all: try (exists []; reflexivity).
  all: try (apply Z.ltb_ge in EW; lia).
  all: try (exists [l]; reflexivity).
Qed.

 
Lemma dinv_vnoteA : forall (l : list Z) (d : DS), 0 <= zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d ->
  dinv (vnote_dA true l d).
Proof.
  intros l d HL OB DI.
  assert (WF : vm_wf (vnote_dA true l d)).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteA.vnote_wfA; [exact (di_wf d DI)| exact HL| exact OB]. }
  destruct DI. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.vnote_dA in *. cbv zeta in *.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end.
  all: constructor; cbn; try assumption.
Qed.

Section ArmNoteRetSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

   
  Lemma rd_keep_eqNR : forall (m m' : mem) x,
    m' (wa x) = m (wa x) -> (wview psegsAUS m (wa x) <> None -> wview psegsAUS m' (wa x) <> None) ->
    rd_keep psegsAUS m m' x.
  Proof using Type.
    intros m m' x E W. split; [| exact W].
    lazymatch goal with |- ?h _ _ _ = _ => unfold h end. rewrite E. reflexivity.
  Qed.

  Theorem arm_note_retSA : ArmNoteRetStmtSA.arm_note_ret_stmtSA librep hp AI.
  Proof using Type.
    unfold ArmNoteRetStmtSA.arm_note_ret_stmtSA.
    intros F FB RNG RNG' d c line m lo mid sv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' ms'
           AOK ESP BK FPA FK LSV DF DK PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'
                    & EMS & FRM & ED & MC & PV & MU & WM & KP).
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [exact EMS|]. split; [exact FRM|]. split; [exact ED|]. split; [exact MC|].
     
    destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & _ & _ & INF).
    assert (AP : FB <> ac_fr F /\ (FB + 1024 <= V_A F \/ V_A F + SAU_V_SIZE <= FB)).
    { destruct MC as (LA & LBL & errv & MO).
      eapply ArmFrameKitSA.arm_fb_apartSA; [exact AOK| exact MO]. }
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
      destruct (PV x ltac:(lia) CL) as [E WV]. apply rd_keep_eqNR; assumption. }
     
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
      destruct (PV _ R64 CL) as [E WV]. apply rd_keep_eqNR; assumption. }
    split.
    {  
      unfold dframeA in *.
      do 13 (destruct sv as [|? sv]; [discriminate LSV|]). destruct sv; [| discriminate LSV].
      eapply rw_cells_keep; [exact DF|].
      intros x Hx. nr_size Hx.
      assert (R : ac_s1 F <= x < 2 ^ 64) by (unfold SAU_DS_FRAME in *; lia).
      apply rd_keep_eqNR; [exact (KP x R)| intros W; exact (WM (wa x) W)]. }
    split.
    {  
      destruct DK as (H1 & (bs & H2) & H3). unfold dfkA. split; [| split].
      - eapply rw_cells_keep; [exact H1|]. intros x Hx. nr_size Hx. apply KA. lia.
      - exists bs. eapply rw_cells_keep; [exact H2|]. intros x Hx. nr_size Hx. apply KA.
        unfold SAU_DS_LOC in *. lia.
      - eapply rw_cells_keep; [exact H3|]. intros x Hx. nr_size Hx.
        replace x with (shadow_of FB + (x - shadow_of FB)) by lia. apply KS. lia. }
    split.
    {  
      eapply ArmFrameKitSA.presFA_weakenSA; [| exact PV].
      intros a H. unfold winArmSAU. right. exact H. }
     
    first [change (fpA (arm_ctxA F FB) RNG') | idtac].
    eapply AFpZoneSAU.fpA_fpk_minvc; [exact SITE| exact MC| exact FK| exact FPA].
  Qed.
End ArmNoteRetSA.
