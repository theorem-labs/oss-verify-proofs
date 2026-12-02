(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step CellBridge Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section ArmSiteBridgeKitSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  #[local] Ltac abnumsB := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in *.

  

  Lemma dfk_rest2A_presA : forall F FB off n k j (m m' : mem) (W : Z -> Prop),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.dfk_rest2A FB off n k j m ->
    presFA AI F W m m' -> In (ds_fkblkA FB) (ac_fk F) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    FB mod 64 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.slot_okA off n k j ->
    8 * k <= off -> off + n <= 8 * (k + j) ->
    (forall a, FB <= a < FB + SAU_DS_FKN -> ~ (FB + off <= a < FB + off + n) -> ~ W a) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.dfk_rest2A FB off n k j m'.
  Proof.
    intros F FB off n k j m m' W (HD & (b0 & RB0) & (b1 & RB1) & S0 & S1) PF INF BK F64 OK K1 K2 NW.
    pose proof OK as (O1 & O2 & O3 & O4 & O5 & O6).
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in BK.
    pose proof BK as BK'. abnumsB. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.dfk_rest2A. unfold SAU_DS_LOC, SAU_DS_FKN in *.
     
    assert (KA : forall x, FB <= x < FB + 864 -> ~ (FB + off <= x < FB + off + n) ->
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m m' x).
    { intros x Hx NL.
      assert (CL : aclientA AI F W x).
      { unfold aclientA. right; right; left. exists (ds_fkblkA FB). split; [exact INF|].
        unfold ds_fkblkA. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024.
        split; [lia| apply NW; [lia| exact NL]]. }
      destruct (PF x ltac:(lia) CL) as [E WV]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.rd_keep_eqLK; assumption. }
     
    assert (KS : forall i, 0 <= i < 108 -> (i < k \/ k + j <= i) ->
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m m' (shadow_of FB + i)).
    { intros i Hi NI.
      assert (ESJ : shadow_of (FB + 8 * i) = shadow_of FB + i).
      { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
      assert (CL : aclientA AI F W (shadow_of FB + i)).
      { unfold aclientA. right; right; right; right. exists (FB + 8 * i). split.
        - right. exists (ds_fkblkA FB). split; [exact INF|].
          unfold ds_fkblkA. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
          change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024. lia.
        - split; [apply NW; lia| symmetry; exact ESJ]. }
      assert (R64 : 0 <= shadow_of FB + i < 2 ^ 64) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
      destruct (PF _ R64 CL) as [E WV]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.rd_keep_eqLK; assumption. }
    split; [| split; [| split; [| split]]].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact HD|].
      intros x Hx. cbn [cells_size csize] in Hx. apply KA; lia.
    - exists b0. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact RB0|].
      intros x Hx. cbn [cells_size csize] in Hx. apply KA; lia.
    - exists b1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact RB1|].
      intros x Hx. cbn [cells_size csize] in Hx. apply KA; lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact S0|].
      intros x Hx.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.cells_size_mapC1LK, length_firstn,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.SAU_DS_SHPAT_len108 in Hx.
      replace x with (shadow_of FB + (x - shadow_of FB)) by lia. apply KS; lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact S1|].
      intros x Hx.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.cells_size_mapC1LK, length_skipn,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.SAU_DS_SHPAT_len108 in Hx.
      replace x with (shadow_of FB + (x - shadow_of FB)) by lia. apply KS; lia.
  Qed.

   
  Lemma slot_shpresA : forall F FB k (sbs : list (bv 8)) (m m' : mem) (W : Z -> Prop),
    rw_cells psegsAUS m (shadow_of FB + k) (map C1 sbs) -> presFA AI F W m m' -> In (ds_fkblkA FB) (ac_fk F) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    FB mod 64 = 0 -> 0 <= k -> k + Z.of_nat (length sbs) <= 128 ->
    (forall i, 0 <= i < Z.of_nat (length sbs) -> exists a', FB + 8 * (k + i) <= a' < FB + 8 * (k + i) + 8 /\ ~ W a') ->
    rw_cells psegsAUS m' (shadow_of FB + k) (map C1 sbs).
  Proof.
    intros F FB k sbs m m' W R PF INF BK F64 K0 KL WIT.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in BK.
    pose proof BK as BK'. abnumsB. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (shadow_of_div FB) as SDF.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact R|].
    intros x Hx. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.cells_size_mapC1bLK in Hx.
    destruct (WIT (x - shadow_of FB - k) ltac:(lia)) as (a' & Ha' & NWa).
    assert (ESA : shadow_of a' = x).
    { rewrite (shadow_of_div a'). Z.div_mod_to_equations. lia. }
    assert (CL : aclientA AI F W x).
    { unfold aclientA. right; right; right; right. exists a'. split.
      - right. exists (ds_fkblkA FB). split; [exact INF|].
        unfold ds_fkblkA. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024. lia.
      - split; [exact NWa| symmetry; exact ESA]. }
    assert (R64 : 0 <= x < 2 ^ 64) by (unfold SHB in SDF; Z.div_mod_to_equations; lia).
    destruct (PF x R64 CL) as [E WV]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.rd_keep_eqLK; assumption.
  Qed.

  

  Lemma arm_slot_calleeA : forall F FB RNG RNG' (d d' : DS) s s' (m m' : mem) c c' sv off k (cl cl' : list cell)
      (sbs : list (bv 8)) (lo mid : list byte) (W : Z -> Prop),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA librep hp AI F FB RNG d s m c sv off k cl sbs ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    FB mod 64 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.slot_okA off (Z.of_nat (cells_size cl)) k (Z.of_nat (length sbs)) ->
    8 * k <= off -> off + Z.of_nat (cells_size cl) <= 8 * (k + Z.of_nat (length sbs)) ->
    fpA F RNG' -> MemInvAc librep hp AI (arm_ctxA F FB) RNG' d' s' m' c' -> dframeA F FB lo mid sv m' ->
    rw_cells psegsAUS m' (FB + off) cl' -> cells_size cl' = cells_size cl ->
    presFA AI (arm_ctxA F FB) W m m' ->
    (forall a, FB <= a < FB + SAU_DS_FKN -> ~ (FB + off <= a < FB + off + Z.of_nat (cells_size cl)) -> ~ W a) ->
    (forall i, 0 <= i < Z.of_nat (length sbs) -> exists a', FB + 8 * (k + i) <= a' < FB + 8 * (k + i) + 8 /\ ~ W a') ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA librep hp AI F FB RNG' d' s' m' c' sv off k cl' sbs.
  Proof.
    intros F FB RNG RNG' d d' s s' m m' c c' sv off k cl cl' sbs lo mid W (FP & MC & DF & RS & RL & RSH) BK F64 OK K1 K2
           FP' MC' DF' RL' SZ PR NW WIT.
    pose proof OK as (O1 & O2 & O3 & O4 & O5 & O6).
    assert (INF : In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB))) by (unfold arm_ctxA, push_fkA; cbn [ac_fk]; left; reflexivity).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA.
    split; [exact FP'|]. split; [exact MC'|]. split; [exists lo, mid; exact DF'|].
    rewrite SZ. split; [| split; [exact RL'|]].
    - exact (dfk_rest2A_presA (arm_ctxA F FB) FB off _ k _ m m' W RS PR INF BK F64 OK K1 K2 NW).
    - eapply slot_shpresA; [exact RSH| exact PR| exact INF| exact BK| exact F64| lia| lia| exact WIT].
  Qed.
End ArmSiteBridgeKitSA.
