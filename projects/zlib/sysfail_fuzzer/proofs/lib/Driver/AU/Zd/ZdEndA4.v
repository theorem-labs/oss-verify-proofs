(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require F_malloc_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_deStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_deF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_de2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC.
#[local] Abbreviation AFREE_STACK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
Lemma rw_cells_hdA : forall segs (m : word -> option byte) A c cs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells segs m A (c :: cs) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells segs m A [c].
Proof.
  intros segs m A c cs H. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.F_malloc_free.rw_cells_prefix segs m A [c] cs H).
Qed.
Lemma d_blocks_sdA : forall (d : DS) X, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_blocks d X) = X.
Proof. intros [] X. reflexivity. Qed.
Lemma sd_blocks_sdA : forall (d : DS) X Y, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_blocks (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_blocks d X) Y = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_blocks d Y.
Proof. intros [] X Y. reflexivity. Qed.
Lemma lremA_incl : forall b bl LBL x, In x (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA b bl LBL) -> In x LBL.
Proof.
  intros b. induction bl as [|[b' pq] bl IH]; intros [|blk LBL] x H; cbn in H; try exact H.
  destruct (b' =? b)%N; [right; exact H|].
  destruct H as [<-|H]; [left; reflexivity| right; exact (IH LBL x H)].
Qed.
Lemma bremsA_five : forall i1 i2 i3 i4 i5 (bl : list (N * (aptrA * Z))),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA [i1; i2; i3; i4; i5] bl
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove i5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove i4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove i3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove i2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove i1 bl)))).
Proof. intros. cbn [bremsA]. rewrite !LibRepAP.bremA_remove. reflexivity. Qed.
Lemma lremsA_five : forall i1 i2 i3 i4 i5 (bl : list (N * (aptrA * Z))) LBL,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA [i1; i2; i3; i4; i5] bl LBL
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA i5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove i4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove i3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove i2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove i1 bl))))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA i4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove i3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove i2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove i1 bl)))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA i3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove i2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove i1 bl))
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA i2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove i1 bl) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA i1 bl LBL)))).
Proof. intros. cbn [lremsA]. rewrite !LibRepAP.bremA_remove. reflexivity. Qed.
Section Walk.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.replayD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres CI).
  Lemma ade_shzA : forall L RNG st LB (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (bz kS : ablk3) (pv : Z),
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock bz) LB -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock kS) LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size bz -> pv mod 8 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 32 + 128 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size kS ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 32) 128.
  Proof.
    intros L RNG st LB m bz kS pv HA IZ IS Z1 Z2 Z8 S1.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA IZ) as (BKz & BNz & BTz & BMz & _ & _ & SBz).
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA IS) as (BKs & BNs & BTs & BMs & _ & _ & SBs).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BKz, BKs.
    split.
    - eapply (shz0_of_ablockA m (ab3_addr bz) (ab3_size bz)); [exact SBz| lia| lia| Z.div_mod_to_equations; lia
                                                             | lia| lia| exact Z8| reflexivity| lia].
    - eapply (shz0_of_ablockA m (ab3_addr kS) (ab3_size kS)); [exact SBs| lia| lia| Z.div_mod_to_equations; lia
                                                             | lia| lia| Z.div_mod_to_equations; lia| reflexivity| lia].
  Qed.
  Definition ade_cellsA (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (pv S opq stv P H R W : Z) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 56) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_deStmt.ade_strm S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_FA_ZALLOC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_FA_ZFREE opq)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 stv)] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 P)]
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 96) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 W)] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 112) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 R)]
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 120) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 H)].
  Lemma ade_cells_presA : forall LB SP (m m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (bz kS : ablk3) pv opq stv P H R W,
    apres LB SP m m' -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock bz) LB -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock kS) LB ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size bz ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 32 + 128 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size kS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size kS <= 2 ^ 64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size bz <= 2 ^ 64 ->
    ade_cellsA m pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 32) opq stv P H R W -> ade_cellsA m' pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 32) opq stv P H R W.
  Proof.
    intros LB SP m m' bz kS pv opq stv Pp Hh Rr Ww KP IZ IS Z0 Z1 Z2 S0 S1 S2 Z3 (C1 & C2 & C3 & C4 & C5 & C6).
    unfold ade_strm in *.
    unfold ab3_addr, ab3_size in *.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C1| exact IZ| cbn; lia ..].
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C2| exact IS| cbn; lia ..].
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C3| exact IS| cbn; lia ..].
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C4| exact IS| cbn; lia ..].
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C5| exact IS| cbn; lia ..].
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C6| exact IS| cbn; lia ..].
  Qed.
  Lemma ade_cells_munchA : forall (m m1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) sp pv S opq stv P H R W,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 64, sp)] m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m1 -> 0 <= pv -> 0 <= S ->
    pv + 112 <= sp - 64 -> S + 128 <= sp - 64 ->
    ade_cellsA m pv S opq stv P H R W -> ade_cellsA m1 pv S opq stv P H R W.
  Proof.
    intros m m1 sp pv Sx opq stv Pp Hh Rr Ww MU WM P0 S0 PL SL (C1 & C2 & C3 & C4 & C5 & C6).
    unfold ade_strm in *.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); eapply rw_cells_transport; try eassumption;
      cbn; lia.
  Qed.
  Definition dend_walkA : Prop :=
    forall (Lay : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA)
           (LO LBL : list ablk3) (FK : list ablock) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem)
           (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (sp lo : Z) (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm) (pv opq : Z)
           (bz kP kH kR kW kS : ablk3) (iP iH iR iW iS : N),
      AHEAPa Lay RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LO ++ LBL) ++ FK) m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL ->
      List.NoDup (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp -> rt_cellsA m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> lo + 64 + AFREE_STACK <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (al_top Lay - lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
      Forall (fun r => In [AFREE_PC; r] (al_U Lay)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_deStmt.ade_ras ++ [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_deStmt.A_DE_RA_ST]) ->
      In bz LO -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size bz -> pv mod 8 = 0 ->
      0 <= opq < 2 ^ 64 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_self_blk ds = iS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf_blk ds = Some iP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_head_blk ds = Some iH ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev_blk ds = Some iR -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window_blk ds = Some iW ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL iS = Some kS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL iP = Some kP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL iH = Some kH ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL iR = Some kR -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL iW = Some kW ->
      List.NoDup [iP; iH; iR; iW; iS] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 32 + 128 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size kS ->
      ade_cellsA m pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 32) opq (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status ds) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kP + 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kH + 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kR + 32)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kW + 32) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drkStmt.drk_status_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status ds) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.req_fa OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0 (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateEnd_m hk ds (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mkZCall [] 0 z)) d) st
        (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk Lay RNG RNG' /\
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem),
             ms' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) t0' t1' t2' s0 s1 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_deStmt.ade_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status ds)))
                           a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc ra) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)
             /\ fst r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zret0 z (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status ds =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.BUSY_STATE then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_DATA_ERROR else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_OK)
             /\ snd r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA [iP; iH; iR; iW; iS] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d))
             /\ AHEAPa Lay RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st') (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LO ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA [iP; iH; iR; iW; iS] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) ++ FK) m'
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so st' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so st
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo sp /\ rt_cellsA m'
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (pv + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 0)]
             /\ (forall a, 0 <= a < 2 ^ 64 ->
                   aclient (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LO ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA [iP; iH; iR; iW; iS] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) ++ FK) sp a ->
                   ~ (pv + 56 <= a < pv + 64) ->
                   m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None)))
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_deStmt.A_DE) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
End Walk.
