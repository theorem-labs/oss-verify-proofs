(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzqS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A53_state.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzHandleSAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LblNoDupA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzSlotLeafSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section ErrorSlot.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable gr : mem -> (N -> option ablk3) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Definition slot_rep53_law := forall m d ps LA LBL slot g,
    librep m d ps LA LBL -> (slot < 16)%N ->
    List.NoDup (map fst (d_blocks d)) -> List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL) ->
    h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
    GzLeafStateAU.gz_handle_invA gz_defrep gz_infrep gr (GzCallAU.gz_whinvA psegsAUS) m
      (LibRepA.bmapA (d_blocks d) LBL) (nthN slot ps 0) g /\
    GzStateBlkA.gz_in_heapA (LibRepA.bmapA (d_blocks d) LBL) g LBL.

  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  Hypothesis LR_GZ53 : slot_rep53_law.

  Lemma slot_project53 : forall (F : actxA) RNG st m d ps LA LBL slot g,
    AMalloc_iface.AHEAP AI (ac_L F) RNG st (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m ->
    librep m d ps LA LBL -> dinv d -> (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
    exists L, GzLeafStateAU.gzrepA gz_defrep gz_infrep m L (nthN slot ps 0) g /\ GzStateBlkA.gz_in_heapA L g LBL.
  Proof using LR_GZ53.
    intros F RNG st m d ps LA LBL slot g HEAP LR DI SI HP.
    pose proof (AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HEAP) as IDS.
    pose proof (LblNoDupA.lbl_ptr_nodupA (ac_lb F) LA LBL (ac_fk F) IDS) as NDL.
    destruct (LR_GZ53 m d ps LA LBL slot g LR SI (proj2 (di_ids d DI)) NDL HP) as (GH & IN).
    exists (LibRepA.bmapA (d_blocks d) LBL). exact (conj (proj1 GH) IN).
  Qed.

  Lemma sa53_err_slot : forall F FB RNG d s m c slot g pv,
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dinv d -> SAU_A53_state.gzslot53 d c slot g pv ->
    exists msg,
      GzqLeaf.gzerror_cells psegsAUS m pv (GzStateS.gz_mode g) (GzStateS.gz_err g) msg /\
      shbase_ok psegsAUS m /\ GzHandleSAU.gz_blkA m pv /\ GzHandleSAU.gz_fpA RNG pv /\
      GzqS.gz_valid g = true /\ pv + 248 <= ATOP /\
      (pv + 248 <= FB \/ FB + 1024 <= pv).
  Proof using LR_GZ53.
    intros F FB RNG d s m c slot g pv MC DI (PVR & SI & HG & PW).
    apply A_minvA.MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HA & LR & _).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RT & _).
    destruct (slot_project53 (arm_ctxA F FB) RNG (psa_m s) m d (pws c) LA LBL slot g HA LR DI SI HG) as (L & HR & IH). rewrite PW in HR.
    set (LB := map to_ablock (ac_lb (arm_ctxA F FB) ++ LA ++ LBL) ++ ac_fk (arm_ctxA F FB)) in *.
    assert (SUB : forall b, In b LBL -> In (to_ablock b) LB).
    { intros b IN. unfold LB. apply in_or_app. left. apply in_map. apply in_or_app. right. apply in_or_app. right. exact IN. }
    destruct (GzSlotLeafSA.gz_slot_leafA gz_defrep gz_infrep AI _ _ _ LB m L g LBL pv HA SUB RT HR IH ltac:(lia))
      as (_ & _ & (msg & CE) & SB & GB & GF).
    destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & (b & HB & AD & NG) & _ & _ & _ & _ & _ & _ & _ & _ & MODE & _).
    pose proof (GzLeafStateAU.gz_in_heapA_blk L g LBL (GzStateS.gz_self g) b IH (or_introl eq_refl) HB) as IN.
    pose proof (SUB _ IN) as BI. pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA BI) as BND.
    assert (FI : In (ds_fkblkA FB) LB) by (unfold LB; apply in_or_app; right; left; reflexivity).
    assert (NE : to_ablock b <> ds_fkblkA FB) by (destruct b as [[? ?] ?]; discriminate).
    pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA BI FI NE) as SEP.
    destruct b as [[pb A] n]. change (A = pv) in AD. change (248 <= n) in NG. subst A.
    change (ABase.AIMG_HI <= pv /\ 0 <= n /\ pv + n <= ATOP) in BND.
    change (pv + n <= FB \/ FB + 1024 <= pv) in SEP.
    exists msg. split; [exact CE|]. split; [exact SB|]. split; [exact GB|]. split; [exact GF|].
    split; [unfold GzqS.gz_valid; destruct MODE as [M|M]; rewrite M; reflexivity|].
    destruct BND as (_ & _ & END). split; [lia|destruct SEP; [left|right]; lia].
  Qed.
End ErrorSlot.
