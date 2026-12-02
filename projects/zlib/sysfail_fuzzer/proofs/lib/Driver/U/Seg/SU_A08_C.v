(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocE TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_hnO PA_model PA_zsite USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2_proof zalloc_siteA_r2 dsl_zalloc_spec_r2 cstr_siteO_SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require cstr_siteG_SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_flag_spec_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepPin_r2 HdNew_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A08_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_A08_stages.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A08_lib SU_A08_E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_A08_NC SU_A08_NC2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Local Ltac gzt8 := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

Lemma rw_cells_nilC8 : forall m A, 0 <= A <= 2^64 -> rw_cells psegsUS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

 
Lemma su8_struct_hdr8 : forall (m : mem) (A : Z) (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm cm : option (list Z))
    (pe pn pc : Z),
  su8_struct m A (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlen8 ex) (if hcrc then 1 else 0) pe pn pc ->
  hdr_cellsO m (A + 16) (HT8.hdr_rec8 text time os xf hcrc ex nm cm) pe pn pc.
Proof.
  intros m A text time os xf hcrc ex nm cm pe pn pc (S1 & S2 & S3 & S4).
  change [C4 (Z_to_bv 64 (if text then 1 else 0)); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 time); C4 (Z_to_bv 64 (Z.of_N xf));
          C4 (Z_to_bv 64 (Z.of_N os))]
    with ([C4 (Z_to_bv 64 (if text then 1 else 0))] ++ [CB 4 (repeat (Z_to_bv 8 0) 4)] ++ [C8 (Z_to_bv 64 time)]
          ++ [C4 (Z_to_bv 64 (Z.of_N xf))] ++ [C4 (Z_to_bv 64 (Z.of_N os))]) in S1.
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in S1 as [T0 S1]. apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in S1 as [_ S1].
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in S1 as [T8 S1]. apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in S1 as [T16 T20].
  change [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 (xlen8 ex)); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 pn); C4 (Z_to_bv 64 0);
          CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 pc); C4 (Z_to_bv 64 0)]
    with ([C8 (Z_to_bv 64 pe)] ++ [C4 (Z_to_bv 64 (xlen8 ex))] ++ [C4 (Z_to_bv 64 0)] ++ [C8 (Z_to_bv 64 pn)] ++ [C4 (Z_to_bv 64 0)]
          ++ [CB 4 (repeat (Z_to_bv 8 0) 4)] ++ [C8 (Z_to_bv 64 pc)] ++ [C4 (Z_to_bv 64 0)]) in S2.
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in S2 as [M0 S2]. apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in S2 as [M8 S2].
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in S2 as [M12 S2]. apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in S2 as [M16 S2].
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in S2 as [M24 S2]. apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in S2 as [_ S2].
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in S2 as [M32 M40].
  change [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)] with ([C4 (Z_to_bv 64 0)] ++ [CB 4 (repeat (Z_to_bv 8 0) 4)]) in S4.
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in S4 as [D0 _].
  cbn [cells_size csize Nat.add] in *.
  unfold hdr_cellsO, HT8.hdr_rec8.
  cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra_len gzh_extra_max gzh_name_max gzh_comm_max gzh_hcrc gzh_done].
  split; [replace (A + 16 + 0x0) with (A + 16) by lia; exact T0|].
  split; [replace (A + 16 + 0x8) with (A + 16 + Z.of_nat 4 + Z.of_nat 4) by lia; exact T8|].
  split; [replace (A + 16 + 0x10) with (A + 16 + Z.of_nat 4 + Z.of_nat 4 + Z.of_nat 8) by lia; exact T16|].
  split; [replace (A + 16 + 0x14) with (A + 16 + Z.of_nat 4 + Z.of_nat 4 + Z.of_nat 8 + Z.of_nat 4) by lia; exact T20|].
  split; [replace (A + 16 + 0x18) with (A + 40) by lia; exact M0|].
  split; [replace (A + 16 + 0x20) with (A + 40 + Z.of_nat 8) by lia; exact M8|].
  split; [replace (A + 16 + 0x24) with (A + 40 + Z.of_nat 8 + Z.of_nat 4) by lia; exact M12|].
  split; [replace (A + 16 + 0x28) with (A + 40 + Z.of_nat 8 + Z.of_nat 4 + Z.of_nat 4) by lia; exact M16|].
  split; [replace (A + 16 + 0x30) with (A + 40 + Z.of_nat 8 + Z.of_nat 4 + Z.of_nat 4 + Z.of_nat 8) by lia; exact M24|].
  split; [replace (A + 16 + 0x38) with (A + 40 + Z.of_nat 8 + Z.of_nat 4 + Z.of_nat 4 + Z.of_nat 8 + Z.of_nat 4 + Z.of_nat 4) by lia;
          exact M32|].
  split; [replace (A + 16 + 0x40) with (A + 40 + Z.of_nat 8 + Z.of_nat 4 + Z.of_nat 4 + Z.of_nat 8 + Z.of_nat 4 + Z.of_nat 4 + Z.of_nat 8)
            by lia; exact M40|].
  split; [replace (A + 16 + 0x44) with (A + 84) by lia; exact S3|].
  replace (A + 16 + 0x48) with (A + 88) by lia. exact D0.
Qed.

 
Lemma hdr_fits8 : forall (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm cm : option (list Z)),
  0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N -> 0 <= xlen8 ex < 2^16 ->
  hdr_fitsO (HT8.hdr_rec8 text time os xf hcrc ex nm cm).
Proof.
  intros text time os xf hcrc ex nm cm TR OSR XFR XLR. unfold hdr_fitsO, HT8.hdr_rec8.
  cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra_len gzh_extra_max gzh_name_max gzh_comm_max gzh_hcrc gzh_done].
  change (match ex with Some l => zlength l | None => 0 end) with (xlen8 ex).
  repeat split; try lia; first [destruct text; lia | destruct hcrc; lia].
Qed.

Lemma xlen8_range : forall (m : mem) pre ex eb pe, hbufO m pre ex eb pe -> 0 <= xlen8 ex < 2^16.
Proof.
  intros m pre ex eb pe HBE. revert HBE. unfold hbufO, xlen8. destruct ex as [l|]; intros HBE; [| lia].
  destruct HBE as (_ & _ & _ & _ & _ & LN). cbv beta delta [ZIface.zlength Prelim.zlength DslBytes.byte] in *. lia.
Qed.

 
Lemma hdr_xlen8 : forall text time os xf hcrc ex nm cm,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.hdr_xlen (HT8.hdr_rec8 text time os xf hcrc ex nm cm).
Proof.
  intros text time os xf hcrc ex nm cm l E. unfold HT8.hdr_rec8 in *. cbn [gzh_extra gzh_extra_len] in *. subst ex. cbv beta iota.
  change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. pose proof (Z.mod_le (zlength l) (2^16)) as X.
  cbv beta delta [ZIface.zlength Prelim.zlength] in *. pose proof (Nat2Z.is_nonneg (length l)). apply X; lia.
Qed.

Section SU8C.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis ZALLOC : forall librep' : mem -> DS -> list Z -> list block -> list block -> Prop,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zalloc_siteA_r2.zalloc_siteA_r2_stmt librep' hp.
  Hypothesis CSTR : forall librep' : mem -> DS -> list Z -> list block -> list block -> Prop,
    LR_FRAME_lawSU librep' -> LR_VM_lawSU librep' -> LR_ARENA_lawSU librep' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.cstr_siteO_SU.cstr_siteO_SU_stmt librep' hp.

  #[local] Abbreviation ZG := dsl_zalloc_spec_r2.zgrant.
  #[local] Abbreviation ZC := zalloc_siteA_r2.zgrow_c.

   
  Lemma su8C_seth : su8_T_stmt librep hp ->
    forall (F : actxSU) (d dT : DS) (m mT : mem) (st : PState) (cT : vmc) (sv : list word) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm cm : option (list Z))
      (hb eb nb cb : block) (pe pn pc : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> arm_room d ->
    su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dT st mT cT ->
    su8_struct mT (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlen8 ex) (if hcrc then 1 else 0) pe pn pc ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
    hbufO mT pre ex eb pe -> hbufO mT pre nm nb pn -> hbufO mT pre cm cb pc ->
    (ex <> None -> eb <> hb) -> (nm <> None -> nb <> hb /\ (ex <> None -> nb <> eb)) ->
    (cm <> None -> cb <> hb /\ (ex <> None -> cb <> eb) /\ (nm <> None -> cb <> nb)) ->
    (forall l, nm = Some l -> In 0 l) -> (forall l, cm = Some l -> In 0 l) -> frm0 fc ->
    implM psegsUS (HT8.hdr_hset8 ps_so set_so_ps slot hnv ds1 z1 hn1 rw (HT8.hdr_rec8 text time os xf hcrc ex nm cm) dT) st
      (arm_postSU librep hp F 8%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (su8_ms F hb rw pv FR fc SU8_SETH mT y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof using Type.
    intros TAIL F d dT m mT st cT sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc ex nm cm hb eb nb cb pe pn pc FR fc
           y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK ROOM K STR TR OSR XFR HBE HBN HBC DE DN DC NULN NULC FRM.
    pose proof (xlen8_range _ _ _ _ _ HBE) as XLR.
    eapply (TAIL F d dT m mT st cT sv LA0 pre b slot hnv ds1 z1 hn1 rw pv (HT8.hdr_rec8 text time os xf hcrc ex nm cm) hb eb nb cb pe pn pc FR fc);
      [ exact AOK | exact ROOM | exact K
      | exact (su8_struct_hdr8 mT (blk_addr hb) text time os xf hcrc ex nm cm pe pn pc STR)
      | exact (hdr_fits8 text time os xf hcrc ex nm cm TR OSR XFR XLR)
      | reflexivity | reflexivity | reflexivity | reflexivity
      | cbn [HT8.hdr_rec8 gzh_extra_len]; change (match ex with Some l => zlength l | None => 0 end) with (xlen8 ex); lia
      | cbn [HT8.hdr_rec8 gzh_hcrc]; destruct hcrc; lia
      | split; [exact NULN| exact NULC]
      | exact (hdr_xlen8 text time os xf hcrc ex nm cm)
      | exact HBE | exact HBN | exact HBC | exact DE | exact DN | exact DC | exact FRM ].
  Qed.

  Theorem su8_C_of_T : su8_T_stmt librep hp -> su8_C_stmt librep hp.
  Proof using LR_FRAME ZALLOC CSTR.
    intros TAIL. unfold su8_C_stmt.
    intros F d dC m mC st cC sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc ex nm hb eb nb pe pn FR fc
           y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK ROOM K STR TR OSR XFR HBE HBN DE DN NULN FRM.
    pose proof K as ((LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZB)
                     & PA & PH & PT & PB & DI & MF & BLK & SLT & NTH & PWSL & PVR & HNR & USED & RWR & INhb & HBS & BD & PRA).
    lazymatch type of GZB with _ /\ _ => destruct GZB as [GZB ASTRm_GZB] | _ => idtac end.    
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    pose proof (SU_A15_lib.u8_pre_ofSU hp F dC st mC cC (pre ++ LA0) LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_pre_heap8 (ac_lb F) pre LA0 LBL hb INhb)) as RBH.
    pose proof RBH as (RH1 & RH2 & RH3 & RH4 & RH5). rewrite HBS in RH3, RH4, RH5.
    set (P := to_bytes (d_prog dC)) in *.
     
    unfold HT8.hdr_comm8.
    eapply (SU_A15_lib.implMD_run_bindSU DslPrimD.dsl_flag OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD); [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dsl_flag_run|]. cbv beta.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flag_sim hp (ac_pay F) (ac_cfg F) dC cC REL WF) as (FV & FREL & FWF & FKEEP). fold P in FV, FREL.
    pose proof FKEEP as (F_pg & F_cf & F_fe & F_h & F_t & F_ar & F_bl & F_sc & F_an & _).
    assert (FVR : 0 <= flag_val cC P <= 1) by (rewrite <- FV; destruct (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD dC)); cbn; lia).
    destruct (stk_split _ _ _ (ac_sp F - 352) _ ST ltac:(lia)) as [STlo SThi].
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. unfold su8_ms.
    eapply (su8_s18 _ mC FR fc).
    eapply evt_cut.
    { eapply (dsl_flag_spec_r2_proof.dsl_flag_spec_r2 (ac_sp F - 352) (ac_sp F + SU_V_OFF) cC P (ac_lo F) mC FR fc).
      - exact V.
      - unfold u8ro. rewrite E1. exact PAY.
      - exact MEMI.
      - exact PRE.
      - exact (SU_A08_E.flag_ok8E hp _ _ dC cC REL WF).
      - exact STlo.
      - lia.
      - lia.
      - pose proof PRE as (_ & _ & _ & _ & PL & _). unfold P in PL. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length in PL.
        rewrite E1, <- PL. unfold zlength in PTOP. lia. }
    cbv beta. intros ms' PO. unfold dsl_flag_spec_r2.dsl_flag_post in PO.
    destruct PO as (x1' & x11' & x12' & x13' & m1 & -> & MU1 & WM1 & MI1 & V1 & U1 & ST1).
    rewrite (ret_pc_even SU8_RET_FL5) by (unfold SU8_RET_FL5; cbn; lia).
    set (dF := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD dC)) in *. set (c1 := flag_vmc cC P) in *.
    assert (PCFE : d_pc dC <= d_fe dC) by (pose proof (vw_cur _ WF) as X; lia).
    assert (ST1F : stk psegsUS m1 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact ST1| | lia].
      eapply stk_transport_disjoint; [exact SThi| exact MU1| exact WM1|]. cbn [disjoint_from]. repeat split; try exact I; lia. }
    assert (CW1 : SU_A08_lib.su8_callW F [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24);
                                         (ac_sp F + SU_V_OFF + 576, ac_sp F + SU_V_OFF + 584); (ac_sp F - 352 - 16, ac_sp F - 352)]).
    { unfold SU_A08_lib.su8_callW, VSIZE. constructor; [right; left; cbn; lia|]. constructor; [right; left; cbn; lia|].
      constructor; [left; cbn; lia| constructor]. }
    assert (DIF : dinv dF) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_dinv dC DI).
    assert (K1 : su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF st m1 c1).
    { eapply (SU_A08_lib.su8K_callV librep hp LR_FRAME F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC dF st mC m1 cC c1 _
                AOK K MU1 WM1 CW1 MI1 ST1F V1 FREL FWF);
        [ reflexivity | reflexivity | exact F_ar | exact F_h | exact F_t | exact F_bl | exact F_pg | exact F_cf | exact F_sc | exact F_an
        | apply SU_A08_E.flagD_steps8E | exact DIF | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_mf dC PCFE) ]. }
    assert (STR1 : su8_struct m1 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlen8 ex) (if hcrc then 1 else 0)
                     pe pn 0)
      by exact (SU_A08_lib.su8_struct_callV librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC m1 cC _
                  _ _ _ _ _ _ _ _ _ AOK K STR MU1 WM1 CW1).
    assert (KB1 : forall b0 A0 cs, In b0 pre -> rw_cells psegsUS mC A0 cs -> blk_addr b0 <= A0 ->
                    A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 -> rw_cells psegsUS m1 A0 cs).
    { intros b0 A0 cs Hb RC H1 H2.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_pre_heap8 (ac_lb F) pre LA0 LBL b0 Hb)) as (Q1 & Q2 & Q3 & Q4 & Q5).
      eapply rw_cells_transport; [exact RC| exact MU1| exact WM1|].
      eapply SU_A08_lib.su8_callW_low; [exact CW1| clear - ARS; lia| clear - H2 Q4 ALO; lia]. }
    assert (HBE1 : hbufO m1 pre ex eb pe) by exact (hbuf_keep mC m1 pre pre ex eb pe HBE (fun x H => H) KB1).
    assert (HBN1 : hbufO m1 pre nm nb pn) by exact (hbuf_keep mC m1 pre pre nm nb pn HBN (fun x H => H) KB1).
     
    eapply (su8_s19 _ (flag_val cC P) m1 FR fc); [lia| |].
    -  
      intros FZ.
      assert (FF : fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD dC) = false)
        by (revert FV; destruct (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD dC)); intros FV; [cbn in FV; lia| reflexivity]).
      apply evt_done. rewrite FF. cbv beta iota.
      eapply (SU_A15_lib.implMD_run_bindSU _ (fun d0 : DS => (@None (list Z), d0))); [intros st0; reflexivity|]. cbv beta. cbn [fst snd].
      eapply (su8C_seth TAIL F d dF m m1 st c1 sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc ex nm None hb eb nb hb pe pn 0 FR fc);
        [ exact AOK | exact ROOM | exact K1 | exact STR1 | exact TR | exact OSR | exact XFR | exact HBE1 | exact HBN1 | reflexivity
        | exact DE | exact DN | intros X; exfalso; apply X; reflexivity | exact NULN | intros l X; discriminate X | exact FRM ].
    -  
      intros FNZ.
      assert (FT : fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD dC) = true)
        by (revert FV; destruct (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD dC)); intros FV; [reflexivity| cbn in FV; lia]).
      apply evt_done. rewrite FT. cbv beta iota.
      pose proof K1 as ((LBL1 & MB1) & PA1 & PH1 & PT1 & PB1 & DI1 & MF1 & BLK1 & SLT1 & NTH1 & PWSL1 & PVR1 & HNR1 & USED1 & RWR1
                        & _ & _ & BD1 & PRA1).
      pose proof MB1 as (_ & _ & _ & _ & _ & HP1 & _).
      destruct (su8_minvb_to_NL hp _ F dF st m1 c1 (pre ++ LA0) LBL1 MB1) as [NL1 LR1].
      assert (CSD : (cstr_siteG_SU.CSTR_DEPTH_SU <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in CSD.
      eapply implMD_bind.
      { eapply (CSTR (librepPin librep LA0 b) (pin_frame librep LA0 b LR_FRAME) (pin_vm librep LA0 b) (pin_arena librep LA0 b) (ZALLOC (librepPin librep LA0 b)) F 128%N dF st m1 c1 (pre ++ LA0) LBL1 (ac_sp F - 352) []
                  FR fc).
        1: lia. 1: exact AOK. 1: exact NL1. 1: exact LR1. 1: exact DIF. 1: (apply rw_cells_nilC8; lia). 1: (cbn; unfold SU_DS_FRAME; lia).
        1: (clear - A16; Z.div_mod_to_equations; lia). 1: (unfold SU_DS_FRAME; lia). 1: lia. 1: (unfold SU8_RET_CS2; cbn; reflexivity).
        1: exact FRM. }
      intros o d' st' ms' PO. cbv beta. unfold cstr_siteO_SU.cstrSO_post in PO. cbv zeta in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & SOE & FRC & PR2 & RP2 & DK & MF0
                      & DIt & CASE).
      unfold wz in *.
      rewrite (ret_pc_even SU8_RET_CS2) by (unfold SU8_RET_CS2; cbn; lia).
      set (dt := snd (A26D.takeD 128%N dF)) in *.
      pose proof DK as (D_pg & D_cf & D_fe & D_h & D_t & D_ar & D_bl & D_sc & D_an & _).
      assert (NXV : forall a, 0 <= a < ATOP -> ~ winVSU F a) by (intros a Ha X; unfold winVSU in X; clear - Ha X ALO ARS EVO; lia).
      pose proof (pre_keep_rpres8 st (ac_lb F) pre LA0 LBL1 (ac_sp F - 352) (winVSU F) m1 m2 HP1 RP2 NXV) as KEEPB2.
      assert (STR2 : su8_struct m2 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlen8 ex) (if hcrc then 1 else 0)
                       pe pn 0).
      { eapply su8_struct_keep; [exact HBS| exact STR1|]. intros A0 cs RC H1 H2. exact (KEEPB2 hb A0 cs INhb RC H1 H2). }
      assert (BD2 : su8_bands F m2 sv hnv).
      { eapply su8_bands_keep; [| exact BD1]. intros A0 cs RC H1 H2.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO; [exact RC| exact PR2| unfold SU_DS_FRAME; lia| clear - H2 ATR AB47; lia|].
        intros a Ha X. unfold winVSU in X. clear - Ha X H2 EVO. lia. }
      assert (PRA2 : presSU F (winArmSU F) m m2).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA1|]. eapply SU_A15_lib.presSU_mono; [| exact PR2]. intros a X. left. exact X. }
      assert (MF2 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0) d dt) by (eapply mf_trans; [exact MF1| exact MF0| gzt8; lia| lia]).
      rewrite Z.add_0_r in MF2.
       
      destruct STR2 as (S21 & S22 & S23 & S24).
      change [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 (xlen8 ex)); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 pn); C4 (Z_to_bv 64 0);
              CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]
        with ([C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 (xlen8 ex)); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 pn); C4 (Z_to_bv 64 0);
               CB 4 (repeat (Z_to_bv 8 0) 4)] ++ [C8 (Z_to_bv 64 0)] ++ [C4 (Z_to_bv 64 0)]) in S22.
      apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in S22 as [S22a S22].
      apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in S22 as [S22b S22c].
      cbn [cells_size csize Nat.add] in S22b, S22c.
      replace (blk_addr hb + 40 + Z.of_nat 32) with (blk_addr hb + 16 + 56) in S22b by lia.
      replace (blk_addr hb + 40 + Z.of_nat 32 + Z.of_nat 8) with (blk_addr hb + 80) in S22c by lia.
       
      assert (FIN : forall (pre' : list block) (o' : option (list Z)) (cb : block) (pcm : Z) (dE : DS) (cE : vmc) (m3 : mem),
                 su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre' dE st' m3 cE ->
                 (forall x, In x pre -> In x pre') ->
                 hbufO m3 pre' ex eb pe -> hbufO m3 pre' nm nb pn -> hbufO m3 pre' o' cb pcm ->
                 (o' <> None -> cb <> hb /\ (ex <> None -> cb <> eb) /\ (nm <> None -> cb <> nb)) ->
                 (forall l, o' = Some l -> In 0 l) ->
                 rw_cells psegsUS m3 (blk_addr hb + 16) [C4 (Z_to_bv 64 (if text then 1 else 0)); CB 4 (repeat (Z_to_bv 8 0) 4);
                                                         C8 (Z_to_bv 64 time); C4 (Z_to_bv 64 (Z.of_N xf)); C4 (Z_to_bv 64 (Z.of_N os))] ->
                 rw_cells psegsUS m3 (blk_addr hb + 40) [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 (xlen8 ex)); C4 (Z_to_bv 64 0);
                                                         C8 (Z_to_bv 64 pn); C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)] ->
                 rw_cells psegsUS m3 (blk_addr hb + 16 + 56) [C8 (Z_to_bv 64 pcm)] ->
                 rw_cells psegsUS m3 (blk_addr hb + 80) [C4 (Z_to_bv 64 0)] ->
                 rw_cells psegsUS m3 (blk_addr hb + 84) [C4 (Z_to_bv 64 (if hcrc then 1 else 0))] ->
                 rw_cells psegsUS m3 (blk_addr hb + 88) [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)] ->
                 implM psegsUS (HT8.hdr_hset8 ps_so set_so_ps slot hnv ds1 z1 hn1 rw (HT8.hdr_rec8 text time os xf hcrc ex nm o') dE) st'
                   (arm_postSU librep hp F 8%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
                   (MS (mkR (Z_to_bv 64 SU8_RET_CS2) (Z_to_bv 64 (ac_sp F - 352)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2
                            (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9 (Z_to_bv 64 pcm) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 rw) (Z_to_bv 64 pv)
                            (Z_to_bv 64 (blk_addr hb + 16)) x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                       FR (Z_to_bv 64 SU8_SETH) fc None m3 (seg_rom psegsUS))).
      { intros pre' o' cb pcm dE cE m3 K3 INC HBE3 HBN3 HBC3 DC3 NUL3 T1 T2 T3 T4 T5 T6.
        eapply (su8C_seth TAIL F d dE m m3 st' cE sv LA0 pre' b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc ex nm o' hb eb nb cb pe pn pcm
                  FR fc);
          [ exact AOK | exact ROOM | exact K3 | | exact TR | exact OSR | exact XFR | exact HBE3 | exact HBN3 | exact HBC3
          | exact DE | exact DN | exact DC3 | exact NULN | exact NUL3 | exact FRM ].
        split; [exact T1|]. split.
        { change [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 (xlen8 ex)); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 pn); C4 (Z_to_bv 64 0);
                  CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 pcm); C4 (Z_to_bv 64 0)]
            with ([C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 (xlen8 ex)); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 pn); C4 (Z_to_bv 64 0);
                   CB 4 (repeat (Z_to_bv 8 0) 4)] ++ [C8 (Z_to_bv 64 pcm)] ++ [C4 (Z_to_bv 64 0)]).
          apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact T2|].
          apply (proj2 (rw_cells_app psegsUS _ _ _ _)). cbn [cells_size csize Nat.add].
          split; [replace (blk_addr hb + 40 + Z.of_nat 32) with (blk_addr hb + 16 + 56) by (clear; lia); exact T3|].
          replace (blk_addr hb + 40 + Z.of_nat 32 + Z.of_nat 8) with (blk_addr hb + 80) by (clear; lia). exact T4. }
        split; [exact T5| exact T6]. }
      destruct o as [bs|]; cbv iota in CASE.
      +  
        destruct CASE as (p & A & Ed' & Ea0 & RBR & LIVE & NL2 & LR2 & CEL2 & LEN2 & BYT2 & NUL2). subst d' a0.
        set (cbk := (p, A, 16 + zlength bs) : block) in *.
        pose proof RBR as (RA1 & RA2 & RA3 & RA4 & RA5).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.zgrant_fields dt p (16 + zlength bs)) as (G_ar & G_h & G_t & G_bl & _).
        pose proof NL2 as (_ & _ & _ & _ & _ & HP2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI2 & _).
        assert (NIN : ~ In cbk pre).
        { intros Hin. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as ND.
          rewrite map_app in ND. apply NoDup_app_remove_l in ND. cbn [app map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
          apply NI. apply in_map. apply in_or_app. left. apply in_or_app. left. exact Hin. }
        assert (NHB : cbk <> hb) by (intros E; apply NIN; rewrite E; exact INhb).
        assert (PCT : d_pc dt <= d_fe dt) by (pose proof (vw_cur _ (di_wf _ DIt)) as X; lia).
        assert (MF3 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0) d (ZG dt p (16 + zlength bs)))
          by (eapply mf_trans; [exact MF2| exact (zgrant_mf8 dt p _ PCT)| gzt8; lia| lia]).
        rewrite Z.add_0_r in MF3.
        lazymatch type of LR2 with librepPin _ _ _ _ _ (pws ?c) _ _ => set (ct := c) in * end.
        assert (K2 : su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb (cbk :: pre) (ZG dt p (16 + zlength bs)) st' m2
                       (ZC ct A (16 + zlength bs))).
        { split.
          { exists LBL1. apply su8_minvb_of_NL; [exact NL2|].
            change (pws (ZC ct A (16 + zlength bs))) with (pws ct).
            exact (pin_arena librep LA0 b m2 _ (pws ct) (pre ++ LA0) LBL1 dt p A (16 + zlength bs) G_ar G_h G_t G_bl LR2). }
          split; [rewrite G_ar, D_ar, PA1; reflexivity|].
          split; [rewrite G_h, D_h; exact PH1|]. split; [rewrite G_t, D_t; exact PT1|]. split; [rewrite G_bl, D_bl; exact PB1|].
          split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.zgrant_dinv; [exact DIt| clear - LEN2; unfold zlength in *; lia| exact LIVE]|].
          split; [exact MF3|].
          split; [eapply BlkDef.dblk_eqh; [exact BLK1| rewrite G_h, D_h; reflexivity]|].
          split; [exact SLT1|]. split; [rewrite G_h, D_h; exact NTH1|]. split; [exact PWSL1|].
          split; [exact PVR1|]. split; [exact HNR1|]. split; [exact USED1|]. split; [exact RWR1|].
          split; [right; exact INhb|]. split; [exact HBS|].
          split; [exact BD2| exact PRA2]. }
        assert (HBE2 : hbufO m2 (cbk :: pre) ex eb pe) by exact (hbuf_keep m1 m2 pre (cbk :: pre) ex eb pe HBE1 (fun x H => or_intror H) KEEPB2).
        assert (HBN2 : hbufO m2 (cbk :: pre) nm nb pn) by exact (hbuf_keep m1 m2 pre (cbk :: pre) nm nb pn HBN1 (fun x H => or_intror H) KEEPB2).
        assert (HBC2 : hbufO m2 (cbk :: pre) (Some bs) cbk (A + 16)).
        { unfold hbufO. split; [left; reflexivity|]. split; [reflexivity|].
          split; [cbn; clear - LEN2; unfold zlength in *; lia|]. split; [exact CEL2|]. split; [exact BYT2| clear - LEN2; unfold zlength in *; lia]. }
         
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
        eapply (su8_s20 _ (blk_addr hb + 16) (Z_to_bv 64 0) m2 FR fc);
          [ clear - RH1; lia | clear - RH4 AH; lia | clear - RH2; Z.div_mod_to_equations; lia | exact MI2 | exact S22b | ].
        intros m3 MU3 WM3 MI3 C3. apply evt_done.
        assert (K3 : su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb (cbk :: pre) (ZG dt p (16 + zlength bs)) st' m3
                       (ZC ct A (16 + zlength bs))).
        { eapply (SU_A08_lib.su8K_storeH librep hp LR_FRAME F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb (cbk :: pre) _ st' m2 m3 _ hb
                    (blk_addr hb + 16 + 56) (blk_addr hb + 16 + 64));
            [ exact AOK | exact K2 | right; exact INhb | clear - HBS; lia | clear; lia | clear; lia | clear - HBS; lia
            | exact MU3 | exact WM3 | exact MI3 ]. }
        pose proof K2 as ((LBL2 & _ & _ & _ & _ & _ & HP2' & _) & _).
        eapply (FIN (cbk :: pre) (Some bs) cbk (A + 16) _ _ m3 K3 (fun x H => or_intror H));
          [ eapply (hbuf_store st' (ac_lb F) (cbk :: pre) LA0 LBL2 m2 m3 ex eb pe hb (blk_addr hb + 16 + 56) (blk_addr hb + 16 + 64));
            [ exact HP2' | right; exact INhb | exact DE | clear; lia | clear - HBS; lia | exact MU3 | exact WM3 | exact HBE2 ]
          | eapply (hbuf_store st' (ac_lb F) (cbk :: pre) LA0 LBL2 m2 m3 nm nb pn hb (blk_addr hb + 16 + 56) (blk_addr hb + 16 + 64));
            [ exact HP2' | right; exact INhb | intros X; exact (proj1 (DN X)) | clear; lia | clear - HBS; lia | exact MU3 | exact WM3
            | exact HBN2 ]
          | eapply (hbuf_store st' (ac_lb F) (cbk :: pre) LA0 LBL2 m2 m3 (Some bs) cbk (A + 16) hb (blk_addr hb + 16 + 56) (blk_addr hb + 16 + 64));
            [ exact HP2' | right; exact INhb | intros _; exact NHB | clear; lia | clear - HBS; lia | exact MU3 | exact WM3 | exact HBC2 ]
          | | intros l X; injection X as <-; exact NUL2
          | eapply rw_cells_transport; [exact S21| exact MU3| exact WM3| cbn; clear; lia]
          | eapply rw_cells_transport; [exact S22a| exact MU3| exact WM3| cbn; clear; lia]
          | exact C3
          | eapply rw_cells_transport; [exact S22c| exact MU3| exact WM3| cbn; clear; lia]
          | eapply rw_cells_transport; [exact S23| exact MU3| exact WM3| cbn; clear; lia]
          | eapply rw_cells_transport; [exact S24| exact MU3| exact WM3| cbn; clear; lia] ].
        intros _. split; [exact NHB|]. split.
        * intros EX E. apply NIN. rewrite E. revert HBE1. unfold hbufO. destruct ex as [l|]; [intros (Hb & _); exact Hb| congruence].
        * intros NX E. apply NIN. rewrite E. revert HBN1. unfold hbufO. destruct nm as [l|]; [intros (Hb & _); exact Hb| congruence].
      +  
        destruct CASE as (Ed' & Ea0 & NL2 & LR2). subst d' a0.
        lazymatch type of LR2 with librepPin _ _ _ _ _ (pws ?c) _ _ => set (ct := c) in * end.
        assert (K2 : su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dt st' m2 ct).
        { split.
          { exists LBL1. apply su8_minvb_of_NL; [exact NL2| exact LR2]. }
          split; [rewrite D_ar; exact PA1|]. split; [rewrite D_h; exact PH1|]. split; [rewrite D_t; exact PT1|].
          split; [rewrite D_bl; exact PB1|].
          split; [exact DIt|]. split; [exact MF2|]. split; [eapply BlkDef.dblk_eqh; [exact BLK1| exact D_h]|].
          split; [exact SLT1|]. split; [rewrite D_h; exact NTH1|]. split; [exact PWSL1|].
          split; [exact PVR1|]. split; [exact HNR1|]. split; [exact USED1|]. split; [exact RWR1|].
          split; [exact INhb|]. split; [exact HBS|].
          split; [exact BD2| exact PRA2]. }
        pose proof NL2 as (_ & _ & _ & _ & _ & HP2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI2 & _).
        assert (HBE2 : hbufO m2 pre ex eb pe) by exact (hbuf_keep m1 m2 pre pre ex eb pe HBE1 (fun x H => H) KEEPB2).
        assert (HBN2 : hbufO m2 pre nm nb pn) by exact (hbuf_keep m1 m2 pre pre nm nb pn HBN1 (fun x H => H) KEEPB2).
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
        eapply (su8_s20 _ (blk_addr hb + 16) (Z_to_bv 64 0) m2 FR fc);
          [ clear - RH1; lia | clear - RH4 AH; lia | clear - RH2; Z.div_mod_to_equations; lia | exact MI2 | exact S22b | ].
        intros m3 MU3 WM3 MI3 C3. apply evt_done.
        assert (K3 : su8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dt st' m3 ct).
        { eapply (SU_A08_lib.su8K_storeH librep hp LR_FRAME F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre _ st' m2 m3 _ hb
                    (blk_addr hb + 16 + 56) (blk_addr hb + 16 + 64));
            [ exact AOK | exact K2 | exact INhb | clear - HBS; lia | clear; lia | clear; lia | clear - HBS; lia
            | exact MU3 | exact WM3 | exact MI3 ]. }
        eapply (FIN pre None hb 0 _ _ m3 K3 (fun x H => H));
          [ eapply (hbuf_store st' (ac_lb F) pre LA0 LBL1 m2 m3 ex eb pe hb (blk_addr hb + 16 + 56) (blk_addr hb + 16 + 64));
            [ exact HP2 | exact INhb | exact DE | clear; lia | clear - HBS; lia | exact MU3 | exact WM3 | exact HBE2 ]
          | eapply (hbuf_store st' (ac_lb F) pre LA0 LBL1 m2 m3 nm nb pn hb (blk_addr hb + 16 + 56) (blk_addr hb + 16 + 64));
            [ exact HP2 | exact INhb | intros X; exact (proj1 (DN X)) | clear; lia | clear - HBS; lia | exact MU3 | exact WM3 | exact HBN2 ]
          | reflexivity | intros X; exfalso; apply X; reflexivity | intros l X; discriminate X
          | eapply rw_cells_transport; [exact S21| exact MU3| exact WM3| cbn; clear; lia]
          | eapply rw_cells_transport; [exact S22a| exact MU3| exact WM3| cbn; clear; lia]
          | exact C3
          | eapply rw_cells_transport; [exact S22c| exact MU3| exact WM3| cbn; clear; lia]
          | eapply rw_cells_transport; [exact S23| exact MU3| exact WM3| cbn; clear; lia]
          | eapply rw_cells_transport; [exact S24| exact MU3| exact WM3| cbn; clear; lia] ].
  Qed.
End SU8C.
