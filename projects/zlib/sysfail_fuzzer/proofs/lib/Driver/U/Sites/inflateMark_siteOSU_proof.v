(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame MState.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import minvc_close_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import inflateMark_siteOSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma imk_rpres_stkSU : forall `{rc : runConstT} LB SP (X : Z -> Prop) (m m' : mem) lo hi,
  rpres LB SP X m m' -> stk psegsUS m lo hi -> SP <= lo -> (forall a, lo <= a < hi -> ~ X a) -> stk psegsUS m' lo hi.
Proof.
  intros rc LB SP X m m' lo hi HP ST HS NX. destruct ST as (H0 & H1 & HW). split; [exact H0|]. split; [exact H1|].
  intros i Hi. destruct (HP i ltac:(lia) ltac:(left; lia) ltac:(apply NX; lia)) as [E W]. destruct (HW i Hi) as [W0 [b Hb]].
  split; [apply W, W0|]. exists b. unfold mrd in *. rewrite E. exact Hb.
Qed.

Section ImkSiteOSUProof.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable hfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU librep.                    
  Hypothesis LR_VM : LR_VM_lawSU librep.                              
  Hypothesis LR_SLOT_INF : LR_SLOT_INF_lawSU librep srep_inf trep tfp hfp.    
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawSU librep.                        
  Hypothesis MARK : ZiStmt2DUE.inflateMark_stmtU_e srep_inf.          

  Theorem inflateMark_siteOSU_proof : inflateMark_siteOSU_stmt librep hp.
  Proof using LR_FRAME_S LR_VM LR_SLOT_INF LR_ZSTRM MARK.
    unfold inflateMark_siteOSU_stmt.
    intros F d st m c slot z ist hnv sp frame x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
           x27 x28 x29 x30 x31 FR fc AOK MC SLT NTH FRC FRB SP16 SPD LOD EVEN FRM.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & ALO & ALD & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold INFLATEMARK_DEPTH_SU, ZI_STACK_U, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *.
    assert (HPS : h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist)) by (rewrite NTH; reflexivity).
     
    destruct (LR_SLOT_INF m d (pws c) LA LBL slot z ist LR SLT HPS (ex_intro _ st (ex_intro _ (ac_lb F) HP))) as (HA & SREP & _).
    destruct (LR_ZSTRM m d (pws c) LA LBL slot (ZO_inf z ist) LR SLT HPS (or_intror (ex_intro _ z (ex_intro _ ist eq_refl))))
      as (p & A & t & INA & EPV & ROOM).
    set (pv := nthN slot (pws c) 0) in *.
    assert (INL : In (p, A, t) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right. apply in_or_app; left.
      first [ apply In_lib_arena; exact INA
            | unfold lib_arena in INA; rewrite <- (firstn_skipn (length LA - 3) LA); apply in_or_app; left; exact INA ]. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INL) as RB. unfold rblock_range in RB. cbn [blk_addr blk_size fst snd] in RB.
    assert (PV8 : pv mod 8 = 0) by (first [rewrite EPV | rewrite <- EPV]; clear -RB; Z.div_mod_to_equations; lia).
     
    destruct (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [ST1 ST2].
     
    eapply evt_cut.
    { eapply (MARK st (ac_lb F ++ LA ++ LBL) (LibBlkMap.bmap (d_blocks d) LBL) HA m FR fc (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))
                   x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                   x26 x27 x28 x29 x30 x31 (ac_lo F) (ac_ab F) pv z ist).
      unfold zi_pure_pre. rewrite !unsigned_lit by lia.
      split; [exact SREP|]. split; [exact HP|]. split; [exact ERR|]. split; [exact AUX|]. split; [exact MEMI|].
      split; [exact ST1|]. split; [exact ALO|]. split; [unfold ZI_STACK_U; lia|]. split; [lia|]. split; [exact AB47|].
      split; [exact SP16|]. split; [reflexivity|]. split; [exact EVEN|]. split; [exact FRM|].
      split; [lia|]. split; [exact PV8|]. split.
      - right; right. exists (p, A, t). split; [exact INL|]. cbn [blk_addr blk_size fst snd]. change ZSTRM_SIZE' with 112. lia.
      - intros b0 blk _ Hblk. apply in_or_app; right. apply in_or_app; right. eapply LibBlkMap.bmap_In. exact Hblk. }
    cbv beta. intros ms' [MK (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m'
                             & -> & FRM' & HP' & ERR' & AUX' & MI' & ST' & PR' & SREP')].
    rewrite unsigned_lit in ST', PR' by lia.
    apply evt_done.
     
    assert (FRC' : rw_cells psegsUS m' sp frame).
    { eapply rpres_rw_cells; [exact PR'| exact FRC| left; lia| intros a _ Xa; exact Xa]. }
    assert (ST2' : stk psegsUS m' sp (ac_sp F)) by (eapply imk_rpres_stkSU; [exact PR'| exact ST2| lia| intros a _ Xa; exact Xa]).
    assert (STm' : stk psegsUS m' (ac_lo F) (ac_sp F)) by (eapply stk_merge; [exact ST'| exact ST2'| lia]).
    assert (PRD : rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - SU_DS_FRAME) (fun _ => False) m m').
    { eapply rpres_weaken; [exact PR'| unfold SU_DS_FRAME; lia| intros b Hb; exact Hb| intros a Xa; exact Xa]. }
    destruct (minvc_close_pure librep hp LR_FRAME_S LR_VM F d st m m' c LA LBL V REL WF CH SCR HP BRK LR AEF SO PAY CFG IB1 IB2 IB3
                UP UR SYS SB GZ AOK PRD HP' ERR' AUX' MI' STm') as [MC' PRS].
    unfold imk_postOSU. split; [exact MK|].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact MC'|]. split; [exact FRC'| exact PRS].
  Qed.
End ImkSiteOSUProof.
