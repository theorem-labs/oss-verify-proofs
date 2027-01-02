(*                             (claim                            ;     step 1; for                ): the PROOF of
                                           (        , this seat's UBSan twin) at the concrete DU instance
   librep := D17b/DU/Tr2/LibRepP.librepP srep_def srep_inf trep tfp (         ,         ), hp := LibRepP.hpP, in       's form:
     inflateMark_siteO_r2_proof : forall srep_def srep_inf trep tfp, <the LibRepP laws it uses, by name> ->
       (ZI : D17b/DU/Tr2/Sp/ZiStmtDU.zi_libDU srep_inf) -> inflateMark_siteO_r2_stmt (librepP srep_def srep_inf trep tfp) hpP.
   The UBSan twin of          's plain proof                                                                (        ), whose text it
   is word for word except (             , counted replacements): the UBSan image and vocabulary (D17b/DU/AddrU, DUImg, DU RMalloc*,
   DU StdioFiles, DU RDriver_iface, D17b/DU/Tr2/{PSpFrame, ArmStmtP, LibRepP}, D17b/DU/Sp/USpPres); the DU contract record
   ZiStmtDU.zi_libDU (      ,         ) and its stack constant ZI_STACK_U;                                 (this seat's DU twin);
   pactx_ok keeps 6 conjuncts on UBSan (           C1 is plain only). The steps are the 11-15 D17b/DP/Sp/P_queryO.v l.365-396 (the
   slot's srep_inf and stream block from LibRepP.lux_slot_rep, the client range, the stream's blocks in the heap picture, the call
   through zi_mark), then the re-frame after the pure call (minvc_close_pure). The contract ZI stays a premise (RULING    ).
   Tree path: D17b/DU/Tr2/Sites/inflateMark_siteO_r2_proof.v. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import minvc_close_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import inflateMark_siteO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ImkProof.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  (** the LibRepP laws the re-frame uses (LibRepP.lr_frame_s_ok's; 11-15 P_queryO.v l.169-179, same names) *)
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  (** the inflate contract record (11-15 P_queryO.v l.186 ZI; RULING      stays a premise) *)
  Hypothesis ZI : zi_libDU srep_inf.

  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).

  Theorem inflateMark_siteO_r2_proof : inflateMark_siteO_r2_stmt LIB hpP.
  Proof.
    unfold inflateMark_siteO_r2_stmt.
    intros F d st m c slot z ist hnv x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MC SLT NTH EVEN FRM.
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof LR as [HA LRX].
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (lux_slot_rep LRX (N.to_nat slot) SLT') as SR.
    rewrite nthN_nth in NTH. rewrite nthN_nth.
    unfold slot_rep in SR. rewrite NTH in SR. cbn [h_kind h_p kind_of] in SR.
    destruct SR as (_ & HPV & ILA & SREP). cbn [hpP] in HPV.
    destruct ILA as (sblk & INsblk & EPV & SBSZ).
    set (pv := nth (N.to_nat slot) (pws c) 0) in *.
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact (pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as RB. unfold rblock_range in RB.
    assert (ZS1 : ac_lo F + ZI_STACK_U <= ac_sp F) by (unfold ZI_STACK_U; lia).
    assert (PV8 : pv mod 8 = 0) by (rewrite EPV; clear -RB; Z.div_mod_to_equations; lia).
    assert (CR : rclient_range (ac_lb F ++ LA ++ LBL) (ac_sp F) pv ZSTRM_SIZE').
    { right; right. exists sblk. split; [exact INsblkL|]. rewrite EPV. change ZSTRM_SIZE' with 112. change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ. lia. }
    assert (BLK : forall b blk, In b (inf_blks ist) -> bmap (d_blocks d) LBL b = Some blk -> In blk (ac_lb F ++ LA ++ LBL)).
    { intros b0 blk Hb0 Hblk. apply in_or_app. right. apply in_or_app. right. eapply bmap_In. exact Hblk. }
    (* ==== the call: ZI's zi_mark (zi_pure_pre at sp = SPF) ==== *)
    eapply evt_cut.
    { eapply ((zi_mark _ ZI) st (ac_lb F ++ LA ++ LBL) (bmap (d_blocks d) LBL) HA m FR fc errv) with (lo := ac_lo F) (ab := ac_ab F) (z := z) (ist := ist).
      unfold zi_pure_pre. rewrite !unsigned_lit by lia.
      split; [exact SREP|]. split; [exact HP|]. split; [exact ERR|]. split; [exact AUX|]. split; [exact MEMI|].
      split; [exact ST|]. split; [exact CE|]. split; [exact ZS1|]. split; [lia|]. split; [exact AB47|].
      split; [exact A16|]. split; [reflexivity|]. split; [exact EVEN|]. split; [exact FRM|].
      split; [lia|]. split; [exact PV8|]. split; [exact CR| exact BLK]. }
    cbv beta. intros ms' [MK (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & errv' & -> & FRM' & HP' & ERR' & AUX' & MI' & ST' & PR' & SREP')].
    rewrite unsigned_lit in ST', PR' by lia.
    apply evt_done.
    (* ==== the re-frame after the pure call ==== *)
    destruct (minvc_close_pure LIB hpP (lr_frame_s_ok _ _ _ srep_def_frame srep_inf_frame _ trep_frame trep_fp) (lr_vm_ok _ _ _ _)
                F d st m m' c LA LBL errv' V REL WF BAND CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 UP UR AOK PR' HP' ERR' AUX' MI' ST')
      as [MC' PRS].
    unfold imk_postO. split; [exact MK|].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact MC'| exact PRS].
  Qed.
End ImkProof.
