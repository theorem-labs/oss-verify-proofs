(*                      (                          ;                     ): the UBSan arm_machP field am_ser_inf (     
   D17b/DU/Tr2/ArmStmtP.v 57331415 l.417), i.e. ArmStmtP.ser_stmtP K_INF at DU LibRepP's librepP / hpP, with
   zser_inf := ZSerPub.ser_inf_pub (ZArmsModel.ZSI by delta):              's header D17b/DU/Tr2/Sp/SerKindsU.v (v2 1377896f),
   ser_inf_U_body = srep_laws -> SREP_INF_ZS -> zi_libDU srep_inf -> ser_stmtP .. K_INF (ser_inf_streamf ..).
   Tree path D17b/DU/Tr2/Sp/U_serinfT.v.
   Route: the plain r2 glue of           /            (11-15 D17b/DP/Sp/P_serinf.v ser_inf_P, its structure) at the DU names:
   - the machine: D17b/DU/Tr2/Sp/U_serinfW.kiu_spec (mine: the r2 UBSan dsl_serialize K_INF walk, the zlib calls
     ZiStmtDU.zi_mark / zi_getdict as premises in the      contract form);
   - the slot: librepPx's slot_rep (in_lib_arena, srep_inf), the z_stream cells by SREP_INF_ZS, is_whave <= 32768 by
     librepPx's ztinv (INF_CAR, InflateCarrier.car_whave);
   - ser_win's cells: D17b/DU/Tr2/Sp/SerWinU.ser_win_freeU (             );
   - the close: D17b/DU/Tr2/Sp/SerFrameU.minvc_close_serU / presP_ser_closeU (             ; the DU r2 port of 11-15
     D17b/DP/Sp/A_closeSerP.v) over the fine frame law LibRepP.lr_frame_s_ok (srep_laws items 1, 2, 5, 6). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateApi2 InflateCarrier.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZSerPub.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes Frame Step.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import H_serbytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD SpinePure LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU SerKindsU SerWinU SerFrameU U_serinfW.   (* full names *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section SerInfU.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  (** the header's three premises (SerKindsU v2, ser_inf_U_body), in order *)
  Hypothesis SRL : SerKindsU.srep_laws srep_def srep_inf trep tfp.
  Hypothesis SREP_INF_ZS : forall m L HA pv z st, srep_inf m L HA pv z st -> exists S, ZRepU.zsrep m pv S z.
  Hypothesis ZI : zi_libDU srep_inf.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).

  Lemma srl_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Proof. destruct SRL as (_ & X & _). exact X. Qed.

  (** the relation's fine frame law (statics + 88) at librepP, from srep_laws items 1, 2, 5, 6 (11-15 P_serinf.v l.80) *)
  Lemma lr_frame_s_kiu : forall m m' d ps LA LBL, LIB m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> LIB m' d ps LA LBL.
  Proof.
    intros m m' d ps LA LBL LR FR AB. destruct SRL as (SDF & SIF & _ & _ & TFR & TFP).
    eapply lr_frame_s_ok; [exact SDF| exact SIF| exact TFR| exact TFP| exact LR| exact FR| exact AB].
  Qed.

  (** THE FIELD am_ser_inf (11-15 D17b/DP/Sp/P_serinf.v l.88 ser_inf_P, at the DU names and the r2 walk) *)
  Theorem ser_inf_U_core :
    ser_stmtP LIB hpP K_INF (ser_inf_streamf (fun (t : DslZlib.zt) (n : Z) (z : zstrm) (st : inflate_state) => ZSerPub.ser_inf_pub n z st)).
  Proof.
    intros F d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m
           AOK MC DI S0 Hi NTH SF -> -> -> RA -> -> -> -> FRM.
    assert (OI : exists z ist, o = ZO_inf z ist /\ stream = ZSerPub.ser_inf_pub n z ist)
      by (destruct o; cbn in SF; try discriminate SF; injection SF as <-; eauto).
    destruct OI as (z & ist & -> & ->).
    pose proof MC as (LA & LBL & errv & V & REL & WF & PCS & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct (SerWinU.ser_win_freeU m) as (junk & SW).
    assert (RAE : bv_unsigned ra mod 2 = 0) by (destruct RA as [-> | ->]; reflexivity).
    (* the slot: its handle, its representation, its arena block *)
    set (e := nthN i (d_h d) h_empty) in *.
    assert (INE : In e (d_h d)) by (unfold e; rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ WF); lia).
    assert (NR : 0 <= n < 2^64)
      by (pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) e INE) as (_ & X); rewrite NTH in X; exact X).
    pose proof LR as (HA & LRX).
    pose proof LRX as ((_ & _) & (TR & SLR) & _ & _ & _ & _ & _ & _ & _ & ZTI & _).
    destruct ZTI as (_ & _ & _ & _ & _ & _ & _ & _ & ZCAR & _).
    pose proof (SLR (N.to_nat i) ltac:(lia)) as SRi. rewrite <- !nthN_nth in SRi. fold e in SRi. rewrite NTH in SRi.
    set (pv := nthN i (pws c) 0) in *.
    set (L := bmap (d_blocks d) LBL) in *.
    destruct SRi as (_ & HPV & (blk & Hblk & EPV & SZ) & SREP). cbn [hpP] in HPV.
    set (LB := ac_lb F ++ LA ++ LBL) in *.
    assert (INBLK : In blk LB)
      by (unfold LB; apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact (pay_arena_sub _ _ Hblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INBLK) as (B1 & B2 & B3 & B4 & B5).
    change (Z.of_N SIZEOF_z_stream) with 112 in SZ.
    (* a library block of the stream lies in the heap *)
    assert (LBLH : forall a, in_block LBL a -> 0 < a < ATOP /\ (a < AddrU.img_lo \/ AddrU.img_hi <= a)).
    { intros a (b & Hb & Hr). assert (HbL : In b LB) by (unfold LB; apply in_or_app; right; apply in_or_app; right; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & Q2 & Q3 & Q4 & Q5). lia. }
    (* the z_stream cells: the header's read law *)
    destruct (SREP_INF_ZS m L HA pv z ist SREP) as (S & ZS).
    unfold wz in *.
    eapply evt_mono.
    { eapply (U_serinfW.kiu_spec srep_inf srl_inf_frame ZI (ac_sp F) (ac_lo F) (ac_ab F) (ac_sp F + P_S_OFF) pv n S s LB L HA z ist []
                m errv junk FR fc).
      - exact MEMI.
      - exact ST.
      - exact CE.
      - lia.
      - exact A16.
      - lia.
      - exact AB47.
      - exact RAE.
      - reflexivity.
      - exact FRM.
      - unfold P_S_OFF. clear - A16. Z.div_mod_to_equations. lia.
      - unfold P_S_OFF. lia.
      - unfold P_S_OFF. lia.
      - unfold scells. rewrite firstn_nil. unfold PS_cells0, wz in S0. exact S0.
      - exact SREP.
      - exact HP.
      - exact ERR.
      - exact AUX.
      - lia.
      - rewrite EPV. clear - B2. Z.div_mod_to_equations. lia.
      - right; right. exists blk. split; [exact INBLK|]. unfold ZSTRM_SIZE'. lia.
      - intros b blk' _ Hb. unfold LB. apply in_or_app; right; apply in_or_app; right. exact (bmap_In _ _ _ _ Hb).
      - intros a [Ha|Ha].
        + unfold fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha. lia.
        + pose proof (LBLH a (fp_blks_in_block _ _ _ _ Ha)). lia.
      - exact ZS.
      - exact NR.
      - exact SW.
      - unfold U_serinfW.SERWIN. lia.
      - intros a Ha. pose proof (LBLH a (fp_blks_in_block _ _ _ _ Ha)). unfold U_serinfW.SERWIN. lia.
      - (* GD_WHAVE32: the slot's state keeps the inflate carrier *)
        exact (proj2 (InflateCarrier.car_whave _ (proj1 (ZCAR e z ist INE ltac:(rewrite NTH; reflexivity))))). }
    intros ms' PO.
    destruct PO as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & fc' & m' & errv' & -> & FRM'
                    & PRA & MI' & ST' & HP' & ERR' & AUX' & SREP' & SC').
    assert (PR : rpres LB (ac_sp F) (SerFrameU.serXU (ac_lo F) (ac_sp F)) m m').
    { eapply rpres_weaken; [exact PRA| lia| intros b Hb; exact Hb|].
      intros a X. unfold U_serinfW.kinf_X, SerFrameU.serXU, U_serinfW.SERWIN, P_S_OFF in *. lia. }
    unfold ser_postP. exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc', m'.
    split; [reflexivity|]. split; [exact FRM'|].
    split.
    { exists c. eapply SerFrameU.minvc_close_serU;
        [exact lr_frame_s_kiu| exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
        | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact AOK| exact PR| exact MI'| exact ST'| exact HP'| exact ERR'| exact AUX'
        | exact PCS]. }
    split; [unfold PS_cellsN, wz; cbv zeta; cbn [app] in SC'; exact SC'|].
    eapply SerFrameU.presP_ser_closeU; [exact HP| exact AOK| exact PR].
  Qed.
End SerInfU.

(** THE FIELD, at the header's type (D17b/DU/Tr2/Sp/SerKindsU.v v2 1377896f) *)
Theorem ser_inf_U {rc : runConstT} : SerKindsU.ser_inf_U_stmt.
Proof. intros srep_def srep_inf trep tfp SRL ZS ZI. exact (ser_inf_U_core srep_def srep_inf trep tfp SRL ZS ZI). Qed.
