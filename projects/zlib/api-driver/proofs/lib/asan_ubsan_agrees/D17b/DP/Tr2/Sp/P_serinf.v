(*                      (                          ,                     ; api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/P_serinf.v =
   THE r2 PLAIN K_INF SERIALIZER, the arm_machP field am_ser_inf (Tr2/ArmStmtP l.411):
     ser_inf_P : ser_stmtP (librepP srep_def srep_inf trep tfp) hpP K_INF
                   (ser_inf_streamf (fun t n z st => ZSerPub.ser_inf_pub n z st)).
   FORM:              's DU SerKindsU v2 (1377896f) ser_inf_U_body, carried to plain (one form across builds; agreed with
                 and                     ): at Tr2 LibRepP's librepP / hpP over its Variables srep_def srep_inf trep tfp;
   Section hypotheses in that order: LibRepP's six frame laws (srep_laws), the z_stream read law SREP_INF_ZS (the r2
   public-only serializer reads only the z_stream: total_in / total_out / adler / data_type / msg), the inflate library
   record ZI : zi_libDP srep_inf (    ; its one r2 copy Tr2/Sp/ZiStmtDP,    ). The stream model zser_inf is
   ZSerPub.ser_inf_pub (= ZArmsModel.ZSI by delta).
   ROUTE: the 11-15 D17b/DP/Sp/P_serinf.v (r1 trial edition; replay-free by grep -c), its proof step for step, with:
   - dsl_serialize's K_INF walk = D17b/DP/Tr2/Sp/P_serkinfT.p_dsl_ser_kinf_spec (          's r2 walk sr5, Tr2 port, its unused
     11-15 state / header premises trimmed): so the 11-15 read law SIS and the header table facts (head_rep_lookup_siP,
     A_rihT, ZtRepLawsP, ZFIT / ZIH) are not needed; trep / tfp stay generic;
   - the close:              's Tr2/Sp/A_closeSerP (c794e72a; minvc_close_serP, presP_ser_close, the same statements);
     its LR_FRAME_S from LibRepP.lr_frame_s_ok and the frame laws (11-15: ZtRepLawsP's concrete trep laws);
   - r2 frame: S at SPF + P_S_OFF (r2: 280); pactx_ok's seven conjuncts.
   ser_win's cells: D17b/DP/SerWinP.ser_win_freeP (any memory). The inflate carrier's whave bound: ZtInvU's INF_CAR. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader InflateState DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarrier.   (* GD_WHAVE32 (       ): car_whave *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslState DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP SerWinP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZSerPub.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres P_zmisc P_serraw P_seru32 P_serwin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_serkKT P_serkinfBT P_serkinfT A_closeSerP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section SerInfP.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  (** LibRepP's frame laws (SerKindsU v2's srep_laws, as du/deflateTune_siteO_r2_proof l.131-141) *)
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  (** the z_stream read law (SerKindsU v2's SREP_INF_ZS over ZRepP.zsrep; du/LibRepCurInf_r2_proof l.77's shape) *)
  Hypothesis SREP_INF_ZS : forall m L HA pv z st, srep_inf m L HA pv z st -> exists S, zsrep m pv S z.
  (** the plain inflate entry points (the r2 ZiStmtDP record: zi_mark, zi_getdict) *)
  Hypothesis ZI : zi_libDP srep_inf.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).

  (** the relation's statics frame law (A_closeSerP's LR_FRAME_S) from LibRepP.lr_frame_s_ok *)
  Lemma lr_frame_s_si : forall m m' d ps LA LBL, LIB m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> LIB m' d ps LA LBL.
  Proof.
    intros m m' d ps LA LBL LR FR AB.
    eapply lr_frame_s_ok; [exact srep_def_frame| exact srep_inf_frame| exact trep_frame| exact trep_fp| exact LR| exact FR| exact AB].
  Qed.

  Theorem ser_inf_P : @ser_stmtP rc LIB hpP K_INF
      (ser_inf_streamf (fun (t : DslZlib.zt) (n : Z) (z : zstrm) (st : inflate_state) => ZSerPub.ser_inf_pub n z st)).
  Proof.
    intros F d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m
           AOK MC DI S0 Hi NTH SF -> -> -> RA -> -> -> -> FRM.
    assert (OI : exists z ist, o = ZO_inf z ist /\ stream = ZSerPub.ser_inf_pub n z ist)
      by (destruct o; cbn in SF; try discriminate SF; injection SF as <-; eauto).
    destruct OI as (z & ist & -> & ->).
    pose proof MC as (LA & LBL & errv & V & REL & WF & PCS & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct (SerWinP.ser_win_freeP m) as (junk & SW).
    assert (RAE : bv_unsigned ra mod 2 = 0) by (destruct RA as [-> | ->]; reflexivity).
    (* the slot: its handle, its representation, its arena block *)
    set (e := nthN i (d_h d) h_empty) in *.
    assert (INE : In e (d_h d)) by (unfold e; rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ WF); lia).
    assert (NR : 0 <= n < 2^64)
      by (pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) e INE) as (_ & X); rewrite NTH in X; exact X).
    pose proof LR as (HA & LRX).
    pose proof LRX as ((_ & _) & (TR & SLR) & _ & _ & _ & _ & _ & _ & _ & ZTI & _).
    destruct ZTI as (_ & _ & _ & _ & _ & _ & _ & _ & ZCAR & _).   (* ZtInvU: the 9th, INF_CAR *)
    pose proof (SLR (N.to_nat i) ltac:(lia)) as SRi. rewrite <- !nthN_nth in SRi. fold e in SRi. rewrite NTH in SRi.
    set (pv := nthN i (pws c) 0) in *.
    set (L := bmap (d_blocks d) LBL) in *.
    destruct SRi as (_ & HPV & (blk & Hblk & EPV & SZ) & SREP). cbn [hpP] in HPV.
    set (LB := ac_lb F ++ LA ++ LBL) in *.
    assert (INBLK : In blk LB)
      by (unfold LB; apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ Hblk)).
    pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INBLK) as (B1 & B2 & B3 & B4 & B5).
    change (Z.of_N SIZEOF_z_stream) with 112 in SZ.
    (* a library block of the stream lies in the heap *)
    assert (LBLH : forall a, in_block LBL a -> 0 < a < ATOP /\ (a < AddrP.img_lo \/ AddrP.img_hi <= a)).
    { intros a (b & Hb & Hr). assert (HbL : In b LB) by (unfold LB; apply in_or_app; right; apply in_or_app; right; exact Hb).
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & Q2 & Q3 & Q4 & Q5). lia. }
    (* the z_stream's cells (the read law) *)
    destruct (SREP_INF_ZS m L HA pv z ist SREP) as (S & ZS).
    assert (PVLO : pv + 112 <= blk_addr blk + blk_size blk) by lia.
    unfold wz in *.
    epose proof (p_dsl_ser_kinf_spec srep_inf srep_inf_frame ZI (ac_sp F) (ac_lo F) (ac_ab F) (ac_sp F + P_S_OFF) pv n S s LB L HA z ist
                   [] m errv junk FR fc) as KINF.
    unfold P_S_OFF in KINF.
    eapply evt_mono.
    { eapply KINF.
      - exact MEMI.
      - exact ST.
      - exact CE.
      - unfold ZI_STACK_P. lia.
      - exact A16.
      - lia.
      - exact AB47.
      - exact RAE.
      - reflexivity.
      - exact FRM.
      - clear - A16. Z.div_mod_to_equations. lia.
      - lia.
      - lia.
      - unfold PS_cells0, P_S_OFF in S0. exact S0.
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
      - unfold SERWINP. lia.
      - intros a Ha. pose proof (LBLH a (fp_blks_in_block _ _ _ _ Ha)). unfold SERWINP. lia.
      - (* GD_WHAVE32 (       ): the slot's state keeps the inflate carrier *)
        exact (proj2 (InflateCarrier.car_whave _ (proj1 (ZCAR e z ist INE ltac:(rewrite NTH; reflexivity))))). }
    intros ms' PO.
    destruct PO as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & fc' & m' & errv' & junk' & -> & FRM'
                    & PRA & MI' & ST' & HP' & ERR' & AUX' & SREP' & SW' & SC').
    assert (PR : rpres LB (ac_sp F) (serXP (ac_lo F) (ac_sp F)) m m').
    { eapply rpres_weaken; [exact PRA| lia| intros b Hb; exact Hb|].
      intros a X. unfold pkinf_X, serXP, SERWINP, P_S_OFF in *. lia. }
    unfold ser_postP. exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc', m'.
    split; [reflexivity|]. split; [exact FRM'|].
    split.
    { exists c. eapply (minvc_close_serP LIB hpP lr_frame_s_si F d s m m' c LA LBL errv errv');
        [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG
        | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact AOK| exact PR| exact MI'| exact ST'| exact HP'| exact ERR'| exact AUX'
        | exact PCS]. }
    split; [unfold PS_cellsN, wz, P_S_OFF; cbv zeta; cbn [app] in SC'; unfold pscells in SC'; exact SC'|].
    exact (presP_ser_close F s LA LBL m m' HP AOK PR).
  Qed.
End SerInfP.
