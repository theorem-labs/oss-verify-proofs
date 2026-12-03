(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflSafeDefsA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader Deflate RefDeflatePost.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA ZdDeflRepA ZdDeflW4A ZdDeflW4PreA ZdDeflW4RunA ZdDeflW4PostA ZdDeflW4KeepA ZdDeflW4E12A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKit2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflOblA DeflInstA DStA6a_Y.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DU.Zd Require ZdDfactsWAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflTopWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdNormW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiDeflM0U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepD ZtMsgKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA DeflBlkApi6a DeflKit6a DeflKitA6a DeflApiF6a DeflPremA TreesApiF6a FrameA BtFrameFk6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require BridgeKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflHkzA ZdDeflNiA HnzBadFlushA HnzEarlyReturnA HnzEntryInputA HnzCursorA HnzPreE HnzRunE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflApiF6aE DeflKit6aE DeflKitA6aE DeflBlkApi6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqDeflate2U ZdDeflGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZsPtrsZin0S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz DeflateHdrpDef.
Import ListNotations.
Open Scope Z_scope.
Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module BK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.BridgeKit.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation K := ZcDeflStmtA.DEFL_STACK_A.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Section Top.
Context {rc : runConstT}.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
Local Notation SAFEG := (DeflTopWA.SAFEW DeflSafeDefsA.CSAFEA).
Hypothesis DRG : forall fx : OP.FPState, DeflApiF6aE.deflate_run6agFE (fx := fx) AHEAPa ZdLiftKit2A.ROMA K SAFEG.
Hypothesis SMALLOC : forall fx : OP.FPState, BtFrameFk6a.stack_malloc_run6aPFk (fx := fx) AHEAPa 1.
Hypothesis FREL : FrameA.fake_release_a AHEAPa.
Theorem hnz_of_erun : ZdDeflHkzA.HNZ_stmtA AI.
Proof.
  unfold ZdDeflHkzA.HNZ_stmtA, ZdDeflNiA.deflate_hkNiA.
  set (hk := GzRepsCAU.HKA_ZC).
  assert (ZA : 0 < ZRepA.hka_za hk < 2^64) by (vm_compute; split; reflexivity).
  assert (ZF : 0 < ZRepA.hka_zf hk < 2^64) by (vm_compute; split; reflexivity).
  assert (H0 : 0 <= ZRepA.hka_hdr hk) by reflexivity.
  intros L RNG st LBk m BL HA t LA header FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv flush inp outp out_cap inb z ds junk
         SCOPE SR G0 EHD TR HF HDP HNUL LSL LLB LFK LBK PVB HP LBA AFR FAM FA8 MI RTC STK LOA LOK
         SPT SP16 SSH SSW ETP RA2 FRM TT DC CKT PVI PVL SAP CUR BI BYR IL OUT OC I0 O0 OIMG I47 O47
         ISP OSP OAP OFK ISL OSL OW INB PSL OLV FKB FKV RSTK RSSH RIMG RIMS FL6 DB.
  destruct (Z.eq_dec flush Z_TREES) as [F6|NE].
  { eapply (HnzBadFlushA.hnz_badflush AI hk ZA ZF H0 L RNG st LBk m BL HA header FR fc
      ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv flush inp outp out_cap inb z ds junk); eassumption. }
  assert (FL : Z_NO_FLUSH <= flush <= Z_BLOCK).
  { clear - FL6 NE. unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES in *. lia. }
  destruct (Z.eq_dec out_cap 0) as [OZ|OA].
  { assert (INZ : zlength inb <> 0 -> 0 < inp < 2^64).
    { intros NL. assert (NL' : inb <> []) by (intro E; apply NL; rewrite E; reflexivity).
      specialize (I47 NL'). destruct (INB NL') as [[_ NIL]|[POS _]].
      - contradiction.
      - pose proof (zlength_nonneg inb) as LEN. clear - LEN I47 POS. lia. }
    exact (HnzEarlyReturnA.hnz_early_return AI hk ZA ZF H0 L RNG st LBk m BL HA header FR fc
      ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv flush inp outp out_cap inb z ds junk SR G0 HDP LBK PVB HP MI RTC STK LOA LOK SPT SP16 SSH FRM TT DC CKT
      PVI PVL SAP CUR BYR IL OUT OC INZ O0 O47 (fun a Ha => proj1 (OAP a Ha)) OSP PSL RSTK RIMG RIMS FL (or_intror OZ) DB). }
  assert (EMPTY : inb = []) by (destruct SCOPE; congruence).
  destruct (OW ltac:(clear - OC OA; lia)) as (ORW & OWS & ORG).
  set (za := ZRepA.hka_za hk) in *. set (zf := ZRepA.hka_zf hk) in *. set (hdr := ZRepA.hka_hdr hk) in *.
  pose proof SR as SR0. destruct SR0 as (ds0 & DQ0 & (S & p & gh & SA0) & _ & _ & _).
  pose proof SR as (_ & _ & _ & R4ia & R4ib & R4ic & RDin).
  pose proof SA0 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI & ZTO & _ & ZDT & _) & _).
  pose proof (ZdRdiDeflM0U.rdi_deflate_m0 ds z inb out_cap flush (conj R4ia (conj R4ib R4ic)) RDin G0 ZTI ZTO ZDT
                BYR IL OC ltac:(clear - FL; unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES in *; lia)) as RDI1.
  assert (G00 : ds_gzhead ds0 = 0) by (rewrite <- G0; ZdTwinU.deq_eq DQ0).
  assert (GH : gh = 0).
  { pose proof SA0 as SA1. destruct SA1 as (_ & _ & _ & _ & _ & GZ & _). unfold ZRepA.gzh_addrA in GZ.
    rewrite G00 in GZ. exact GZ. }
  subst gh.
  destruct (ZdDfactsWAU.dfactsA_W0 za zf hdr m BL HA pv z ds ds0 S p inb out_cap flush SR DQ0 SA0 G0 BYR IL OC FL OA)
    as (gzh & ds' & DQ & SA & DFA).
  destruct DFA as (SG & WF & (HS1 & HS2 & HS3 & HS4) & EQR & EQD & ZP & RG & BW & BP & BS & IV & R4 & LG & SY).
  assert (G0' : ds_gzhead ds' = 0) by (rewrite <- G0; ZdTwinU.deq_eq DQ).
  pose proof (ZdDeflW4KeepA.def_blksA_deqW ds ds' DQ) as EB.
  assert (ER : ZcDeflStmtA.strm_rngsA BL pv ds' = ZcDeflStmtA.strm_rngsA BL pv ds)
    by (unfold ZcDeflStmtA.strm_rngsA; rewrite EB; reflexivity).
  assert (STAT : ds_status ds = ds_status ds') by ZdTwinU.deq_eq DQ.
  pose proof (ZdDeqDeflate2U.deflate_gm_m header ds (mkZCall inb out_cap z) flush G0
                ltac:(rewrite STAT; exact HS1) ltac:(rewrite STAT; exact HS2)
                ltac:(rewrite STAT; exact HS3) ltac:(rewrite STAT; exact HS4)) as GM.
  destruct (ZdDfactsWAU.dfactsGA_W0 za zf hdr m BL HA pv z ds ds0 S p 0 header inb out_cap flush
              SR DQ0 SA0 HDP G0 BYR IL OC FL OA) as (dh & _ & _ & HDFACT).
  assert (HDR : DeflateHdrpDef.HDRP header (fst (Deflate.deflate_m ds (mkZCall inb out_cap z) flush))).
  { rewrite <- GM. unfold ZdDeflW4A.dfactsGA in HDFACT.
    destruct HDFACT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H).
    exact H. }
  rewrite GM.
  destruct (HnzEntryInputA.hnz_entry_input za zf hdr m BL HA pv z ds' S p 0 inb inp outp out_cap SA CUR BI
              ltac:(intros N; exfalso; exact (N EMPTY))) as (WORD & _ & resv & ma & EMA & ZT).
  set (ni := inp mod 2^64) in *.
  pose proof (HnzCursorA.hnz_input_cursor_add m pv inp 0 (zlength inb) outp out_cap) as CC.
  rewrite !Z.add_0_r in CC.
  pose proof (proj2 CC CUR) as CURN.
  pose proof SA as (_ & PS & _).
  assert (FL5 : 0 <= flush <= 5) by (clear - FL; unfold Z_NO_FLUSH, Z_BLOCK in FL; lia).
  pose proof (HnzPreE.hnz_pre AI za zf hdr L RNG st LBk m BL HA pv z ds' S p 0 inb ni outp out_cap resv ma flush ra
                lo (bv_unsigned sp) junk SA H0 ZA ZF ZT EMA
                ltac:(rewrite (ZdDeflW4KeepA.set_gzhead_sameW ds' G0'); exact WF)
                ltac:(rewrite EB; exact LBK) PVB HP LBA FAM FA8 MI RTC STK LOA LOK SPT SP16 SSH RA2 CKT
                ltac:(rewrite ER; exact SAP) OUT OC WORD O0 OIMG EMPTY O47 OSP
                ltac:(intros a Ha; rewrite ER; exact (proj1 (OAP a Ha))) OFK OSL ORW OWS ORG PSL OLV
                ltac:(unfold ZdDeflW4A.blk_rngsA; rewrite EB; exact FKB) FKV RSTK RSSH RIMG RIMS FL5) as PRE.
  rewrite (ZdDeflW4KeepA.set_gzhead_sameW ds' G0') in PRE.
  destruct PRE as (DK & DF & DP & AP & LIVE & FK & WH & WS & SHR).
  pose proof (DeflBlkApi6a.zrh_band _ _ _ _ _ _ _ (DeflBlkApi6aE.ZRH6aE_L _ _ _ _ _ _ _
              (DeflKit6aE.dsh_L _ _ _ _ _ _ _ _ _ _ _ (DeflKitA6aE.dka_h _ _ _ _ _ _ _ _ _ _ _ DK)))) as BAND.
  pose proof (HnzRunE.hnz_evt_of_erun AI SAFEG L RNG st LBk m S p
                (ZdDeflW4A.zp_ofB ni outp resv za zf (zs_msg z) ma) (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z)))
                flush gzh FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                (DRG _) (SMALLOC _) FREL DK DF DP ltac:(rewrite EMPTY; reflexivity)
                (ZdDeflW4KeepA.zp_ofB_se _ _ _ _ _ _ _) (ZdDeflW4KeepA.zp_ofB_be _ _ _ _ _ _ _)
                TT DC SSW HP AFR ETP ltac:(clear - LOA LOK; lia) SPT AP LIVE FK WH WS SHR G0' SG RA2) as RUN.
  rewrite PS in RUN.
  unfold ZdDeflW4RunA.run_postGA in RUN.
  rewrite (ZdDeflGzU.deflate_core_g_null gzh (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush
             G0' HS1 HS2 HS3 HS4) in RUN.
  eapply evtF_mono; [exact RUN|].
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
              & EMS & ZR' & AF' & AG & ROD & ROM' & GR & LZK & HP' & FKK).
  assert (MG' : Deflate.deflate_m ds' (mkZCall inb out_cap z) flush =
                (fst (Deflate.deflate_core (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush),
                 zret_of_cs (ds_strm (fst (Deflate.deflate_core (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush)))
                            (snd (Deflate.deflate_core (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush)))).
  { unfold Deflate.deflate_m. cbv zeta.
    destruct (Deflate.deflate_core (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush). reflexivity. }
  rewrite MG' in EQR, EQD. cbn [fst snd] in EQR, EQD.
  set (X := fst (Deflate.deflate_core (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush)) in *.
  set (rcv := snd (Deflate.deflate_core (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush)) in *.
  assert (WM : wmono psegsAUS m m') by exact (BK.mem_grows_wmono psegsAUS m m' GR).
  assert (OLB : 0 <= Z.of_nat (length (cs_out_rev (ds_strm X))) <= out_cap).
  { pose proof LZK as LZ0. destruct LZ0 as (_ & _ & _ & _ & _ & _ & _ & _ & K1 & K2 & _).
    assert (E : Z.of_nat (length (cs_out_rev (ds_strm (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))))))
                + cs_avail_out (ds_strm (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z)))) = out_cap)
      by reflexivity.
    rewrite E in K1. clear - K1 K2. lia. }
  pose proof (ZdDeflW4KeepA.img_sh_out_run K S (bv_unsigned sp) p (ZdDeflW4A.zp_ofB 0 outp resv za zf (zs_msg z) ma)
                (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) (Z.of_nat (length (cs_out_rev (ds_strm X)))) L
                BAND ltac:(exact OLB) (proj1 (ZdDeflW4PreA.pre_layout AI L RNG st LBk m HP)) FAM) as IO.
  pose proof ZR' as ZR0. destruct ZR0 as (_ & _ & _ & _ & _ & _ & _ & ZL' & _ & OA'). rewrite PS in ZL'.
  destruct (ZdDeflW4PostA.post_ioA m m' pv ni inb outp out_cap junk S resv za zf (zs_msg z) ma z (ds_strm X) rcv
              CURN WM OUT ltac:(clear - OC; lia) ltac:(right; clear - OIMG; lia) ZL' OA' ZP)
    as (CUR' & (junk' & OUT') & CONS & NOUT & BYT & RCR).
  pose proof ZP as ZP0. destruct ZP0 as (_ & _ & _ & (TIR & TOR & ADR & DTR) & _ & _).
  assert (EMAX : ZdRepA.zmsg_defA (cs_msg (ds_strm X)) (ZdDeflW4A.zmsg_mapA (zs_msg z) ma (cs_msg (ds_strm X)))).
  { apply ZdDeflW4A.zmsg_map_def; [exact EMA|].
    destruct (ZtMsgKeepD.msk_deflate_core (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush) as [E|[E|E]];
      unfold ZtMsgKeepD.msk in E; fold X in E; rewrite E;
      [left; reflexivity | right; left; reflexivity | right; right; reflexivity]. }
  pose proof (ZdDeflW4KeepA.dsk_shA_after m' S p _ _ X _ _ AF' LZK) as SHX.
  pose proof (ZdDeflW4KeepA.srep_at_runA0 za zf hdr m m' BL HA pv z ds' S p inb out_cap flush ni outp resv (zs_msg z) ma
                G0' SA WM ZR' LZK EMAX TIR TOR ADR DTR RG IV SHX) as SRX.
  fold X in SRX.
  pose proof AF' as AF0. destruct AF0 as (RT' & _ & _ & _ & _ & _ & _ & _ & SSK' & CK' & _).
  rewrite !Z.sub_0_r in SSK'.
  revert EQR EQD R4 LG SY BW BP BS RDI1 HDR. destruct (Deflate.deflate_m ds (mkZCall inb out_cap z) flush) as [ds1 zr].
  cbn [fst snd]. intros EQR EQD R4 LG SY BW BP BS RDI1 HDR. subst zr.
  pose proof (ZdNormW.DEQs_normw ds1 X EQD BW BP BS) as DQN.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc, m', junk'.
  split; [exact EMS|].
  split; [exact FRM|].
  split; [exact RCR|].
  split.
  {
    apply (MemRel.agree_out_weaken _ _ m m' AG). intros x Hx.
    apply ZdDeflW4KeepA.in_franges_app in Hx. destruct Hx as [Hx|Hx].
    - destruct (ZdDeflW4KeepA.zrfo_cases za zf hdr m BL HA pv z ds' S p K (bv_unsigned sp) ni outp resv (zs_msg z) ma
                  inb out_cap _ x SA H0 OLB Hx) as [Hs|Hs].
      + apply ZdDeflW4KeepA.in_franges_app_intro. right. cbn [app MemRel.in_franges]. right. left. exact Hs.
      + rewrite ER in Hs. apply ZdDeflW4KeepA.in_franges_app in Hs. destruct Hs as [Hs|Hs].
        * apply ZdDeflW4KeepA.in_franges_app_intro. left. exact Hs.
        * apply ZdDeflW4KeepA.in_franges_app_intro. right. cbn [MemRel.in_franges] in Hs |- *.
          destruct Hs as [Hs|[]]. left. exact Hs.
    - apply ZdDeflW4KeepA.in_franges_app_intro. right. cbn [app MemRel.in_franges]. right. right. exact Hx. }
  split.
  {
    apply (ZdDeflW4KeepA.fk_keep_shrink _ _ LBk m m' FKK). intros a Ha HW HN.
    destruct (ZdDeflW4KeepA.zrfo_cases za zf hdr m BL HA pv z ds' S p K (bv_unsigned sp) ni outp resv (zs_msg z) ma
                inb out_cap _ a SA H0 OLB HW) as [Hs|Hs].
    - exact (ZdDeflW4KeepA.stack_not_kept AI L RNG st LBk m lo (bv_unsigned sp) K a HP LOA ltac:(clear - LOK; lia) Hs).
    - exfalso. apply HN. rewrite <- ER. exact Hs. }
  split; [exact GR|].
  split; [exact ROM'|].
  split; [exact RT'|].
  split; [exact (ZdDeflW4KeepA.stk_growsW m m' lo (bv_unsigned sp) STK GR WM)|].
  split; [exact SSK'|].
  split; [exact HP'|].
  split; [exact (ZdDeflW4KeepA.trees_tab_agreeW _ m m' AG IO TT)|].
  split; [exact (ZdDeflW4KeepA.dcfg_agreeW _ m m' AG IO
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI L RNG st LBk m' HP') DC)|].
  split; [exact CK'|].
  split.
  { exists (ZdNormW.normw X). split; [exact DQN|].
    split; [exists S, p, 0; exact SRX|]. split; [exact R4|]. split; [exact LG|]. split; [exact SY | exact RDI1]. }
  split.
  { pose proof (ZdTwinU.DEQs_f _ _ DQN) as F. destruct F as (_ & _ & _ & _ & _ & EG & _).
    rewrite G0, <- EG. change (ds_gzhead (ZdNormW.normw X)) with (ds_gzhead X).
    pose proof (ZtKeepD.gzk_deflate_core (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush) as G.
    fold X in G. unfold ZtKeepD.gzk in G. rewrite G. exact G0'. }
  split; [exact HDR|].
  split; [apply (proj1 (HnzCursorA.hnz_input_cursor_add _ _ inp _ _ _ _)); exact CUR'|].
  split; [exact OUT'|]. split; [exact CONS|]. split; [exact NOUT| exact BYT].
Qed.
Check (hnz_of_erun : ZdDeflHkzA.HNZ_stmtA AI).
End Top.
