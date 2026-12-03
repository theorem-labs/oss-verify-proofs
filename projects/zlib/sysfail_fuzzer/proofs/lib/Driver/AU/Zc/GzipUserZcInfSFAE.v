(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU GzipOutputCtxAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputTableInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateHead GzHeader InflateCarDef.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtSyncA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwSStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwJS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwJSp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require HarnessFacts Prog InflateIeq InflateIeqApi InflateInvCall
  InflateCarrier InflateHmBridge InflateCarInflate InflateIeq16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiInflHmU ZiSeqR ZiKeepRq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserStatement. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcInfSStmtHA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcInfJSHA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserZcInfSStmtAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserZcInfJSAE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePadOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zsiteSAU.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma infXA_hp0 : forall BM HA pv ist outp ocap hd hd' a,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.infXA BM HA pv ist outp ocap 0 hd' a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.infXA BM HA pv ist outp ocap 0 hd a.
Proof.
  intros BM HA pv ist outp ocap hd hd' a H. unfold infXA in *.
  destruct H as [H|[H|[H|[(H & _)|H]]]];
    [left | right; left | right; right; left | exfalso; apply H; reflexivity | right; right; right; right]; exact H.
Qed.

Section InfwS.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
   
  Hypothesis JS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.GzipUserZcInfJSAE.infw_jsZA AI RESV.
  

  Hypothesis HD0 : forall iv St (hk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zhooks St) s zc fl hd g r g',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateHead.inflate_hm iv hk s zc fl hd g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (r, g') -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head s = 0 -> snd r = hd.

  Theorem inflate_S_ZA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.GzipUserZcInfSStmtAE.inflate_S_stmtZA AI RESV.
  Proof using JS.
    unfold GzipUserZcInfSStmtAE.inflate_S_stmtZA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv flush inp outp out_cap inb z ist junk
      PRE SPL input_errno ERR TR2 TR3 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi H0i CUR INB INBB INL IMGI
      AMI INBK INAP INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR TLF TDF TOR TCK TLB TLE TDB TDE YS.
     
    set (hd := GzHeader.gz_header_zero) in *.
    pose (pd := [0; 0; 0; 0]%Z).
    assert (PB : InflatePadOk.pad_bytes pd) by exact InflatePadOk.pad_bytes_zero.
     
    assert (NOASK : snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush) = None).
    { rewrite (A_infwJSp.inflate_p_syncA ivar_16 None ist (mkZCall inb out_cap z) flush YS
                 ltac:(cbn [zc_avail_out]; exact (proj1 OCAP))). reflexivity. }
     
    pose proof SREP as (sT & SQP & S & W & h & SAt).
    pose proof (ZiSeqR.seqr_seq _ _ SQP) as SQ.    
    pose proof SAt as (ZS & GA & _).
    assert (EhT : is_head sT = is_head ist).
    { destruct SQ as (ECh & _). unfold InflateIeq.icoreq in ECh. congruence. }
    assert (H0T : is_head sT = 0) by (rewrite EhT; exact H0i).
    assert (Eh : h = 0).
    { unfold ZRepA.gzh_addrA in GA. rewrite H0T in GA. cbn in GA. exact GA. }
    subst h.
     
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4 & _).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm].
      repeat split; try exact INBB; lia. }
    assert (N4' : ZIface.zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
    destruct (InflateIeq16.SEQ_INFL16 None ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & (ZEQ & SQR) & EDT).
    assert (ASK : snd (HarnessFacts.inflate_p ivar_16 None sT (mkZCall inb out_cap z) flush) = None)
      by (rewrite EASK; exact NOASK).
    pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
    pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as G.
    destruct (ZiInflHmU.hm_noask_brel req_zc G0 ivar_16 ist (mkZCall inb out_cap z) flush hd
                (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) None G NOASK) as (x & RUN & BR & HT).
     
    pose proof (JS L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap inb z ist junk sT S W None pd
                  PRE SPL (ex_intro _ input_errno ERR) TR2 TR3 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi H0i CUR INB INBB INL PB IMGI AMI INBK INAP INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR TLF TDF TOR TCK
                  SQ YS SAt ASK) as J.
    cbv zeta in J.
    set (pJ := HarnessFacts.inflate_p ivar_16 None sT (mkZCall inb out_cap z) flush) in *.
    set (pM := HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush) in *.
     
    unfold zliftD. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zsiteSAU.implMDA_getD. cbv beta.
    rewrite RUN. cbv beta iota. cbn [zg_log rev replayD zg_tick].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zsiteSAU.implMDA_modify_ret.
    eapply evtF_mono; [exact J|].
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & EMS
                & FRM0 & HEAP & AEF & MI & RT & ERRJ & STK & STZ & FRAME & SRJ & CURJ & OUTJ & CONS & OLEN & RCR & BYT).
     
    destruct x as [[ist' zr] hd']. cbn [fst snd] in BR, HT |- *.
    pose proof BR as (_ & _ & _ & BR4). cbn [snd] in BR4.
    assert (EZ : snd (fst pJ) = zr).
    { rewrite (ZiInflHmU.zret_eq (snd (fst pM)) (snd (fst pJ)) ZEQ EDT). symmetry. exact BR4. }
    assert (H0M : is_head (fst (fst pM)) = 0) by exact (ZiInflHmU.head0_p ivar_16 None ist (mkZCall inb out_cap z) flush H0i).
    pose proof (ZiInflHmU.brel_SEQ (ist', zr) (fst pM) (fst (fst pJ)) BR (HT H0M) SQR) as SQJ. cbn [fst] in SQJ.
    

    pose proof (ZiKeepRq.noask_rqp ivar_16 None (ist', zr) ist sT (mkZCall inb out_cap z) flush BR
                  (ZiSeqR.seqr_rqp _ _ SQP)) as RQJ.
    cbn [fst] in RQJ.
    pose proof (ZiInflHmU.inflate_p_ibw ivar_16 None sT (mkZCall inb out_cap z) flush ASK) as IBJ.
    pose proof (ZiInflHmU.head0_p ivar_16 None sT (mkZCall inb out_cap z) flush H0T) as H0J.
    fold pJ in IBJ, H0J.
    unfold ZiInflHmU.ibw in IBJ. injection IBJ as ESBJ EWBJ EWLJ.
    pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
    destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
    pose proof SQJ as SQJ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQJ0.
    destruct SQJ0 as (ECJ & _). injection ECJ as _ _ _ _ _ _ _ _ _ _ _ _ EWBq _ _ _ _ _ _ _ ESBq.
    assert (EBL : LibRepA.inf_blksA ist' = LibRepA.inf_blksA ist).
    { unfold LibRepA.inf_blksA. rewrite <- ESBq, <- EWBq, ESBJ, EWBJ, ESB0, EWB0. reflexivity. }
    assert (EhM : is_head ist' = is_head ist).
    { rewrite H0i. destruct SQJ as (ECh & _). unfold InflateIeq.icoreq in ECh. rewrite <- H0J. congruence. }
    pose proof (InflateCarInflate.car_inflate ivar_16 (hooksD req_zc G0) ist (mkZCall inb out_cap z) flush hd
                  (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ((ist', zr), hd') (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                  eq_refl ZC N4' RUN CARi) as CAR'. cbn [fst] in CAR'.
    rewrite EZ in EMS, SRJ, CURJ, OUTJ, CONS, OLEN, RCR, BYT.
     
    unfold GzipUserStatement.infz_postA. cbn beta iota. split; [apply ITreeAU2.fp_le_refl|].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', [], [].
    split; [exact EMS|]. split; [exact FRM0|].
    split; [destruct d; reflexivity|]. split; [destruct d; cbn; lia|].
    split; [intros b Hb; destruct Hb|]. split; [constructor|].
    split; [cbn; exact I|].
    split; [exact HEAP|]. split; [reflexivity|].
    split; [replace (sd_alloc_n d (d_alloc_n d)) with d by (destruct d; reflexivity); exact AEF|].
    split; [exact MI|]. split; [exact RT|]. split; [cbn [d_alloc_n sd_alloc_n sd_blocks]; rewrite Z.eqb_refl; exact (ERRJ _ ERR)|]. split; [exact STK|]. split; [exact STZ|].
    split; [exact FRAME|].
    split; [exact RCR|].
    split; [rewrite EBL; apply Permutation_refl|].
    split; [exists (fst (fst pJ)); split; [exact (conj SQJ RQJ) | exists S, W, 0; exact SRJ]|].
    split; [exact CURJ|]. split; [exact OUTJ|]. split; [exact CONS|]. split; [exact OLEN|]. split; [exact BYT|].
    split; [exact CAR'|]. rewrite EhM. exact H0i.
  Qed.
End InfwS.
