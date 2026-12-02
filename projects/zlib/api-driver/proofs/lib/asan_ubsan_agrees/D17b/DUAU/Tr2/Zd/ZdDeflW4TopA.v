(*            (shared C5               , rules                ):                                ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                   1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(*                    the BOTH edition of                       (the      tree's bytes): the path twin, and by hand
   the HOME of one name: `CSAFEA` is Both.D6A.DeflSafeDefsA's (            's        of         re-homed out of
   DeflInstA; written by its whole path). The text names no image constant. Every laid both statement it cites is
   the template's words but for NUMBERS in one premise it cites by name (BtFrameFk6a.stack_malloc_run6aPFk).
   The template's header follows. *)
(*              (W4a, ASan deflate() at the stream, the top,           ;           "W4a: deflate_hkA_of from DRG plus a
   named DFACTS_A"): deflate_hkA r1 (ZdDeflW4A.deflate_hkA1) at any hook kind with za / zf in range and hdr >= 0, from
   four named Section premises:
   - DRG: deflate_run6agF r4 (D6A/DeflApiF6a; unit-d's final instance discharges it), with its two callee contracts
     SMALLOC (stack_malloc_run6aPFk at class 1) and FREL (fake_release_a), as in DflA6a_G;
   - DFACTS_A: the per-call MODEL facts at a represented state (ZdDeflW4A.dfactsA, gzhead 0): some twin at the same
     witnesses has the run state's SAFEG and DWF, no header status, the twins across the call, and the result facts
     the post reads (ZdDeflTopU's DFACTS on the ASan representation; W4c's RDI facts discharge it).
   The run is ZdDeflW4RunA.deflate_evtA from ZdDeflW4PreA.w4_pre; the post comes from ZdDeflW4PostA.post_ioA and
   ZdDeflW4KeepA (the twin of the result is ZdNormW.normw, as on U).
   r3 (W4b,           ): SAFEG is DeflOblA.SAFEGA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Both.D6A.DeflSafeDefsA.CSAFEA, and DFACTS_A is gone: a live call
   (ZdDeflW4ClassA.live_call) gets its model facts from ZdDfactsAMU (stored's SAFE ZdSafeStoredAU.sta), and the calls
   before the live run are the Section premise HKNL1 (ZdDeflW4ClassA1, W4b c).
   r4 (W4b c, SAFEW;          ): SAFEG is DeflTopWA.SAFEW OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Both.D6A.DeflSafeDefsA.CSAFEA (DeflInstWA.deflate_run6agF_AIw gives DRG),
   which every call with output room meets: the early returns with room are deflate()'s front, walked by that run.
   ZdDfactsWAU.dfactsA_W0 gives the model facts at every such call. A call with no output room is the Section premise
   HKE12 (ZdDeflW4ClsA's class form; pc-inflate's adz_e12A). HKNL1 is gone.
   r5 (W4 closed): HKE12 is pc-inflate's ZdDeflW4E12A.hkA1_E12_of (       ), so the theorem's premises are DRG /
   SMALLOC / FREL only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require GzHeader Deflate RefDeflatePost.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4PreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4RunA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4PostA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4KeepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4E12A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflOblA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflSafeDefsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_Y.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DU.Zd Require ZdDfactsWAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflTopWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdNormW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflM0U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepD ZtMsgKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.BridgeKit.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation K := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.DEFL_STACK_A.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Section Top.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
(* r4 (W4b c, SAFEW): the run at DeflTopWA.SAFEW, which every call with output room meets (DeflInstWA's instance) *)
Local Notation SAFEG := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflTopWA.SAFEW OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA).
Hypothesis DRG : forall fx : OP.FPState, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflApiF6a.deflate_run6agF (fx := fx) AHEAPa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdLiftKit2A.ROMA K SAFEG.
Hypothesis SMALLOC : forall fx : OP.FPState, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtFrameFk6a.stack_malloc_run6aPFk (fx := fx) AHEAPa 1.
Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.

(* r4: DFACTS_A at SAFEW for every call with output room (ZdDfactsWAU.dfactsA_W0);
   r5: a call with no output room is pc-inflate's ZdDeflW4E12A.hkA1_E12_of (deflate()'s ERR_RETURN, adz_e12A) *)

Theorem deflate_hkA1_of : forall hk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hook_kindA,
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_za hk < 2^64 -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_zf hk < 2^64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_hdr hk ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflW4A.deflate_hkA1 AI hk.
Proof.
  intros hk ZA ZF H0. unfold ZdDeflW4A.deflate_hkA1.
  intros L RNG st LBk m BL HA FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         lo pv flush inp outp out_cap inb z ds junk
         SR G0 LBK PVB HP LBA AFR FAM FA8 MI RTC STK LOA LOK SPT SP16 SSH SSW ETP RA2 FRM TT DC CKT PVI PVL SAP CUR BI BYR IL
         OUT OC I0 O0 IIMG OIMG I47 O47 ISP OSP IAP OAP IFK OFK ISL OSL IRW ORW IWS OWS IRG ORG PSL OLV FKB FKV RSTK RSSH
         RIMG RIMS FL WB.
  (* r4 / r5: no output room is pc-inflate's E1 / E2 walk (W4b c); every other call runs at SAFEW *)
  destruct (Z.eq_dec out_cap 0) as [OZ|OA].
  { exact (ZdDeflW4E12A.hkA1_E12_of AI hk ZA ZF H0 L RNG st LBk m BL HA FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 t3 t4 t5 t6 lo pv flush inp outp out_cap inb z ds junk
             SR G0 LBK PVB HP LBA AFR FAM FA8 MI RTC STK LOA LOK SPT SP16 SSH SSW ETP RA2 FRM TT DC CKT PVI PVL SAP CUR
             BI BYR IL OUT OC I0 O0 IIMG OIMG I47 O47 ISP OSP IAP OAP IFK OFK ISL OSL IRW ORW IWS OWS IRG ORG PSL OLV
             FKB FKV RSTK RSSH RIMG RIMS FL (or_intror OZ) WB). }
  set (za := ZRepA.hka_za hk) in *. set (zf := ZRepA.hka_zf hk) in *. set (hdr := ZRepA.hka_hdr hk) in *.
  (* the twin, at gzhead 0 *)
  pose proof SR as SR0. destruct SR0 as (ds0 & DQ0 & (S & p & gh & SA0) & _ & _ & _).
  (* r2 (W4b(d), ZdRepA r1): the result's RDI facts (ZdRdiDeflM0U, efl's deflate at gzhead 0) *)
  pose proof SR as (_ & _ & _ & R4ia & R4ib & R4ic & RDin).
  pose proof SA0 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI & ZTO & _ & ZDT & _) & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiDeflM0U.rdi_deflate_m0 ds z inb out_cap flush (conj R4ia (conj R4ib R4ic)) RDin G0 ZTI ZTO ZDT
                BYR IL OC ltac:(clear - FL; unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES in *; lia)) as RDI1.
  assert (G00 : ds_gzhead ds0 = 0) by (rewrite <- G0; ZdTwinU.deq_eq DQ0).
  assert (GH : gh = 0).
  { pose proof SA0 as SA1. destruct SA1 as (_ & _ & _ & _ & _ & GZ & _). unfold ZRepA.gzh_addrA in GZ.
    rewrite G00 in GZ. exact GZ. }
  subst gh.
  (* r4: the model facts at any call with output room (SAFEW) *)
  destruct (ZdDfactsWAU.dfactsA_W0 za zf hdr m BL HA pv z ds ds0 S p inb out_cap flush SR DQ0 SA0 G0 BYR IL OC FL OA)
    as (gzh & ds' & DQ & SA & DFA).
  destruct DFA as (SG & WF & (HS1 & HS2 & HS3 & HS4) & EQR & EQD & ZP & RG & BW & BP & BS & IV & R4 & LG & SY).
  assert (G0' : ds_gzhead ds' = 0) by (rewrite <- G0; ZdTwinU.deq_eq DQ).
  pose proof (ZdDeflW4KeepA.def_blksA_deqW ds ds' DQ) as EB.
  assert (ER : ZcDeflStmtA.strm_rngsA BL pv ds' = ZcDeflStmtA.strm_rngsA BL pv ds)
    by (unfold ZcDeflStmtA.strm_rngsA; rewrite EB; reflexivity).
  (* the run's pointer record and its premises *)
  destruct (ZdDeflRepA.zst_of_srepA za zf hdr m BL HA pv z ds' S p 0 inb inp outp out_cap SA CUR BI)
    as (resv & ma & EMA & ZT).
  pose proof SA as SA1. destruct SA1 as (_ & PS & _).
  assert (FL5 : 0 <= flush <= 5) by (clear - FL; unfold Z_NO_FLUSH, Z_BLOCK in FL; lia).
  (* r1 (B): a real input buffer is w4_pre's second input case *)
  pose proof (or_intror (A := inp = 0 /\ zlength inb = 0)
                (conj I0 (conj IIMG (conj IAP (conj IFK (conj IRW (conj IWS IRG))))))) as INB.
  rewrite <- ER in INB.
  pose proof (ZdDeflW4PreA.w4_pre AI za zf hdr L RNG st LBk m BL HA pv z ds' S p 0 inb inp outp out_cap resv ma flush ra
                lo (bv_unsigned sp) junk SA H0 ZA ZF ZT EMA
                ltac:(rewrite (ZdDeflW4KeepA.set_gzhead_sameW ds' G0'); exact WF)
                ltac:(rewrite EB; exact LBK) PVB HP LBA FAM FA8 MI RTC STK
                LOA LOK SPT SP16 SSH RA2 CKT ltac:(rewrite ER; exact SAP) OUT OC ltac:(clear - I0; lia) O0
                ltac:(clear - OIMG; lia) I47 O47 ISP OSP ltac:(rewrite ER; exact OAP) OFK ISL OSL ORW OWS ORG INB PSL
                OLV ltac:(unfold ZdDeflW4A.blk_rngsA; rewrite EB; exact FKB) FKV RSTK RSSH RIMG RIMS FL5) as PRE.
  rewrite (ZdDeflW4KeepA.set_gzhead_sameW ds' G0') in PRE.
  pose proof PRE as (DK & _).
  pose proof (DeflBlkApi6a.zrh_band _ _ _ _ _ _ _
                (DeflKit6a.dsh_L _ _ _ _ _ _ _ _ _ _ _ (DeflKitA6a.dka_h _ _ _ _ _ _ _ _ _ _ _ DK))) as BAND.
  (* the run *)
  pose proof (ZdDeflW4RunA.deflate_evtA AI SAFEG DRG SMALLOC FREL L RNG st LBk m S p
                (ZdDeflW4A.zp_ofB inp outp resv za zf (zs_msg z) ma) (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z)))
                flush gzh FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                PRE G0' HS1 HS2 HS3 HS4 (or_introl I0) (ZdDeflW4KeepA.zp_ofB_se _ _ _ _ _ _ _)
                (ZdDeflW4KeepA.zp_ofB_be _ _ _ _ _ _ _) TT DC SSW HP AFR ETP ltac:(clear - LOA LOK; lia) SPT SG RA2)
    as RUN.
  rewrite PS in RUN.
  eapply evtF_mono; [exact RUN|].
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
              & EMS & ZR' & AF' & AG & ROD & ROM' & GR & LZK & HP' & FKK).
  (* the model: the twin's result is the run's *)
  assert (MG' : Deflate.deflate_m ds' (mkZCall inb out_cap z) flush =
                (fst (Deflate.deflate_core (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush),
                 zret_of_cs (ds_strm (fst (Deflate.deflate_core (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush)))
                            (snd (Deflate.deflate_core (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush)))).
  { unfold Deflate.deflate_m. cbv zeta.
    destruct (Deflate.deflate_core (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush). reflexivity. }
  rewrite MG' in EQR, EQD. cbn [fst snd] in EQR, EQD.
  set (X := fst (Deflate.deflate_core (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush)) in *.
  set (rcv := snd (Deflate.deflate_core (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush)) in *.
  (* the run's facts *)
  assert (WM : wmono psegs m m') by exact (BK.mem_grows_wmono psegs m m' GR).
  assert (OLB : 0 <= Z.of_nat (length (cs_out_rev (ds_strm X))) <= out_cap).
  { pose proof LZK as LZ0. destruct LZ0 as (_ & _ & _ & _ & _ & _ & _ & _ & K1 & K2 & _).
    assert (E : Z.of_nat (length (cs_out_rev (ds_strm (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))))))
                + cs_avail_out (ds_strm (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z)))) = out_cap)
      by reflexivity.
    rewrite E in K1. clear - K1 K2. lia. }
  pose proof (ZdDeflW4KeepA.img_sh_out_run K S (bv_unsigned sp) p (ZdDeflW4A.zp_ofB inp outp resv za zf (zs_msg z) ma)
                (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) (Z.of_nat (length (cs_out_rev (ds_strm X)))) L
                BAND ltac:(exact OLB) (proj1 (ZdDeflW4PreA.pre_layout AI L RNG st LBk m HP)) FAM) as IO.
  pose proof ZR' as ZR0. destruct ZR0 as (_ & _ & _ & _ & _ & _ & _ & ZL' & _ & OA'). rewrite PS in ZL'.
  destruct (ZdDeflW4PostA.post_ioA m m' pv inp inb outp out_cap junk S resv za zf (zs_msg z) ma z (ds_strm X) rcv
              CUR WM OUT ltac:(clear - OC; lia) ltac:(right; clear - OIMG; lia) ZL' OA' ZP)
    as (CUR' & (junk' & OUT') & CONS & NOUT & BYT & RCR).
  pose proof ZP as ZP0. destruct ZP0 as (_ & _ & _ & (TIR & TOR & ADR & DTR) & _ & _).
  assert (EMAX : ZdRepA.zmsg_defA (cs_msg (ds_strm X)) (ZdDeflW4A.zmsg_mapA (zs_msg z) ma (cs_msg (ds_strm X)))).
  { apply ZdDeflW4A.zmsg_map_def; [exact EMA|].
    destruct (ZtMsgKeepD.msk_deflate_core (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush) as [E|[E|E]];
      unfold ZtMsgKeepD.msk in E; fold X in E; rewrite E;
      [left; reflexivity | right; left; reflexivity | right; right; reflexivity]. }
  pose proof (ZdDeflW4KeepA.dsk_shA_after m' S p _ _ X _ _ AF' LZK) as SHX.
  pose proof (ZdDeflW4KeepA.srep_at_runA0 za zf hdr m m' BL HA pv z ds' S p inb out_cap flush inp outp resv (zs_msg z) ma
                G0' SA WM ZR' LZK EMAX TIR TOR ADR DTR RG IV SHX) as SRX.
  fold X in SRX.
  pose proof AF' as AF0. destruct AF0 as (RT' & _ & _ & _ & _ & _ & _ & _ & SSK' & CK' & _).
  rewrite !Z.sub_0_r in SSK'.
  (* the result *)
  revert EQR EQD R4 LG SY BW BP BS RDI1. destruct (Deflate.deflate_m ds (mkZCall inb out_cap z) flush) as [ds1 zr].
  cbn [fst snd]. intros EQR EQD R4 LG SY BW BP BS RDI1. subst zr.
  pose proof (ZdNormW.DEQs_normw ds1 X EQD BW BP BS) as DQN.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR, fc, m', junk'.
  split; [exact EMS|].
  split; [exact FRM|].
  split; [exact RCR|].
  split.
  { (* the run wrote only the stream's regions, the output, the stack window and the fake region *)
    apply (MemRel.agree_out_weaken _ _ m m' AG). intros x Hx.
    apply ZdDeflW4KeepA.in_franges_app in Hx. destruct Hx as [Hx|Hx].
    - destruct (ZdDeflW4KeepA.zrfo_cases za zf hdr m BL HA pv z ds' S p K (bv_unsigned sp) inp outp resv (zs_msg z) ma
                  inb out_cap _ x SA H0 OLB Hx) as [Hs|Hs].
      + apply ZdDeflW4KeepA.in_franges_app_intro. right. cbn [app MemRel.in_franges]. right. left. exact Hs.
      + rewrite ER in Hs. apply ZdDeflW4KeepA.in_franges_app in Hs. destruct Hs as [Hs|Hs].
        * apply ZdDeflW4KeepA.in_franges_app_intro. left. exact Hs.
        * apply ZdDeflW4KeepA.in_franges_app_intro. right. cbn [MemRel.in_franges] in Hs |- *.
          destruct Hs as [Hs|[]]. left. exact Hs.
    - apply ZdDeflW4KeepA.in_franges_app_intro. right. cbn [app MemRel.in_franges]. right. right. exact Hx. }
  split.
  { (* the caller's live blocks and fake frames outside the stream's regions and the output keep their bytes *)
    apply (ZdDeflW4KeepA.fk_keep_shrink _ _ LBk m m' FKK). intros a Ha HW HN.
    destruct (ZdDeflW4KeepA.zrfo_cases za zf hdr m BL HA pv z ds' S p K (bv_unsigned sp) inp outp resv (zs_msg z) ma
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
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI L RNG st LBk m' HP') DC)|].
  split; [exact CK'|].
  split.
  { exists (ZdNormW.normw X). split; [exact DQN|].
    split; [exists S, p, 0; exact SRX|]. split; [exact R4|]. split; [exact LG|]. split; [exact SY | exact RDI1]. }
  split.
  { pose proof (ZdTwinU.DEQs_f _ _ DQN) as F. destruct F as (_ & _ & _ & _ & _ & EG & _).
    rewrite <- EG. change (ds_gzhead (ZdNormW.normw X)) with (ds_gzhead X).
    pose proof (ZtKeepD.gzk_deflate_core (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush) as G.
    fold X in G. unfold ZtKeepD.gzk in G. rewrite G. exact G0'. }
  split; [exact CUR'|]. split; [exact OUT'|]. split; [exact CONS|]. split; [exact NOUT| exact BYT].
Qed.

End Top.
