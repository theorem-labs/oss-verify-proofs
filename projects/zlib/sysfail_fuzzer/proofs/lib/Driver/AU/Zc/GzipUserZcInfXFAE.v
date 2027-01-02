(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU GzipOutputCtxAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require GzipUserImageFrame GzipUserReleasedHeap GzipUserOutputReturn.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwhookA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require HarnessFacts Prog InflateIeq InflateCarrier InflateCarInflate
  InflateResFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwJR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwJRx. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflCarU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiInflHmU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateArms InflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputMemAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputEntryMemoryAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_Lv7a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputCallBAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputCallFAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputCallGAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipUserBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require UncompressShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require IbPostKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserStatement. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserZcInfWEA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcInfJRxHA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserZcInfJRxAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcFkKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Import ListNotations.
Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0)).

Section X.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.
  Hypothesis FSH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwX5.frame_sh_aX AI.

  Theorem infw_exitZA_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.GzipUserZcInfJRxAE.infw_exitZA AI RESV.
  Proof using FFA FREL FSH.
    unfold GzipUserZcInfJRxAE.infw_exitZA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv flush inp outp out_cap inb z ist junk sT S W ans pd
      PRE SPL ERR TR2 TR3 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi H0i CUR INB INBB INL PB IMGI AMI INBK INAP INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR TLF TDF TOR TCK SQ SAt ASK.
    intros m' F stop w' wf rcf M'.
     
    set (v := GzipUserZcInfWEA.infw_cvZA (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT)) flush (zs_total_out z) F L).
    set (c := GzipUserBody.cpA pd (mkZCall inb out_cap z)).
    set (flagp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F).
    set (pJ := HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush).
    intros AG GR MI' RT' STK' STZ' FOK HEAP' SHZ SHW C FP HM EQL EF FR1 FR2 LRq SIq HNX HLM FRM GR2 FKF.
    intros KP0 KP1 HDS FLS MV.
    set (m2 := InflA_Lv7a.lv_memEF M' F (shadow_of F) flagp).
     
    pose proof PRE as (HP0 & _ & HCI & _ & AEF & _ & _ & _ & _ & _ & MI & RT & STK & ATL & HML & LOSP & SPT & SP16 & STZ
                       & _).
    unfold GzipUserStatement.INFZ_STACK_A, INFW_STACK_A in LOSP, STZ. change (768 + 16384) with 17152 in LOSP, STZ.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof SAt as (ZS & GA & SC & CL & CW & CC & WC & RG & BK & WR & AP & IV & SH).
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4 & PV0 & _ & PV64).
    pose proof IV as (S16 & SIMG & S47 & SAM & PIMG & PAM & WIFF & WFACT & _).
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in S47, SAM.
    pose proof FOK as (F0 & F64 & FBLK & FLO & FHI).
    pose proof (FFA L RNG (psa_m s) (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) m' 0 F
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) HEAP' (or_introl eq_refl))
      as (_ & _ & FLB & FLT & _ & _ & FLR1 & _ & _).
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F) with flagp in FLB, FLT, FLR1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI L RNG (psa_m s) _ m' HEAP')
      as (_ & _ & _ & _ & _ & _ & ALF & AFT).
    pose proof (GzipOutputCtxAU.ia_WB _ C) as CWB. unfold v in CWB.
    cbn [GzipUserZcInfWEA.infw_cvZA InflCtx6a.ca_WB InflCtx6a.ca_WN] in CWB.
    assert (EKS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ = 11571200) by reflexivity.
    assert (FG : A_infwX1.fgeoA L) by (split; [exact FKA | clear - AFT EKS; lia]).
    assert (XL : A_infwX1.xlayA L (bv_unsigned sp) F flagp).
    { unfold A_infwX1.xlayA. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ALF.
      clear - SP16 LOSP ATL ALo SPL FLO FHI F64 FLR1 ALF. lia. }
    pose proof (UncompressShadowA.sh_rng F) as RF.
    assert (FLagb : AddrAUS.img_hi <= flagp < 2 ^ 63)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ALF; clear - FLR1 ALF AFT AHi; lia).
     
    assert (FB : 0 <= F /\ F + 8 <= 2 ^ 64 /\ 0 <= shadow_of F /\ shadow_of F + 8 <= 2 ^ 64 /\ 0 <= flagp
                 /\ flagp + 1 <= 2 ^ 64) by (clear - F0 FHI AFT AHi EKS RF FLagb; lia).
    pose proof (A_infwX1.lv_memEF_agree M' F (shadow_of F) flagp ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)
                  ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)) as AG3.
    pose proof (A_infwX1.lv_memEF_grows M' F (shadow_of F) flagp) as GR3.
    pose proof (A_infwX1.lv_memEF_flag M' F (shadow_of F) flagp FLagb) as FL0.
    change (InflA_Lv7a.lv_memEF M' F (shadow_of F) flagp) with m2 in AG3, GR3, FL0.
    assert (GRA : forall x, m x <> None -> m2 x <> None) by (intros x H; apply GR3, GR2, GR, H).
    assert (WMA : wmono psegsAUS m m2) by exact (ShadowKitA.wmono_grow psegsAUS m m2 GRA).
     
    assert (P0E : ir_put (w_r (GzipOutputEntryMemoryAU.W1A sT c)) = 0) by reflexivity.
    rewrite P0E in FRM.
    pose proof LRq as LRq'. unfold InflateInv.LRNGq in LRq'. cbv zeta in LRq'.
    destruct LRq' as (_ & _ & _ & EWN & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rp & Rl & Rpl & _).
    set (put1 := ir_put (w_r w')) in *.
    assert (PU : 0 <= put1 <= out_cap) by (clear - Rp Rl Rpl; lia).
    assert (WN0 : 0 <= arr_len (is_window sT)) by (clear - CWB; lia).
     
    pose proof (A_infwX1.x_chain L m m' M' m2 (InflCtx6a.ca_R0 v) (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap
                  (arr_len (is_window sT)) flush (zs_total_out z) F flagp 0 put1 AG FRM AG3 XL (Z.le_refl 0)) as KA.
     
    destruct BK as (BKS & BKW).
    assert (H0hdr : 0 <= ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) by (cbv; discriminate).
    assert (BS := A_infwX6.inblk_of_grant _ LB LBL FK F _ _ S _ BKS H0hdr).
    assert (BP := ZcFkKitA.inblk_of_placeZ LB LBL FK F pv 112 PVB).
    assert (BO : 0 < out_cap -> A_infwX5.inblkA (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) outp out_cap \/ GzipUserPlacement.fixed (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) outp out_cap).
    { intros H;destruct (proj1 (proj2 (OPOS H))) as [heap|[fake|fixed]].
      - left;exact (ZcFkKitA.inblk_of_placeZ LB LBL FK F outp out_cap (or_introl heap)).
      - left;exact (ZcFkKitA.inblk_of_placeZ LB LBL FK F outp out_cap (or_intror fake)).
      - now right. }
    assert (WNZ : 0 < arr_len (is_window sT) -> W <> 0) by (clear - CWB; lia).
    assert (BW : 0 < arr_len (is_window sT) ->
                 A_infwX5.inblkA (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) W (arr_len (is_window sT))).
    { intros H. pose proof (WNZ H) as HW.
      destruct (is_window_blk sT) as [bw|] eqn:EB; [| exfalso; apply HW; apply (proj2 WIFF); reflexivity].
      exact (A_infwX6.inblk_of_grant _ LB LBL FK F _ _ W _ BKW H0hdr). }
     
    assert (HEAP2 : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m2)
      by exact (GzipUserReleasedHeap.x_heap AI FSH FREL L RNG (psa_m s) _ m' M' m2 (InflCtx6a.ca_R0 v) (bv_unsigned sp) lo pv S inp outp W
                  (zlength inb) out_cap (arr_len (is_window sT)) flush (zs_total_out z) F flagp put1 HEAP' FRM GR2 HDS FLS
                  XL ATL LOSP PU WN0 BS BP BO BW AG3 GR3 eq_refl FL0).
    split; [exact HEAP2|].
     
    pose proof (GzipOutputMemAU.fa_ofA_bounds (bv_unsigned sp)) as (Fa1 & Fa2). unfold InflCtx6a.IA_SAVE in Fa1.
    pose proof (UncompressShadowA.sh_rng (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384)) as RA.
    pose proof (UncompressShadowA.sh_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)) as RK.
    assert (WIMG : 0 < arr_len (is_window sT) -> AddrAUS.img_hi <= W).
    { intros H. destruct (WFACT (WNZ H)) as (_ & _ & _ & HW & _). exact HW. }
    split.
    { apply (GzipUserImageFrame.aef_cells_protected m m2 d AEF). intros a Ha protected. unfold A_uwhookA.eqonU.
      split; [| exact (WMA (Mem.wa a))].
      apply KA. rewrite Mem.wa_unsigned by (clear - Ha; lia).
      exact (GzipUserImageFrame.image_frame L (bv_unsigned sp) S pv outp put1 W (arr_len (is_window sT)) lo a out_cap Ha HML LOSP ALF SIMG
               PIMG OIMG (proj2 PU) protected WIMG). }
     
    destruct HLM as (n0 & rt & LM). destruct LM as [Lrod Lsc Llens Lwork Lcodes Lwin Lin Lout Lzs Lfr Lputc Lnextc Loutc Lretc Lleftc
                                              Lsh Lrt Linv Lawin LmapF LmapN LmapZ LmapS LmapP LmapW Lmapcs].
    pose proof FKF as (FKS & _ & FKL). unfold v in LmapN, FKS, FKL.
    cbn [GzipUserZcInfWEA.infw_cvZA InflCtx6a.ca_NF] in LmapN, FKS, FKL. unfold InflCtx6a.IA_NFR in LmapN.
    destruct (A_infwX1.x_misc m M' m2 lo (bv_unsigned sp) F flagp AG3
                ltac:(intros x Hx; apply LmapN; clear - Hx; lia) FKS FKL
                ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ALF; clear - ALF FLO; lia)
                ltac:(clear - FLagb; lia) Linv Lrt STK ltac:(unfold HIGHMEM_LO in HML; clear - HML; lia) GRA)
      as (MI2 & RT2 & STK2).
    split; [exact MI2|]. split; [exact RT2|].
    split.
    {  
      intros errv ERRm.
      assert (EIM : AddrAUS.img_lo <= RERRNO_A /\ RERRNO_A + 4 <= AddrAUS.img_hi) by (vm_compute; split; discriminate).
      apply (A_uwhookA.rw_cells_eqonU m m2 RERRNO_A [C4 errv] ERRm). intros a Ha.
      cbn [cells_size csize] in Ha. unfold A_uwhookA.eqonU. split; [| exact (WMA (Mem.wa a))].
      apply KA. rewrite Mem.wa_unsigned by (clear - Ha EIM; lia).
      exact (GzipUserImageFrame.image_frame L (bv_unsigned sp) S pv outp put1 W (arr_len (is_window sT)) lo a out_cap
               ltac:(clear - Ha EIM; lia) HML LOSP ALF SIMG PIMG OIMG (proj2 PU) ltac:(clear - Ha;unfold RERRNO_A in Ha;lia) WIMG). }
    split; [exact STK2|].
     
    pose proof Lsh as (Ss & Sz & Si & Sp & Sw & Slf & Sdf & Sor & Shb & Sstk). unfold v in Sstk, Ss, Sz, Sw.
    cbn [GzipUserZcInfWEA.infw_cvZA InflCtx6a.ca_CSP InflCtx6a.ca_S InflCtx6a.ca_ZP InflCtx6a.ca_WB InflCtx6a.ca_WN
         InflCtx6a.ca_NO InflCtx6a.ca_P0] in Sstk, Ss, Sz, Sw.
    unfold StackA.stk_shz0, InflCtx6a.IA_CSTK in Sstk.
    assert (OAMp : 0 < put1 -> amem_rng outp put1) by (intros _; clear - OAM PU; unfold amem_rng in *; lia).
    assert (WAM : 0 < arr_len (is_window sT) -> amem_rng W (arr_len (is_window sT))).
    { intros H. destruct (WFACT (WNZ H)) as (_ & _ & _ & _ & _ & HA'). exact HA'. }
    assert (STZ2 : stk_shz0 psegsAUS m2 (bv_unsigned sp) 17152)
      by exact (A_infwX1.x_stz L m M' m2 (bv_unsigned sp) lo F flagp S pv outp put1 W (arr_len (is_window sT)) KA AG3 STZ
                  Sstk XL FG ATL HML LOSP SAM PAM OAMp WAM).
    split; [unfold INFW_STACK_A; exact STZ2|].
     
    pose proof (A_infwX6.x_hbl AI FFA L RNG (psa_m s) _ m' F HEAP' FKA) as HBL. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F) with flagp in HBL.
    pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
    destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
    assert (OBJ : forall a, (S <= a < S + 7176) \/ (pv <= a < pv + 112) \/ (outp <= a < outp + out_cap)
                            \/ (W <= a < W + arr_len (is_window sT)) ->
                  GzipUserStatement.infzX (LibRepA.bmapA (d_blocks d) LBL) pv ist outp out_cap a).
    { intros a [Ha | [Ha | [Ha | Ha]]]; unfold GzipUserStatement.infzX.
      - right; left. destruct BKS as (blk & Eb & ES & EN). exists (is_self_blk ist), blk.
        split; [unfold LibRepA.inf_blksA; left; reflexivity|]. rewrite <- ESB0. split; [exact Eb|].
        unfold ab3_addr, ab3_size. unfold ZRepA.hka_hdr, ZcHkStmtA.HKA_ZC in ES.
        unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in EN. clear - Ha ES EN. lia.
      - left. unfold LibRepA.fp_strmA. exact Ha.
      - right; right; left. exact Ha.
      - right; left. assert (HW : 0 < arr_len (is_window sT)) by (clear - Ha; lia). pose proof (WNZ HW) as HW'.
        destruct (is_window_blk sT) as [bw|] eqn:EB; [| exfalso; apply HW'; apply (proj2 WIFF); reflexivity].
        cbn in BKW. destruct BKW as (blk & Eb & ES & EN). exists bw, blk.
        split; [unfold LibRepA.inf_blksA, LibRepA.oblkA; rewrite <- EWB0; try rewrite EB; right; left; reflexivity|].
        split; [exact Eb|]. unfold ab3_addr, ab3_size. unfold ZRepA.hka_hdr, ZcHkStmtA.HKA_ZC in ES.
        clear - Ha ES EN. lia. }
    assert (HCIr : forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI)
      by (intros iv Hiv; split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv)
                                | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv)]).
    split.
    { intros a Ha Hcl Hx.
      exact (A_infwX4.x_frame CI _ L m m' M' m2 _ (bv_unsigned sp) lo F flagp S pv outp out_cap put1 W
               (arr_len (is_window sT)) KA KP0 KP1 AG3 WMA STZ STZ2 XL FG ATL HML LOSP FBLK FLB HBL HCIr SAM PAM
               (fun H => proj1 (OPOS H)) WAM PU OBJ a Ha Hcl Hx). }
     
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. clear - INBB INL OCAP ZR1 ZR2 ZR3 ZR4.
      repeat split; try exact INBB; lia. }
    assert (N4 : ZIface.zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; clear - INL; lia).
    assert (H0T : is_head sT = 0).
    { clear - GA. revert GA. unfold ZRepA.gzh_addrA. destruct (Z.eqb_spec (is_head sT) 0) as [E|E]; intros GA;
        [exact E | destruct GA as (_ & _ & GA3); lia]. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiInflCarU.CAR_SEQ ist sT CARi SQ RG) as CART.
    pose proof (InflateResFacts.infl_res_facts_car ans sT (mkZCall inb out_cap z) flush CART H0T ZC N4) as RFX.
    pose proof (InflateCarInflate.car_p ivar_16 eq_refl ans sT (mkZCall inb out_cap z) flush CART ZC N4) as CARJ.
    pose proof (ZiInflHmU.head0_p ivar_16 ans sT (mkZCall inb out_cap z) flush H0T) as H0J.
    pose proof (ZiInflHmU.inflate_p_ibw ivar_16 ans sT (mkZCall inb out_cap z) flush ASK) as IBJ.
    unfold ZiInflHmU.ibw in IBJ. injection IBJ as ESBJ EWBJ EWLJ.
    change (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) with pJ in RFX, CARJ, H0J, ESBJ, EWBJ, EWLJ.
    rewrite FR1 in CARJ, H0J, ESBJ, EWBJ, EWLJ. rewrite FR2 in RFX, MV. rewrite FR1, FR2.
    unfold InflateResFacts.res_facts in RFX.
    destruct (A_infwX2.fin_callA v stop w' wf rcf EF LRq HNX)
      as (Ni & Ai & NAi & No & Ao & NAo & NPut & ERW & EOB & EIN & EMS).
    unfold v in NAi, NAo. cbn [GzipUserZcInfWEA.infw_cvZA InflCtx6a.ca_NI InflCtx6a.ca_NO] in NAi, NAo.
    set (c' := w_c wf) in *. set (s' := w_s wf) in *.
    cbn [zc_input zc_avail_out zc_strm zret_of_icall zstrm_of_icall zr_strm zr_consumed zr_output zr_rc InflCallC.cunpad icset_next_in ic_next_in
         ic_outbuf ic_next_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in RFX, MV |- *.
    destruct RFX as (Rti & Rto & Rad & Rdt & Rrc & Rcons & Rolen & Rbytes).
     
    assert (APB : forall P n, (exists b, In b (map to_ablock (LB ++ LBL) ++ FK) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= P
                                         /\ P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                                                     + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b) ->
                  (P + n <= F \/ F + 64 <= P) /\ (P + n <= flagp \/ flagp + 1 <= P)).
    { intros P n (b & Hb & B1 & B2). destruct (HBL b Hb) as (_ & _ & _ & H1 & H2). clear - B1 B2 H1 H2. lia. }
    assert (TB : forall b : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z), In b (LB ++ LBL) ->
                 In (to_ablock b) (map to_ablock (LB ++ LBL) ++ FK))
      by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
    assert (APP : (pv + 112 <= F \/ F + 64 <= pv) /\ (pv + 112 <= flagp \/ flagp + 1 <= pv)).
    { apply APB. exact (ZcFkKitA.inlist_of_placeZ (LB ++ LBL) FK pv 112 PVB). }
    assert (APS : (S + 7176 <= F \/ F + 64 <= S) /\ (S + 7176 <= flagp \/ flagp + 1 <= S)).
    { apply APB. destruct BKS as (blk & Eb & ES & EN). exists (to_ablock blk).
      split; [apply TB; apply in_or_app; right; exact (A_infwX6.bmapA_InX _ _ _ _ Eb)|].
      unfold to_ablock. cbn. unfold ZRepA.hka_hdr, ZcHkStmtA.HKA_ZC in ES.
      unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in EN. clear - ES EN. lia. }
    assert (APW : 0 < arr_len (is_window sT) ->
                  (W + arr_len (is_window sT) <= F \/ F + 64 <= W)
                  /\ (W + arr_len (is_window sT) <= flagp \/ flagp + 1 <= W)).
    { intros HW. pose proof (WNZ HW) as HW'. apply APB.
      destruct (is_window_blk sT) as [bw|] eqn:EB; [| exfalso; apply HW'; apply (proj2 WIFF); reflexivity].
      cbn in BKW. destruct BKW as (blk & Eb & ES & EN). exists (to_ablock blk).
      split; [apply TB; apply in_or_app; right; exact (A_infwX6.bmapA_InX _ _ _ _ Eb)|].
      unfold to_ablock. cbn. unfold ZRepA.hka_hdr, ZcHkStmtA.HKA_ZC in ES. clear - ES EN. lia. }
    assert (APO : 0 < out_cap -> (outp + out_cap <= F \/ F + 64 <= outp) /\ (outp + out_cap <= flagp \/ flagp + 1 <= outp)).
    { intros HO;destruct (proj1 (proj2 (OPOS HO))) as [heap|[fake|[_ fixed]]].
          - apply APB;exact (ZcFkKitA.inlist_of_placeZ (LB ++ LBL) FK outp out_cap (or_introl heap)).
          - apply APB;exact (ZcFkKitA.inlist_of_placeZ (LB ++ LBL) FK outp out_cap (or_intror fake)).
          - clear - fixed ALF FLO FLagb;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,GzipDecompStaticOutputAU.inside in *;lia. }
    assert (F47 : 0 <= F /\ F + 64 <= 2 ^ 47) by (clear - F0 FHI AFT AHi EKS; lia).
     
    assert (DZ := A_infwX3.obj_disj pv 112 F flagp PAM (proj1 APP) (proj2 APP) (proj1 F47) (proj2 F47)).
    assert (DS := A_infwX3.obj_disj S 7176 F flagp SAM (proj1 APS) (proj2 APS) (proj1 F47) (proj2 F47)).
    assert (DW : arr_len (is_window sT) <> 0 -> MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] W (arr_len (is_window sT))).
    { intros HW. assert (HW' : 0 < arr_len (is_window sT)) by (clear - HW WN0; lia).
      exact (A_infwX3.obj_disj W _ F flagp (WAM HW') (proj1 (APW HW')) (proj2 (APW HW')) (proj1 F47) (proj2 F47)). }
     
    unfold v in Lzs, Lsc, Llens, Lwork, Lcodes, Lwin, Lout, LmapZ.
    cbn [GzipUserZcInfWEA.infw_cvZA InflCtx6a.ca_ZP InflCtx6a.ca_S InflCtx6a.ca_I0 InflCtx6a.ca_P0 InflCtx6a.ca_WB
         InflCtx6a.ca_WN InflCtx6a.ca_fa InflCtx6a.ca_ff InflCtx6a.ca_opq wset_r w_s w_c w_r irset_next ir_put]
      in Lzs, Lsc, Llens, Lwork, Lcodes, Lwin, Lout, LmapZ.
    fold c' s' in Lzs, Lsc, Llens, Lwork, Lcodes, Lwin, Lout.
    unfold InflCtx6a.izsA in Lzs.
    destruct Lzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
    destruct WR as (WRS & WRW & WRP).
    pose proof (wr_at_transport psegsAUS m m2 pv _ WRP WMA) as WRZ.
    destruct (A_infwX2.x_zs M' m2 F flagp pv S (inp - 4) outp (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) c'
                {| zs_total_in := ic_total_in c'; zs_total_out := ic_total_out c'; zs_adler := ic_adler c';
                   zs_data_type := ic_data_type c'; zs_msg := ic_msg c' |}
                AG3 DZ WRZ PV0 PV8 PV64 PIMG Z0 Z8 Z16 Z24 Z32 Z40 Z48 Z56 Z64 Z72 Z80 Z96 Z88
                eq_refl eq_refl eq_refl eq_refl eq_refl MV Rti Rto Rad Rdt) as (ZS2 & CUR2).
     
    assert (WNe : W <> 0 -> arr_len (is_window sT) <> 0).
    { intros HW. destruct (WFACT HW) as (HB & HL & _). rewrite HL. apply Z.pow_nonzero; [lia | apply HB]. }
    destruct (A_infwX3.x_state M' m2 F flagp pv S W (arr_len (is_window sT)) (iset_head s' 0) AG3 DS DW
                ltac:(clear - SIMG; lia) ltac:(clear - S47; lia) ltac:(clear - CWB; lia) ltac:(clear - CWB; lia)
                Lsc Llens Lwork Lcodes Lwin) as (SC2 & CL2 & CW2 & CC2 & WC2).
    pose proof (GzipOutputCtxAU.ia_W8 _ C) as CW8. unfold v in CW8.
    cbn [GzipUserZcInfWEA.infw_cvZA InflCtx6a.ca_WB InflCtx6a.ca_WN] in CW8.
    assert (SHW' : 0 < arr_len (is_window sT) ->
                   MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] (shadow_of W)
                     (Z.of_nat (nshz W (arr_len (is_window sT))))).
    { intros HW. destruct (WFACT (WNZ HW)) as (_ & _ & Wm & _ & W47 & _).
      assert (WN8 : arr_len (is_window sT) mod 8 = 0).
      { destruct (UncompressShadowA.mod_ex W 16 ltac:(lia) Wm) as (q & Eq). rewrite Eq in CW8.
        replace (16 * q + arr_len (is_window sT)) with (arr_len (is_window sT) + 2 * q * 8) in CW8 by ring.
        rewrite Z.mod_add in CW8 by lia. exact CW8. }
      apply (A_infwX3.sh_disj W _ F flagp); [| exact WN8 | exact HW | clear - CWB; lia | exact W47 | exact F64
                                              | exact (proj1 (APW HW)) | exact FBLK | exact FLB].
      destruct (UncompressShadowA.mod_ex W 16 ltac:(lia) Wm) as (q & Eq). rewrite Eq. replace (16 * q) with ((2 * q) * 8) by ring.
      apply Z.mod_mul. lia. }
    assert (SHP := A_infwX3.sh_disj pv 112 F flagp PV8 eq_refl ltac:(lia) ltac:(clear - PV0; lia)
                     ltac:(clear - PAM; unfold amem_rng, SHB, HIGHMEM_LO in PAM; lia) F64 (proj1 APP) FBLK FLB).
    assert (S8 : S mod 8 = 0).
    { destruct (UncompressShadowA.mod_ex S 16 ltac:(lia) S16) as (q & Eq). rewrite Eq. replace (16 * q) with ((2 * q) * 8) by ring.
      apply Z.mod_mul. lia. }
    assert (SHS := A_infwX3.sh_disj S 7176 F flagp S8 eq_refl ltac:(lia) ltac:(clear - SIMG; lia) S47 F64 (proj1 APS)
                     FBLK FLB).
    destruct (A_infwX3.x_shz M' m2 F flagp pv S W (arr_len (is_window sT)) AG3 SHP SHS SHW' ltac:(clear - CWB; lia) WN0
                Sz Ss Sw) as (ZS3 & SS3 & SW3).
     
    split.
    { unfold ZiRepA.srep_infA_at_hz.
      split; [exact ZS2|].
      split; [unfold ZRepA.gzh_addrA; rewrite H0J; reflexivity|].
      split; [exact SC2|].
      split; [exact CL2|]. split; [exact CW2|]. split; [exact CC2|].
      split; [intros HW; rewrite EWLJ; exact (WC2 (WNe HW))|].
      split; [exact (A_infwX6.isk_rangesA_of_car s' CARJ)|].
      split; [unfold ZiRepA.isk_blocksA; rewrite ESBJ, EWBJ, EWLJ; exact (conj BKS BKW)|].
      split.
      { unfold ZiRepA.isk_wrA. rewrite EWLJ. split; [exact (wr_at_transport psegsAUS m m2 S _ WRS WMA)|].
        split; [intros HW; exact (wr_at_transport psegsAUS m m2 W _ (WRW HW) WMA) | exact WRZ]. }
      split; [unfold ZiRepA.isk_apartA; rewrite EWLJ; exact AP|].
      split; [exact (A_infwX6.isk_invA_of_car s' sT S W pv CARJ IV EWBJ EWLJ)|].
      unfold ZiRepA.isk_shA. split; [exact ZS3|]. split; [exact SS3|].
      intros HW. rewrite EWLJ. apply SW3. pose proof (WNe HW) as HN. clear - HN WN0. lia. }
     
    split.
    { replace (inp + (ic_next_in c' - 4)) with (inp - 4 + ic_next_in c') by ring.
      replace (zlength inb - (ic_next_in c' - 4)) with (ic_avail_in c') by (clear - NAi; lia).
      rewrite IbPostKitA.zlength_slice0A by exact No.
      replace (out_cap - ic_next_out c') with (ic_avail_out c') by (clear - NAo; lia).
      exact CUR2. }
     
    assert (NP1 : ic_next_out c' = put1) by (rewrite NPut, ERW; reflexivity).
    rewrite NP1.
    pose proof OUTC as (_ & WO). cbn [cells_size csize] in WO. rewrite Nat.add_0_r, Z2Nat.id in WO by (clear - OCAP; lia).
    pose proof (wr_at_transport psegsAUS m m2 outp _ WO WMA) as WRO.
    assert (DO : MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] outp put1).
    { destruct (Z_lt_le_dec 0 put1) as [HP|HP].
      - assert (HO : 0 < out_cap) by (clear - HP PU; lia). destruct (APO HO) as (A1 & A2).
        apply (A_infwX3.obj_disj outp put1 F flagp (OAMp HP)); [clear - A1 PU; lia | clear - A2 PU; lia | apply F47 | apply F47].
      - intros x Hx. clear - Hx HP. lia. }
    rewrite ERW in Lout.
    split; [exact (GzipUserOutputReturn.output_bytes M' m2 F flagp outp out_cap put1 (ic_outbuf c') WRO OIMG
                     ltac:(clear - OAM; unfold amem_rng, SHB, HIGHMEM_LO in OAM; lia) PU Lout AG3 DO)|].
     
    rewrite <- NP1.
    split; [exact Rcons|]. split; [exact (proj2 Rolen)|]. split; [exact Rrc | exact Rbytes].
  Qed.
End X.
