(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA FrameA FrameOccA CalleeR6a DeflPremA TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA A_d2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdEndWalk1U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcStmtA ZcHkStmtA ZcDeflStmtA ZcLiftA ZcC2TopA1 ZcC2TopA5 ZcC2LoopA1 ZcC2LoopA2 ZcKitA ZcC2EntA1 ZcC2EntA2 ZcC2EntA3 ZcC2EntA4 ZcC2KeepA CompressClientWrapAU ZcMainKitA ZcHkStmtAE CompressClientStmtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcLogC2D. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA BlkFactsKA LibRepAP A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcHwlU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Cells CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.


Local Ltac disj_any H := first [ exact H | (left; disj_any H) | (right; disj_any H) ].
Local Ltac disj_pick H := first [ disj_any H | (destruct H as [H|H]; [disj_pick H | disj_pick H]) | tauto ].

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module AF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Local Notation FKBo c F := (AB.mkABlock (AB.ABFake c) F (AF.fk_fsize c)).
Module BK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.RegsFull.
Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcC2CurA ZcC2LoopA3 ZcDeflA1K CompressEndStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflW4A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientFailureAU CompressClientSuccessAU CompressClientStateAU.
Lemma frees_ok_lifoA : forall (es tail : list zev) (I : list N), ZLogCompress.allocs_only es ->
  ZcLift.frees_ok (es ++ ZLogCompress.frees_of es ++ tail) I <-> ZcLift.frees_ok tail I.
Proof.
  induction es as [|e es IH]; intros tail I HA; [reflexivity|].
  inversion HA as [|e0 es0 He HA']; subst.
  destruct e as [b r| tk| b]; [| | destruct He].
  - cbn [app ZLogCompress.frees_of ZcLift.frees_ok]. rewrite <- app_assoc.
    rewrite (IH ([ZF b] ++ tail) (b :: I) HA'). cbn [app ZcLift.frees_ok ZcLift.nrem]. rewrite N.eqb_refl.
    split; [intros [_ H]; exact H| intros H; split; [left; reflexivity| exact H]].
  - cbn [app ZLogCompress.frees_of ZcLift.frees_ok]. exact (IH tail I HA').
Qed.

 
Lemma di_bad_c2A : forall level, -1 <= level <= 9 ->
  di_bad level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY = false.
Proof.
  intros level H. unfold di_bad, di_chk, di_level.
  destruct (Z.eqb_spec level Z_DEFAULT_COMPRESSION) as [E|E]; [reflexivity|].
  replace (level <? 0) with false by (symmetry; apply Z.ltb_ge; unfold Z_DEFAULT_COMPRESSION in E; lia).
  replace (9 <? level) with false by (symmetry; apply Z.ltb_ge; lia).
  reflexivity.
Qed.

Lemma hblk_outA : forall {rc : runConstT} (AI : AM.AMallocIface) L RNG st (LBk : list AB.ablock) (m : mem) p A k
    (NL : list ablk3) F FA lo x,
  AM.AHEAP AI L RNG st LBk m -> In (AB.mkABlock (AB.ABHeap p) A k) LBk ->
  (forall blk, In blk NL -> In (to_ablock blk) LBk /\ to_ablock blk <> AB.mkABlock (AB.ABHeap p) A k) ->
  (A + k <= AB.al_fake L \/ AB.al_fake L + AF.FAKESZ <= A) ->
  AB.al_fake L <= F -> F + 256 <= AB.al_fake L + AF.FAKESZ -> amem_rng (AB.al_fake L) AF.FAKESZ ->
  ATOP + 4096 <= lo -> lo + ZcDeflStmtA.DEFL_STACK_A <= FA -> A <= x < A + k ->
  ~ in_franges ((F + 32, 112) :: map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) x
  /\ ~ in_franges (FrameA.fake_out L) x /\ ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= x < FA).
Proof.
  intros rc AI L RNG st LBk m p A k NL F FA lo x HA IN HNL HF FL1 FL2 DAF ATL LOD Hx.
  pose proof (AM.AI_block AI _ _ _ _ _ _ _ _ HA IN) as (_ & (BK & _ & BT & _) & _).
  unfold AB.ablk, AB.AIMG_HI, AB.KLS in BK.
  split; [| split].
  - cbn [in_franges]. intros [H|H]; [clear - H Hx HF FL1 FL2; lia|].
    revert H HNL. induction NL as [|blk NL' IH]; intros H HNL; cbn [map in_franges] in H; [exact H|].
    destruct H as [H|H]; [| exact (IH H (fun b Hb => HNL b (or_intror Hb)))].
    destruct (HNL blk (or_introl eq_refl)) as (INb & NEb).
    pose proof (AM.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA INb IN NEb) as D.
    destruct blk as [[pb Ab] kb]. cbn [to_ablock fst snd AB.ab_addr AB.ab_size] in D, H.
    clear - D H Hx. lia.
  - unfold FrameA.fake_out. cbn [in_franges]. unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, AF.FAKESZ in *.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    clear - Hx HF BK BT DAF. intros [H|[H|[]]]; Z.div_mod_to_equations; lia.
  - unfold ZcDeflStmtA.DEFL_STACK_A in *. clear - Hx BT ATL LOD. lia.
Qed.

Section MainA.
  Context {rc : runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Variable RESV : list (Z * Z).
  Hypothesis HSM2 : FrameOccA.stack_malloc_occ6a AHEAPa 2.
  Hypothesis AMEMSET : CalleeR6a.asan_memset_run6aR.
  Hypothesis FFA : FrameFlagA.fake_flag_a AI.
  Hypothesis FREL : FrameA.fake_release_a AHEAPa.
  Variable marked : mem -> AM.AMallocIface.
  Hypothesis marked_ci : forall entry, AM.aci (marked entry) = AM.aci AI.
  Hypothesis marked_heap : forall entry L R st bs m,
    AM.AHEAP (marked entry) L R st bs m <-> AHEAPa L R st bs m /\ CompressClientShadowAU.keep entry m.
  Hypothesis DINIT : forall entry, ZcHkStmtAE.deflateInit2_zcA_e (marked entry) RESV.
  Hypothesis DEND : forall entry, CompressEndStmtA.deflateEnd_hkA (marked entry) RESV ZcHkStmtA.HKA_ZC req_zc.
  Hypothesis DEF : ZdDeflW4A.deflate_hkA1 AI ZcHkStmtA.HKA_ZC.
  Hypothesis HHB : forall L RNG st LB m p A n, AHEAPa L RNG st LB m -> In (AB.mkABlock (AB.ABHeap p) A n) LB ->
    A + n <= AB.al_fake L \/ AB.al_fake L + AF.FAKESZ <= A.
  Hypothesis HFAKE : forall L RNG st LB m, AHEAPa L RNG st LB m ->
    amem_rng (AB.al_fake L) AF.FAKESZ /\ AB.al_fake L mod 8 = 0 /\ AB.ablk (AB.al_fake L) (AB.al_fake L + AF.FAKESZ).

  Theorem compress2z_proofA : CompressClientWrapAU.compress2z_stmtA AI RESV.
  Proof.
    unfold CompressClientWrapAU.compress2z_stmtA.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
      lo dst dlc src dlen level inb junk errv PRE TT DC CK BUF LV.
    destruct PRE as (AH & ARS & HCI & LBR & AEF & DS32 & DAN & DAT & DCF & IDS & RFK & UAR & SMF & MI & RT & ERR & STK
                     & ATL & HHI & LOSP & SPT & SP16 & SZ & SW & TP & RA2 & FRM & MAL & MAL0 & FRE & VB & VS & RLO & RLS
                     & RIM & RIS).
    change CompressClientWrapAU.ZC_STACK_Z with 65472 in LOSP, SZ, SW.
    destruct BUF as (INB & INBB & INL & SRC0 & DSTC & DL & DST0 & DLC & D8 & CSRC & CDST & CDLC & AP1 & AP2 & AP3
                     & SRCI & DSTI & DLCI & SRC47 & DST47 & DLC47 & SLS & SLD & (DSZ0 & DAM & DRNG & DRDS) & HBS & HBD
                     & EDLC).
    pose proof (HFAKE _ _ _ _ _ AH) as (DAF & DA8 & DAK).
    pose proof (ZIface.zlength_nonneg inb) as ZIN.
    assert (DLC0 : 0 <= dlc).
    { let v := eval vm_compute in AddrAUS.img_hi in assert (Eih0 : AddrAUS.img_hi = v) by reflexivity. lia. }
    

    assert (SDL : src < 2 ^ 47 /\ dst < 2 ^ 47).
    { pose proof (AM.AI_layout AI _ _ _ _ _ AH) as (_ & _ & Lt47 & _).
      pose proof HBS as (ps0 & As0 & ks0 & INs0 & _ & Hs02).
      pose proof HBD as (pd0 & Ad0 & kd0 & INd0 & _ & Hd02).
      pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH
                    (in_or_app _ _ _ (or_introl (in_map to_ablock (LB ++ LBL) (ps0, As0, ks0)
                                                   (in_or_app _ _ _ (or_introl INs0)))))) as (_ & _ & Bs03).
      pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH
                    (in_or_app _ _ _ (or_introl (in_map to_ablock (LB ++ LBL) (pd0, Ad0, kd0)
                                                   (in_or_app _ _ _ (or_introl INd0)))))) as (_ & _ & Bd03).
      cbn [to_ablock AB.ab_addr AB.ab_size fst snd] in Bs03, Bd03.
      clear - Bs03 Bd03 Hs02 Hd02 ZIN DL ATL LOSP SPT Lt47. cbv beta delta [ZIface.zlength Prelim.zlength] in *.
      lia. }
     
    destruct (ZLogCompress.compress2_run (d_alloc_n d) (d_sched32 d) (d_cfg d) dlen inb level)
      as (aR & gR & E & _ & _ & _ & es & fr & HA & _ & _ & _ & HL & HB).
    change (ZLogCompress.gh (d_alloc_n d) (d_sched32 d) (d_cfg d) 0 []) with (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) in E.
    destruct (HB ltac:(lia) INBB) as (Hfr & _ & _). subst fr.
    apply (ZcLiftA.zliftD_tblA (amallocD RESV) afreeD req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d aR gR
             RNG s _ _ E).
    { rewrite HL, <- (app_nil_r (ZLogCompress.frees_of es)). apply (proj2 (frees_ok_lifoA es [] [] HA)). exact I. }
     
    eapply ZcLiftA.implMDA_evtF.
    { exact (ZcC2TopA1.c2_to_dinit AI HSM2 AMEMSET FFA L RNG (psa_m s) _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src (zlength inb) level dlen AH SMF MI RT STK ATL HHI
               LOSP SPT SP16 SZ TP RLO RIM RFK ltac:(lia) DAF DLC D8 DLCI DLC47 DL
               (ShadowA.shz0_shz psegsAUS m dlc 8 DLC0 ltac:(clear; lia) DSZ0) DAM DRNG DRDS
               ltac:(intros x Hx; exact (ZcMainKitA.aclient_addr_mono _ _ _ _ x (ZcMainKitA.lbk_sub LB LBL FK) (CDLC x Hx)))
               (conj SRC0 (proj1 SDL))
               ltac:(clear - INL ZIN; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia)
               (conj DST0 (proj2 SDL))). }
    intros ms1 POST1.
    destruct POST1 as (F & R & M & a & b & -> & RFR & K1 & K2 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K8 & K9
                       & K18 & K19 & K20 & K21 & K22 & K23 & K24 & K25 & K26 & K27 & K3 & K4 & HA1 & F0 & F64 & ABK
                       & FIN1 & FIN2 & SV & C24 & C48 & ZS & SZS & FLW & SWF & FMP & CDL & MI1 & RT1 & SZ1 & AGM & FKK & G1).
    set (SP := bv_unsigned sp) in *. set (FA := ZcKitA.fz_of SP) in *.
    pose proof (ZcKitA.fz_of_bounds SP) as (Fa1 & Fa2). fold FA in Fa1, Fa2. unfold ZcKitA.ZC_SAVE in Fa1.
    assert (AGM' : agree_out ((FA - 4096, SP - FA + 4096) :: FrameA.fake_out L
                              ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) m M).
    { intros x Hx. cbn [in_franges] in Hx. apply AGM; [lia| intros Y; apply Hx; right; exact Y]. }
    let v := eval vm_compute in AddrAUS.img_hi in assert (Eih : AddrAUS.img_hi = v) by reflexivity.
    pose proof (AM.AI_layout AI _ _ _ _ _ AH) as (Ly1 & Ly2 & Ly3 & Ly4 & _ & _ & AF1 & AF2).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi. unfold AB.AIMG_HI in AF1.
     
    assert (IMGK : forall A n, 0 <= A -> A + n <= AddrAUS.img_hi -> disj_franges ((FA - 4096, SP - FA + 4096)
                     :: FrameA.fake_out L ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) A n).
    { intros A n HA0 HAn x Hx Hin. cbn [in_franges app FrameA.fake_out] in Hin.
      unfold shadow_of, SHB, AF.FAKESZ, HIGHMEM_LO, CompressClientStmtAU.ZC_STACK_A in *.
      rewrite !Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
      Z.div_mod_to_equations. lia. }
     
    destruct RFR as (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18
                     & x19 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & ->).
    assert (E1 : x1 = zw ZcC2EntA3.pcz_c2di_ret) by exact K1. assert (E2 : x2 = zw FA) by exact K2.
    assert (E10 : x10 = zw (F + 32)) by exact K10. assert (E11 : x11 = zw level) by exact K11.
    assert (E12 : x12 = zw 8) by exact K12. assert (E13 : x13 = zw 15) by exact K13.
    assert (E14 : x14 = zw 8) by exact K14. assert (E15 : x15 = zw 0) by exact K15.
    assert (E16 : x16 = zw AddrAUS.d_compress____str) by exact K16. assert (E17 : x17 = zw 112) by exact K17.
    assert (E8 : x8 = zw SP) by exact K8. assert (E9 : x9 = zw FA) by exact K9.
    assert (E18 : x18 = zw F) by exact K18. assert (E19 : x19 = zw dlc) by exact K19.
    assert (E20 : x20 = zw (zlength inb)) by exact K20. assert (E21 : x21 = zw dlen) by exact K21.
    assert (E22 : x22 = zw src) by exact K22. assert (E23 : x23 = zw level) by exact K23.
    assert (E24 : x24 = zw (F + 32)) by exact K24. assert (E25 : x25 = zw (ZcC2EntA2.zfsh F)) by exact K25.
    assert (E26 : x26 = zw F) by exact K26. assert (E27 : x27 = zw (dlc / 2 ^ 3 + 2147450880)) by exact K27.
    assert (E3 : x3 = gp) by exact K3. assert (E4 : x4 = tp) by exact K4.
    clear K1 K2 K10 K11 K12 K13 K14 K15 K16 K17 K8 K9 K18 K19 K20 K21 K22 K23 K24 K25 K26 K27 K3 K4.
    subst x1 x2 x3 x4 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27.
     
    assert (RWM : forall A cs, rw_cells psegsAUS m A cs -> 0 <= A -> A + Z.of_nat (Lib.Cells.cells_size cs) <= AddrAUS.img_hi ->
                    rw_cells psegsAUS M A cs).
    { intros A cs H HA0 HAn. eapply (ShadowKitA.rw_cells_agree psegsAUS _ m M); [exact H| exact AGM'|].
      intros x Hx. apply (IMGK A (Z.of_nat (Lib.Cells.cells_size cs)) HA0 HAn). lia. }
    assert (EPB : PAEF_BLOCK + 24 <= AddrAUS.img_hi /\ PAEF_EXT + 4096 <= AddrAUS.img_hi /\ 0 <= PAEF_BLOCK /\ 0 <= PAEF_EXT)
      by (vm_compute; repeat split; discriminate).
    assert (AEF1 : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT M (sd_blocks d [])).
    { destruct AEF as (A1 & A2 & A3 & (rest & Hr & A4)).
       
      assert (B1 := RWM _ _ A1 ltac:(first [ (clear - EPB Hr; lia) | idtac "FB3-L387"; lia ])
                               ltac:(first [ (cbn; clear - EPB Hr; lia) | idtac "FB4-L387"; (cbn; lia) ])).
      assert (B2 := RWM _ _ A2 ltac:(first [ (clear - EPB Hr; lia) | idtac "FB5-L387"; lia ])
                               ltac:(first [ (cbn; clear - EPB Hr; lia) | idtac "FB6-L387"; (cbn; lia) ])).
      assert (B3 := RWM _ _ A3 ltac:(first [ (clear - EPB Hr; lia) | idtac "FB7-L388"; lia ])
                               ltac:(first [ (cbn; clear - EPB Hr; lia) | idtac "FB8-L388"; (cbn; lia) ])).
      assert (B4 := RWM _ _ A4 ltac:(first [ (clear - EPB Hr; lia) | idtac "FB9-L388"; lia ])
        ltac:(first [ (clear - EPB Hr; change (Z.of_nat (Lib.Cells.cells_size [CB 4096%nat _])) with 4096%Z; lia)
                    | idtac "FB10-L388"; (cbn; lia) ])).
      destruct d. exact (conj B1 (conj B2 (conj B3 (ex_intro _ rest (conj Hr B4))))). }
    assert (ERR1 : rw_cells psegsAUS M RERRNO_A [C4 errv]).
    { apply RWM; [exact ERR | vm_compute; discriminate | cbn; vm_compute; discriminate]. }
    assert (EVP : 0 <= CompressClientStmtAU.ZC_VER_C /\ CompressClientStmtAU.ZC_VER_C + 1 <= AddrAUS.img_hi) by (vm_compute; split; discriminate).
    assert (VB1 : bytes_at psegsAUS M CompressClientStmtAU.ZC_VER_C [Z_to_bv 8 49]).
    { eapply (ShadowKitA.bytes_at_agree psegsAUS _ m M); [exact VB| exact AGM'|]. intros i Hi. cbn in Hi.
      apply (IMGK CompressClientStmtAU.ZC_VER_C 1); lia. }
    assert (VS1 : exists vk, u8ro psegsAUS M (shadow_of CompressClientStmtAU.ZC_VER_C) [Z_to_bv 8 vk]
                             /\ addr_ok CompressClientStmtAU.ZC_VER_C vk /\ 0 <= vk < 256).
    { destruct VS as (vk & HU & Hk1 & Hk2). exists vk. split; [| split; assumption].
      eapply (ShadowKitA.bytes_at_agree psegsAUS _ m M); [exact HU| exact AGM'|]. intros i Hi. cbn in Hi.
      replace i with 0%nat by lia. rewrite Z.add_0_r. intros Hin. cbn [in_franges app FrameA.fake_out] in Hin.
      pose proof DAM as DA.
       
       
      first [ (clear - Hin DA DAF EVP Fa1 Fa2 LOSP ATL ALo AHi HHI AF1 AF2 SPT Ly3;
               unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, AF.FAKESZ, CompressClientStmtAU.ZC_STACK_A in *;
               rewrite !Z.shiftr_div_pow2 in Hin by lia; change (2 ^ 3) with 8 in Hin;
               Z.div_mod_to_equations; lia)
            | idtac "FB11-L404";
              (unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, AF.FAKESZ, CompressClientStmtAU.ZC_STACK_A in *;
               rewrite !Z.shiftr_div_pow2 in Hin by lia; change (2 ^ 3) with 8 in Hin;
               Z.div_mod_to_equations; lia) ]. }
     
    assert (STK1 : stk psegsAUS M lo FA)
      by (apply (ZcC2TopA0.stk_growZ m M lo SP FA STK G1); unfold HIGHMEM_LO in HHI; lia).
    assert (SZD : stk_shz0 psegsAUS M FA 8192).
    { unfold stk_shz0 in SZ, SZ1 |- *. replace (FA - 8192) with (FA - 8192) by lia.
      assert (S0 : shz0 psegsAUS m (FA - 8192) 4096).
      { eapply (ZcC2EntA4.zc_shz0_mid m (SP - 65472) 65472); [exact SZ | | | | | | reflexivity | reflexivity | lia];
           
          first [ (clear - Fa1 Fa2 LOSP SP16 ATL ALo HHI; unfold CompressClientStmtAU.ZC_STACK_A, HIGHMEM_LO in *;
                   Z.div_mod_to_equations; lia)
                | idtac "FB12-L411"; (unfold CompressClientStmtAU.ZC_STACK_A in *; Z.div_mod_to_equations; lia) ]. }
      assert (S0' : shz0 psegsAUS M (FA - 8192) 4096).
      { eapply (ShadowE1.shz0_agree psegsAUS _ m M); [exact AGM' | | exact S0].
        assert (EN : Z.of_nat (nshz (FA - 8192) 4096) = 512).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
        pose proof DAM as DA.
        intros x Hx Hin. rewrite EN in Hx. cbn [in_franges app FrameA.fake_out] in Hin.
        rewrite !ShadowSym.shadow_of_div in Hx, Hin. change (2 ^ 3) with 8 in Hx, Hin.
        clear - Hx Hin DA DAF Fa1 Fa2 LOSP ATL HHI AF2 AF1 ALo AHi SPT Ly3.
        unfold amem_rng, shadow_of, SHB, AF.FAKESZ, HIGHMEM_LO, CompressClientStmtAU.ZC_STACK_A in *.
        rewrite ?Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
        Z.div_mod_to_equations. lia. }
      replace 8192 with (4096 + 4096) by lia.
      apply (ShadowKitA.shz0_app psegsAUS M (FA - 8192) 4096 4096); [clear - Fa1 LOSP HHI; unfold HIGHMEM_LO, CompressClientStmtAU.ZC_STACK_A in *; lia | lia | lia
        | clear - Fa2; Z.div_mod_to_equations; lia | clear - Fa2; Z.div_mod_to_equations; lia
        | clear - Fa1 SPT Ly3; lia | exact S0' |].
      replace (FA - 8192 + 4096) with (FA - 4096) by lia. exact SZ1. }
     
    assert (HAP : AHEAPa L RNG (psa_m s) (map to_ablock ((LB ++ LBL) ++ []) ++ (FKBo 2 F :: FK)) M).
    { eapply (AM.AI_perm AI); [| exact HA1]. rewrite app_nil_r. apply Permutation_middle. }
     
    assert (IOT : ZcC2KeepA.img_sh_out ((FA - 4096, SP - FA + 4096) :: FrameA.fake_out L
                                          ++ [(shadow_of (FA - 4096), 512); (dlc, 8)])).
    { intros x Hx Hin. cbn [in_franges app FrameA.fake_out] in Hin.
      clear - Hx Hin DAF DAM AF1 Fa1 LOSP HHI.
      unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, AF.FAKESZ, CompressClientStmtAU.ZC_STACK_A in *.
      rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
    pose proof (ZcC2KeepA.trees_tab_agreeA _ m M AGM' IOT TT) as TT1.
    pose proof (ZcC2KeepA.ck_tabs_agreeA _ m M AGM' IOT CK) as CK1.
    assert (DC1 : DeflPremA.dcfg_okA M).
    { pose proof DC as (_ & DCS). split; [exact (AM.AI_relro AI _ _ _ _ _ HA1)|].
      eapply (ZcC2KeepA.img_shz0_agree _ m M); [exact AGM'| exact IOT| vm_compute; discriminate| reflexivity
                                               | vm_compute; discriminate| exact DCS]. }
     
    pose proof HHI as HHI'. unfold HIGHMEM_LO in HHI'. pose proof LOSP as LOSP'. unfold CompressClientStmtAU.ZC_STACK_A in LOSP'.
    assert (UFA : bv_unsigned (zw FA) = FA) by (apply u_zw_small; clear - Fa1 LOSP' HHI' SPT Ly3; lia).
    assert (SDB : d_blocks (sd_blocks d []) = [] /\ d_sched32 (sd_blocks d []) = d_sched32 d
                  /\ d_alloc_n (sd_blocks d []) = d_alloc_n d /\ d_cfg (sd_blocks d []) = d_cfg d)
      by (destruct d; repeat split).
    destruct SDB as (SB1 & SB2 & SB3 & SB4).
    pose proof RFK as (RF1 & RF2 & RF3).
    assert (RPV : rng RNG (F + 32) A_i2wStmt.ZSTRM_SIZE_A).
    { apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ in *; lia. }
    assert (RSV : rng RNG (shadow_of (F + 32)) (Z.of_nat (nshz (F + 32) A_i2wStmt.ZSTRM_SIZE_A))).
    { apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8;
        unfold nshz, shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB, A_i2wStmt.ZSTRM_SIZE_A,
          AF.FAKESZ in *;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations;
        lia. }
     
    assert (SLZ0 : ZdStmtA.slice_okA RNG M (F + 32) 112).
    { apply (ZcDeflA1K.slice_of_frameZ RNG M F 256 (F + 32) 112 SZS SWF).
      - exact F64.
      - reflexivity.
      - lia.
      - lia.
      - lia.
      - lia.
      - clear - DAF FIN1 FIN2. unfold amem_rng, AF.FAKESZ in *. lia.
      - apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia.
      - apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, AF.FAKESZ in *;
          rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    assert (SH1 : CompressClientShadowAU.keep m M).
    { intros range_start range_size W _. eapply wr_at_transport; [exact W|exact (ShadowKitA.wmono_grow psegsAUS m M G1)]. }
    pose proof (DINIT m L RNG (sd_blocks d []) s (LB ++ LBL) [] (FKBo 2 F :: FK) M (zw ZcC2EntA3.pcz_c2di_ret) (zw FA) gp
                  tp x5 x6 x7 (zw SP) (zw FA) (zw F) (zw dlc) (zw (zlength inb)) (zw dlen) (zw src) (zw level)
                  (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) x28 x29 x30 x31 FR fc lo
                  (F + 32) level MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY AddrAUS.d_compress____str a b errv) as H1.
    rewrite UFA, SB1, SB2, SB3, SB4, marked_ci in H1.
    specialize (H1 (proj2 (marked_heap _ _ _ _ _ _) (conj HAP SH1)) ARS HCI I AEF1 DS32 DAN
                   ltac:(clear - DAT; unfold A_d2wStmt.D2W_TICKS, CompressClientStmtAU.ZC_TICKS_A in *; lia) DCF
                   (ids_ok_nil _) MI1 RT1 ERR1 STK1 ATL HHI
                   ltac:(clear - Fa1 LOSP'; unfold A_d2wStmt.D2W_LO_A,
                           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK; lia) ltac:(clear - Fa1 SPT; lia)
                   ltac:(clear - Fa2; Z.div_mod_to_equations; lia) ltac:(unfold A_d2wStmt.D2W_STACK_A; exact SZD) TP
                   ltac:(vm_compute; reflexivity) FRM TT1 DC1 CK1 MAL FRE ltac:(split; [apply Z.leb_le | apply Z.ltb_lt]; reflexivity) VB1 VS1 ZS
                   ltac:(clear - F64; Z.div_mod_to_equations; lia) ltac:(clear - F0; lia) SZS
                   ltac:(clear - DAF FIN1 FIN2; unfold amem_rng, A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ, SHB, HIGHMEM_LO in *;
                         lia)
                   ltac:(clear - FIN1 AF1; lia)
                   ltac:(clear - FIN2 AF2 ATL; unfold A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ in *; lia)
                   ltac:(exists (FKBo 2 F); split; [apply in_or_app; right; left; reflexivity|];
                         cbn [AB.ab_addr AB.ab_size]; rewrite ZcC2TopA1.fk_fsize2; unfold A_i2wStmt.ZSTRM_SIZE_A;
                         clear - F0; lia)
                   RLO RLS RIM RIS RPV RSV SLZ0 ltac:(clear - LV; lia) ltac:(clear - LV; unfold MAX_WBITS; lia)
                   ltac:(clear - LV; unfold DEF_MEM_LEVEL; lia) ltac:(clear - LV; unfold Z_DEFAULT_STRATEGY; lia)).
    match type of H1 with implMDA _ _ _ ?Q _ => set (Q1 := Q) in H1 end.
    match goal with |- implMDA _ _ _ ?Q _ => set (QT := Q) end.
    pose proof (di_bad_c2A level LV) as Hbad.
     
    assert (FAILK : forall r1 d1 sF RNGF msF, Q1 ((None, r1), d1) sF RNGF msF ->
              implMDA RNGF (zliftD (amallocD RESV) afreeD req_zc G0 (fun _ => ZIface.sret (zr_rc r1, @nil Z, 0)) d1)
                sF QT msF).
    { intros r1 d1 sF RNGF msF POSTF. unfold Q1 in POSTF.
      eapply (CompressClientStateAU.return_state AI marked marked_ci marked_heap m) in POSTF as [POSTF SH].
      clear - POSTF SH UFA SB3 AH DAF DA8 FIN1 FIN2 F0 F64 ABK HA1 AF1 AF2 ALo AHi Ly3 Fa1 Fa2 AGM' FKK SZ SZ1 STK G1 SV FLW
        SWF FMP CDL DLC D8 DSTC DL CDST CDLC DSTI DLCI DST47 DLC47 AP2 LOSP' HHI' ATL SPT SP16 RA2 RLO RLS RF1 RF2 FFA FREL DAM.
      exact (CompressClientFailureAU.c2m_failA AI RESV FFA FREL L RNG d s LB LBL FK m errv FR ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src dlen level inb junk AH STK ATL SPT SP16 SZ RA2 RLO RLS DSTC DL DLC D8 CDST CDLC AP2 DSTI DLCI DST47 DLC47 DAM DAF DA8 F M HA1 F0 F64 ABK FIN1 FIN2 SV FLW SWF FMP CDL SZ1 FKK G1 Fa1 Fa2 AGM' Ly3 AF1 AF2 HHI' LOSP' UFA SB3 RF1 RF2 r1 d1 sF RNGF msF SH POSTF). }
     
    { destruct (ZLogCompress.den (d_alloc_n d) (d_sched32 d) (d_cfg d) 0) eqn:FD0.
      {  
        pose proof (ZLogCompress.init_fail0 (d_alloc_n d) (d_sched32 d) (d_cfg d) (mkZCall [] 0 zstrm0) level [] Hbad FD0)
          as E1.
        change (ZLogCompress.gh (d_alloc_n d) (d_sched32 d) (d_cfg d) 0 []) with (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
          in E1.
        eapply (ZcLiftA.zliftD_seqA (amallocD RESV) afreeD req_zc G0
                  (fun hk => deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL
                               Z_DEFAULT_STRATEGY)
                  (fun ri _ => ZIface.sret (zr_rc (snd ri), @nil Z, 0)) (fun hk => compress2_m hk dlen inb level)
                  (sd_blocks d []));
          [rewrite SB3, SB2, SB4; exact E1| | rewrite SB2, SB4; reflexivity| exact H1| ].
        - rewrite SB3, SB2, SB4. unfold compress2_m. rewrite (ZLogFacts.sbind_run _ _ _ _ _ E1). cbv beta iota zeta.
          reflexivity.
        - intros d1 sF RNGF msF POSTF. exact (FAILK _ d1 sF RNGF msF POSTF). }
      pose proof (ZLogCompress.init_granted (d_alloc_n d) (d_sched32 d) (d_cfg d) (mkZCall [] 0 zstrm0) level [] Hbad FD0)
        as HI.
      rewrite app_nil_r in HI.
      change (ZLogCompress.gh (d_alloc_n d) (d_sched32 d) (d_cfg d) 0 []) with (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
        in HI.
      destruct (ZLogCompress.den (d_alloc_n d) (d_sched32 d) (d_cfg d) 1 || ZLogCompress.den (d_alloc_n d) (d_sched32 d) (d_cfg d) 2
                || ZLogCompress.den (d_alloc_n d) (d_sched32 d) (d_cfg d) 3
                || ZLogCompress.den (d_alloc_n d) (d_sched32 d) (d_cfg d) 4) eqn:FDx.
      {  
        rewrite (ZLogCompress.k5_fail (d_alloc_n d) (d_sched32 d) (d_cfg d) (mkZCall [] 0 zstrm0) level FDx
                   (ZLogCompress.dinit_evs (d_alloc_n d) (d_sched32 d) (d_cfg d))) in HI.
        match type of HI with _ = Prog.MRet ((None, ?R), ZLogCompress.gh _ _ _ 5 ?LL) =>
          revert HI; generalize LL as L5; generalize R as R2; intros R2 L5 HI end.
        eapply (ZcLiftA.zliftD_seqA (amallocD RESV) afreeD req_zc G0
                  (fun hk => deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL
                               Z_DEFAULT_STRATEGY)
                  (fun ri _ => ZIface.sret (zr_rc (snd ri), @nil Z, 0)) (fun hk => compress2_m hk dlen inb level)
                  (sd_blocks d []) (None, R2) (ZLogCompress.gh (d_alloc_n d) (d_sched32 d) (d_cfg d) 5 L5)
                  (zr_rc R2, @nil Z, 0) (ZLogCompress.tk (d_alloc_n d) 5) []);
          [rewrite SB3, SB2, SB4; exact HI| | rewrite SB2, SB4; reflexivity| exact H1| ].
        - rewrite SB3, SB2, SB4. unfold compress2_m. rewrite (ZLogFacts.sbind_run _ _ _ _ _ HI). cbv beta iota zeta.
          reflexivity.
        - intros d1 sF RNGF msF POSTF. exact (FAILK _ d1 sF RNGF msF POSTF). }
       
      apply Bool.orb_false_elim in FDx as [FDx FD4]. apply Bool.orb_false_elim in FDx as [FDx FD3].
      apply Bool.orb_false_elim in FDx as [FD1 FD2].
      rewrite (ZLogCompress.k5_ok (d_alloc_n d) (d_sched32 d) (d_cfg d) (mkZCall [] 0 zstrm0) level FD1 FD2 FD3 FD4
                 (ZLogCompress.dinit_evs (d_alloc_n d) (d_sched32 d) (d_cfg d))) in HI.
      set (SOK := ZLogCompress.sOK (d_alloc_n d) (mkZCall [] 0 zstrm0) level) in HI.
      set (x0 := mkC2 SOK (zr_strm (zret_of_cs (ds_strm SOK) Z_OK)) dlen (ZIface.zlength inb) 0 0 0 [] Z_OK).
      set (X := compress2_loop (Z.to_nat (dlen + ZIface.zlength inb + 2)) inb x0).
      pose proof (ZLogCompress.CI_init (d_alloc_n d) dlen inb level Hbad ltac:(lia)) as C0.
      fold SOK in C0. fold x0 in C0.
      pose proof (ZLogCompress.c2_loop_CI inb _ dlen INBB (Z.to_nat (dlen + ZIface.zlength inb + 2)) _ C0) as CX.
      fold X in CX.
      pose proof (DeflateInv.cf_check _ (proj1 (ZLogCompress.ci_DI _ _ _ CX))) as CHK.
      set (RES := ((if c2_err X =? Z_STREAM_END then Z_OK else c2_err X), List.rev_append (c2_out_rev X) [],
                   zs_total_out (c2_z X))).
      eapply (ZcLiftA.zliftD_seqA (amallocD RESV) afreeD req_zc G0
                (fun hk => deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL
                             Z_DEFAULT_STRATEGY)
                (fun _ hk => ZIface.sbind (deflateEnd_m hk (c2_s X) (mkZCall [] 0 (c2_z X))) (fun _ => ZIface.sret RES))
                (fun hk => compress2_m hk dlen inb level) (sd_blocks d []) _ _ RES _ (ZLogFacts.dend_frees (c2_s X)));
        [rewrite SB3, SB2, SB4; exact HI| | | exact H1| ].
      - rewrite SB3, SB2, SB4. unfold compress2_m. rewrite (ZLogFacts.sbind_run _ _ _ _ _ HI). cbv beta iota zeta.
        rewrite (ZLogFacts.sbind_run _ _ _ _ _ (ZdEndWalk1U.deflateEnd_run req_zc G0 (c2_s X) (mkZCall [] 0 (c2_z X)) _ CHK)).
        reflexivity.
      - rewrite SB2, SB4.
        rewrite (ZLogFacts.sbind_run _ _ _ _ _ (ZdEndWalk1U.deflateEnd_run req_zc G0 (c2_s X) (mkZCall [] 0 (c2_z X)) _ CHK)).
        cbn [zg_tick zg_sched32 zg_cfg zg_log ZIface.sret]. rewrite app_nil_r. reflexivity.
      - intros d1 sS RNGS msS POSTS. unfold Q1 in POSTS.
        eapply (CompressClientStateAU.return_state AI marked marked_ci marked_heap m) in POSTS as [POSTS SH].
        clear - POSTS SH marked_heap marked_ci DEND UFA SB1 SB2 SB3 SB4 AH DAF DA8 FIN1 FIN2 F0 F64 ABK HA1 AF1 AF2 ALo AHi Ly3 Fa1 Fa2 AGM' FKK SZ SZ1 STK G1
          SV FLW SWF FMP CDL DLC D8 DSTC DL DST0 CDST CDLC DSTI DLCI DST47 DLC47 AP1 AP2 AP3 LOSP' HHI' ATL SPT SP16 RA2 RLO
          RLS RIM RIS RF1 RF2 RF3 FFA FREL DAM C24 INB INBB INL SRC0 SRCI SRC47 CSRC HBS HBD EDLC DSZ0 DRNG DRDS DLC0 DEF DEND HHB CHK CX C0 SW
          TP FRE FRM HCI DAK SZS.
        rename FR into FR'. unfold ZcHkStmtAE.d2z_postA_e in POSTS. cbv beta iota zeta in POSTS.
        destruct POSTS as (FPL & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                           & fc' & m' & nb & NL & -> & FRM' & ED1 & TK1 & IDB & NDB & LBR1 & HP2 & SO2 & AEF2 & MI2 & RT2
                           & ERR2 & ST2 & SZ2 & KP2 & WR2 & TT2 & DC2 & CK2 & RCB & RC0 & PERM & SREP & GZ0).
        rewrite (CompressClientStateAU.compress_errno d dlen inb level errv) in ERR2.
        assert (oldKP : forall a, 0 <= a < 2^64 -> AM.aclient_addr (AM.aci AI)
          (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) (bv_unsigned (zw FA)) a -> ~ ZcHkStmtA.d2zX (F+32) a ->
          m' (wa a) = M (wa a) /\ (wview psegsAUS M (wa a) <> None -> wview psegsAUS m' (wa a) <> None)).
        { intros a range client outside. apply KP2; try assumption. unfold ZcHkStmtAE.writes, ZcHkStmtA.d2zX, LibRepA.fp_strmA in *. lia. }
        clear KP2. rename oldKP into KP2.
        rewrite UFA in ST2, SZ2, KP2. rewrite SB3 in TK1.
        set (IMP := fun ms' => implMDA RNGS (zliftD (amallocD RESV) afreeD req_zc G0
                       (fun hk => sbind (deflateEnd_m hk (c2_s X) (mkZCall [] 0 (c2_z X))) (fun _ => sret RES)) d1) sS QT ms').
        apply (ZcLiftA.implMDA_evtF RNGS _ sS QT IMP); [| intros ms' H; exact H].
        rewrite RC0.
        replace (ret_pc (zw ZcC2EntA3.pcz_c2di_ret)) with (zw ZcC2LoopA1.pcz_c2di_r)
          by (apply bv_eq; vm_compute; reflexivity).
        assert (EPB2 : PAEF_BLOCK + 12 <= AddrAUS.img_hi /\ RERRNO_A + 4 <= AddrAUS.img_hi /\ 0 <= PAEF_BLOCK
                       /\ 0 <= RERRNO_A) by (vm_compute; repeat split; discriminate).
        assert (FB : AddrAUS.img_hi <= F /\ F + 256 <= ATOP) by (clear - FIN1 FIN2 AF1 AF2; unfold AF.FAKESZ in *; lia).
         
        assert (FRAMEK : forall x : word, FA <= bv_unsigned x < SP -> m' x = M x).
        { intros x Hx. rewrite <- (zw_u x). refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) _ _)).
          - left. clear - Hx SPT Ly3. lia.
          - unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. clear - Hx FB EPB2 ATL LOSP' Fa1. lia. }
        assert (FM' : forall x : word, F <= bv_unsigned x < F + 256 -> m' x <> None).
        { intros x Hx. destruct (Z_lt_le_dec (bv_unsigned x) (F + 32)) as [C1|C1];
            [| destruct (Z_lt_le_dec (bv_unsigned x) (F + 32 + 112)) as [C2|C2]].
          2: { apply (ZdDeflRepA.mapped_of_wr_atA m' (F + 32) 112 WR2 ltac:(right; clear - FB; lia)). lia. }
          all: rewrite <- (zw_u x); intros EN0; apply (FMP x Hx); rewrite <- (zw_u x).
          all: assert (KX : M (Z_to_bv 64 (bv_unsigned x)) = m' (Z_to_bv 64 (bv_unsigned x)))
                 by (symmetry; refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) _ _));
                     [right; right; left; exists (FKBo 2 F); split; [apply in_or_app; right; left; reflexivity|];
                      cbn [AB.ab_addr AB.ab_size]; rewrite ZcC2TopA1.fk_fsize2; lia
                     | unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA; first [clear - Hx C1 FB EPB2; lia | clear - Hx C1 C2 FB EPB2; lia]]).
          all: change (Z_to_bv 64 (bv_unsigned x)) with (zw (bv_unsigned x)) in KX; rewrite KX; exact EN0. }
         
        assert (C24' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell Segs6a.s6a_segs m' (FA + 24) 8 dst).
        { apply (ZcC2TopA1.cell_keep_pw M m'); [clear - Fa1 LOSP' HHI'; lia| clear - Fa1 SPT Ly3; cbn; lia| | exact C24].
          intros x Hx. cbn in Hx. apply FRAMEK. clear - Hx Fa1. lia. }
         
        assert (RS40 : rng RNGS (F + 32) 40).
        { apply (ZcC2KeepA.rng_fpk_ablk L RNG RNGS _ _ FPL);
            [eapply AB.ablk_sub; [exact ABK| clear; lia| clear; lia]|].
          apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia. }
        assert (R24 : rng RNGS (FA + 24) 8).
        { apply (ZcC2KeepA.rng_fpk_atop L RNG RNGS _ _ FPL); [clear - Fa1 LOSP' ATL; lia|].
          apply (rng_sub _ _ _ _ _ RLO); clear - Fa1 LOSP' SPT; lia. }
        pose proof (ZIface.zlength_nonneg inb) as ZIN.
        destruct (@ZcC2LoopA1.c2_setup (OP.mkFP FR' fc') RNGS m'
                    (mkR (zw ZcC2EntA3.pcz_c2di_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA) (Z_to_bv 64 0) a1' a2' a3' a4'
                         a5' a6' a7' (zw F) (zw dlc) (zw (zlength inb)) (zw dlen) (zw src) (zw level) (zw (F + 32))
                         (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) t3' t4' t5' t6')
                    FA (F + 32) src dst eq_refl eq_refl eq_refl eq_refl ltac:(clear - Fa1 LOSP' HHI'; lia)
                    ltac:(clear - Fa1 SPT Ly3; lia) ltac:(clear - FB; lia) ltac:(clear - FB AHi; lia)
                    ltac:(clear - F64; Z.div_mod_to_equations; lia)
                    ltac:(clear - SRC0 SRC47 ZIN; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia)
                    ltac:(clear - DSTI DST47 DL; lia) ltac:(left; clear - FB ATL LOSP' Fa1; lia)
                    C24' ltac:(intros y Hy; apply FM'; lia) R24 RS40)
          as (R1 & M1 & MS1 & G22 & KEEP1 & CNI & CAI & CNO & CAO & AG1 & GR1).
        rewrite !BK.mkst_MS in MS1. apply (ZcC2LoopA3.evtF_pre _ _ _ _ MS1).
        pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNGS _ _ MS1)
                      ltac:(cbn [ms_regs MS]; apply RF.rfull_mkR)) as RFR1.
        cbn [ms_regs MS] in RFR1.
        rewrite (ZcC2LoopA3.rfull_getr_eq R1 (zw ZcC2EntA3.pcz_c2di_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA) (zw 0)
                   (OP.getr R1 11) a2' a3' a4' a5' a6' a7' (zw F) (zw dlc) (zw (zlength inb)) (zw dlen)
                   (zw ZcC2LoopA1.C2MAXZ) (zw level) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F)
                   (zw (dlc / 2 ^ 3 + 2147450880)) t3' t4' t5' t6' RFR1
                   (KEEP1 1%bv eq_refl) (KEEP1 2%bv eq_refl) (KEEP1 3%bv eq_refl) (KEEP1 4%bv eq_refl) (KEEP1 5%bv eq_refl)
                   (KEEP1 6%bv eq_refl) (KEEP1 7%bv eq_refl) (KEEP1 8%bv eq_refl) (KEEP1 9%bv eq_refl)
                   (KEEP1 10%bv eq_refl) eq_refl (KEEP1 12%bv eq_refl) (KEEP1 13%bv eq_refl) (KEEP1 14%bv eq_refl)
                   (KEEP1 15%bv eq_refl) (KEEP1 16%bv eq_refl) (KEEP1 17%bv eq_refl) (KEEP1 18%bv eq_refl)
                   (KEEP1 19%bv eq_refl) (KEEP1 20%bv eq_refl) (KEEP1 21%bv eq_refl) G22 (KEEP1 23%bv eq_refl)
                   (KEEP1 24%bv eq_refl) (KEEP1 25%bv eq_refl) (KEEP1 26%bv eq_refl) (KEEP1 27%bv eq_refl)
                   (KEEP1 28%bv eq_refl) (KEEP1 29%bv eq_refl) (KEEP1 30%bv eq_refl) (KEEP1 31%bv eq_refl)).
         
        set (LBk := map to_ablock ((LB ++ LBL) ++ NL ++ []) ++ FKBo 2 F :: FK) in HP2.
        rewrite SB1, !app_nil_r in SREP.
        assert (NLD : forall q, In q (LB ++ LBL) -> forall blk, In blk NL ->
                        In (to_ablock blk) LBk /\ to_ablock blk <> to_ablock q).
        { intros q Hq blk Hb. split.
          - unfold LBk. apply in_or_app. left. apply in_map. apply in_or_app. right. apply in_or_app. left. exact Hb.
          - intros EQ. pose proof (AM.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND. unfold LBk in ND.
            rewrite (map_app to_ablock (LB ++ LBL) (NL ++ [])), <- app_assoc in ND.
            apply (ZcMainKitA.nodup_app_disj _ _ (to_ablock q) ND); [apply in_map; exact Hq|].
            rewrite <- EQ. apply in_or_app. left. apply in_map. apply in_or_app. left. exact Hb. }
        destruct HBS as (ps & As & ks & INs & Hs1 & Hs2).
        destruct HBD as (pd & Ad & kd & INd & Hd1 & Hd2).
        assert (INs' : In (AB.mkABlock (AB.ABHeap ps) As ks) LBk).
        { unfold LBk. apply in_or_app. left. apply (in_map to_ablock ((LB ++ LBL) ++ NL ++ []) (ps, As, ks)).
          apply in_or_app. left. apply in_or_app. left. exact INs. }
        assert (INd' : In (AB.mkABlock (AB.ABHeap pd) Ad kd) LBk).
        { unfold LBk. apply in_or_app. left. apply (in_map to_ablock ((LB ++ LBL) ++ NL ++ []) (pd, Ad, kd)).
          apply in_or_app. left. apply in_or_app. left. exact INd. }
        pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HP2 INs') as (Bs1 & _ & Bs3).
        pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HP2 INd') as (Bd1 & _ & Bd3).
        cbn [AB.ab_addr AB.ab_size] in Bs1, Bs3, Bd1, Bd3.
        assert (LOD : lo + ZcDeflStmtA.DEFL_STACK_A <= FA)
          by (unfold ZcDeflStmtA.DEFL_STACK_A; clear - LOSP' Fa1; lia).
        assert (SRCW : forall y, src - 1 <= y < src + zlength inb -> ~ in_franges (ZcC2LoopA3.WL dst dlen L NL F FA) y).
        { intros y Hy Hin.
          destruct (hblk_outA AI L RNGS (psa_m sS) LBk m' ps As ks NL F FA lo y HP2 INs'
                      (NLD _ (in_or_app _ _ _ (or_introl INs))) (HHB _ _ _ _ _ _ _ _ HP2 INs') FIN1 FIN2 DAF ATL LOD
                      ltac:(clear - Hy Hs1 Hs2; lia)) as (O1 & O2 & O3).
          unfold ZcC2LoopA3.WL, ZcC2LoopA3.WLk in Hin.
          repeat (rewrite ZcC2TopA0.in_franges_appZ in Hin; cbn [in_franges] in Hin).
          assert (N1 : ~ (F + 32 <= y < F + 32 + 112)) by (intros H; apply O1; left; exact H).
          assert (N2 : ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) y)
            by (intros H; apply O1; right; exact H).
          assert (N3 : ~ (dst <= y < dst + dlen)) by (clear - Hy AP1; lia).
          assert (N4 : ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= y < FA - ZcDeflStmtA.DEFL_STACK_A + ZcDeflStmtA.DEFL_STACK_A))
            by (intros H; apply O3; clear - H; lia).
          clear - Hin N1 N2 N3 N4 O2. tauto. }
        assert (DSTW : forall y, dst - 1 <= y < dst + dlen ->
                         ~ in_franges ((F + 32, 112) :: map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) y
                         /\ ~ in_franges (FrameA.fake_out L) y /\ ~ (src - 1 <= y < src + zlength inb)).
        { intros y Hy.
          destruct (hblk_outA AI L RNGS (psa_m sS) LBk m' pd Ad kd NL F FA lo y HP2 INd'
                      (NLD _ (in_or_app _ _ _ (or_introl INd))) (HHB _ _ _ _ _ _ _ _ HP2 INd') FIN1 FIN2 DAF ATL LOD
                      ltac:(clear - Hy Hd1 Hd2; lia)) as (O1 & O2 & _).
          split; [exact O1|]. split; [exact O2|]. clear - Hy AP1; lia. }
        assert (SLS1 : forall mc, AHEAPa L RNGS (psa_m sS) LBk mc -> 0 < zlength inb ->
                         ZdStmtA.slice_okA RNGS mc src (zlength inb)).
        { intros mc HPm Hn P n H1 H2 H3.
          exact (BlkFactsKA.blk_factsK AI L RNGS (psa_m sS) LBk mc ps As ks P n HPm INs' ltac:(clear - H1 Hs1; lia)
                   ltac:(clear - H2 Hs2; lia) H3). }
        assert (SLD1 : forall mc, AHEAPa L RNGS (psa_m sS) LBk mc -> 0 < dlen -> ZdStmtA.slice_okA RNGS mc dst dlen).
        { intros mc HPm Hn P n H1 H2 H3.
          exact (BlkFactsKA.blk_factsK AI L RNGS (psa_m sS) LBk mc pd Ad kd P n HPm INd' ltac:(clear - H1 Hd1; lia)
                   ltac:(clear - H2 Hd2; lia) H3). }
        

        assert (FAKE1 : AF.afake_rng L RNGS /\ amem_rng (AB.al_fake L) AF.FAKESZ /\ AB.al_fake L mod 8 = 0).
        { split; [| exact (conj DAF DA8)].
          pose proof (AM.AI_zone AI _ _ _ _ _ AH) as (DT & _).
          exact (ZcC2KeepA.afake_rng_fpk L RNG RNGS FPL DAK DT (conj RF1 (conj RF2 RF3))). }
        assert (RNG1 : rng RNGS lo (AB.al_top L - lo) /\ rng RNGS (shadow_of lo) (shadow_of (AB.al_top L) - shadow_of lo)
                       /\ rng RNGS AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
                       /\ rng RNGS (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo)).
        { exact (ZcC2KeepA.rng4_fpk L RNG RNGS lo (AB.al_top L) FPL ltac:(clear - ATL; lia)
                   (conj RLO (conj RLS (conj RIM RIS)))). }
         
        pose proof (HHB _ _ _ _ _ _ _ _ HP2 INs') as HHs.
        pose proof (HHB _ _ _ _ _ _ _ _ HP2 INd') as HHd.
        assert (KM1 : forall x : word, AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP (bv_unsigned x) ->
                        ~ (dlc <= bv_unsigned x < dlc + 8) -> ~ ZcHkStmtA.d2zX (F + 32) (bv_unsigned x) ->
                        ~ in_franges [(F + 32, 12); (F + 32 + 24, 12)] (bv_unsigned x) -> M1 x = m x).
        { intros x HC N1 N2 N3. rewrite (AG1 x N3).
          assert (HC2 : AM.aclient_addr (AM.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA
                          (bv_unsigned x)).
          { eapply ZcMainKitA.aclient_addr_mono; [| exact (ZcC2KeepA.aclient_addr_sp _ _ SP FA _ ltac:(clear - Fa1; lia) HC)].
            intros b Hb. rewrite ?app_nil_r. apply in_app_or in Hb. apply in_or_app.
            destruct Hb as [Hb|Hb]; [left; exact Hb| right; right; exact Hb]. }
          rewrite <- (zw_u x). transitivity (M (zw (bv_unsigned x))).
          - exact (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) HC2 N2)).
          - exact (ZcC2KeepA.c2_keep_tK AI L RNG (psa_m s) _ m M SP FA lo dlc (bv_unsigned x) 65472 AH DAF AGM' FKK SZ
                     ltac:(clear; lia) SZ1 ATL
                     LOSP' ltac:(clear - SPT Ly3; lia) ltac:(clear - Fa1; lia) Fa2 (OP.u64_range x) HC N1). }
        assert (INB1 : Mem.bytes_at psegsAUS M1 src (Stdio.to_bytes inb)).
        { apply (ZcMainKitA.bytes_at_pwA m M1 src _ INB). intros x Hx.
          assert (LZ : Z.of_nat (length (Stdio.to_bytes inb)) = zlength inb)
            by (unfold Stdio.to_bytes, zlength; rewrite length_map; reflexivity).
          rewrite LZ in Hx.
          apply KM1.
          - exact (ZcMainKitA.aclient_addr_mono _ _ _ _ _ (ZcMainKitA.lbk_sub LB LBL FK) (CSRC (bv_unsigned x) ltac:(clear - Hx; lia))).
          - clear - Hx AP3. lia.
          - unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. clear - Hx HHs Hs1 Hs2 FIN1 FIN2 EPB2 SRCI. lia.
          - cbn [in_franges]. clear - Hx HHs Hs1 Hs2 FIN1 FIN2. lia. }
        assert (FM1 : forall x : word, F <= bv_unsigned x < F + 256 -> M1 x <> None)
          by (intros x Hx; apply GR1; apply FM'; exact Hx).
        assert (STW1 : ShadowWrA.stk_shw psegsAUS M1 FA ZcDeflStmtA.DEFL_STACK_A).
        { unfold ShadowWrA.stk_shw, ShadowWrA.shw in SW |- *.
          assert (EN1 : Z.of_nat (nshz (FA - ZcDeflStmtA.DEFL_STACK_A) ZcDeflStmtA.DEFL_STACK_A) = 5632).
          { unfold nshz, ZcDeflStmtA.DEFL_STACK_A. rewrite !Z.shiftr_div_pow2 by (clear - Fa1 LOSP' HHI'; lia).
            change (2 ^ 3) with 8. clear - Fa2 Fa1 LOSP' HHI'. Z.div_mod_to_equations. lia. }
          assert (EN0 : Z.of_nat (nshz (SP - 65472) 65472) = 8184).
          { unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear - LOSP' HHI'; lia).
            change (2 ^ 3) with 8. clear - SP16 LOSP' HHI'. Z.div_mod_to_equations. lia. }
          rewrite EN1. rewrite EN0 in SW.
          assert (W0 : Mem.wr_at psegsAUS m (shadow_of (FA - ZcDeflStmtA.DEFL_STACK_A)) 5632).
          { apply (ZcMainKitA.wr_at_subA m _ _ _ _ SW);
              unfold shadow_of, SHB, ZcDeflStmtA.DEFL_STACK_A, CompressClientStmtAU.ZC_STACK_A;
              rewrite !Z.shiftr_div_pow2 by (clear - Fa1 LOSP' HHI'; lia); change (2 ^ 3) with 8;
              clear - Fa1 Fa2 LOSP' HHI' SP16; Z.div_mod_to_equations; lia. }
          assert (W1 : Mem.wr_at psegsAUS M (shadow_of (FA - ZcDeflStmtA.DEFL_STACK_A)) 5632)
            by exact (wr_at_transport psegsAUS m M _ _ W0 (ShadowKitA.wmono_grow psegsAUS m M G1)).
          assert (IH : AddrAUS.img_hi < 2147450880) by (vm_compute; reflexivity).
          assert (W2' : Mem.wr_at psegsAUS m' (shadow_of (FA - ZcDeflStmtA.DEFL_STACK_A)) 5632).
          { apply (ZcMainKitA.wr_at_pw M m' _ _ W1). intros x Hx WV. rewrite <- (zw_u x). rewrite <- (zw_u x) in WV.
            assert (XB : ATOP <= 8 * (bv_unsigned x - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF) < 2 ^ 47
                         /\ 2147450880 <= bv_unsigned x < 17594333495296).
            { unfold shadow_of, SHB, ZcDeflStmtA.DEFL_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF
                in Hx |- *.
              rewrite Z.shiftr_div_pow2 in Hx by (clear - Fa1 LOSP' HHI'; lia). change (2 ^ 3) with 8 in Hx.
              clear - Hx Fa1 Fa2 LOSP' HHI' ATL SPT Ly3 ALo AHi. Z.div_mod_to_equations. lia. }
            refine (proj2 (KP2 (bv_unsigned x) (OP.u64_range x) _ _) WV).
            - right. right. right. exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF)).
              split; [left; clear - XB; lia| symmetry; apply AM.shad_unshad].
            - unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. pose proof DAF as DAF'.
              unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF', FIN2.
              clear - XB DAF' FIN1 FIN2 EPB2 IH. lia. }
          exact (wr_at_transport psegsAUS m' M1 _ _ W2' (ShadowKitA.wmono_grow psegsAUS m' M1 GR1)). }
         
        assert (IH0 : AddrAUS.img_hi < 2147450880) by (vm_compute; reflexivity).
        assert (WM1 : wmono psegsAUS m' M1) by exact (ShadowKitA.wmono_grow psegsAUS m' M1 GR1).
        pose proof (A_zallocA.agree_out_munch _ _ _ AG1) as MU1.
        assert (OLDC : exists ni ai no ao : word,
                   rw_cells psegsAUS m' (F + 32 + AddrAUS.o_z_stream__next_in) [C8 ni]
                   /\ rw_cells psegsAUS m' (F + 32 + AddrAUS.o_z_stream__avail_in) [C4 ai]
                   /\ rw_cells psegsAUS m' (F + 32 + AddrAUS.o_z_stream__next_out) [C8 no]
                   /\ rw_cells psegsAUS m' (F + 32 + AddrAUS.o_z_stream__avail_out) [C4 ao]).
        { pose proof (SREP (fun _ => None)) as (ds' & _ & (S0 & p0 & gh0 & SA) & _).
          pose proof SA as (ZS & _).
          destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & _) & _).
          exists ni, ai, no, ao. exact (conj D1 (conj D2 (conj D3 D4))). }
        destruct OLDC as (ni0 & ai0 & no0 & ao0 & O1 & O2 & O3 & O4).
        assert (CUR1 : ZdDeflRepA.zs_cursorsA M1 (F + 32) src 0 dst 0).
        { unfold ZdDeflRepA.zs_cursorsA. split; [| split; [| split]].
          - change (F + 32 + AddrAUS.o_z_stream__next_in) with (F + 32 + 0) in O1 |- *. rewrite Z.add_0_r in O1 |- *.
            exact (ZdDeflRepA.rw8_of_cellA m' M1 _ src _ O1 WM1 CNI).
          - change (F + 32 + AddrAUS.o_z_stream__avail_in) with (F + 32 + 8) in O2 |- *.
            exact (ZdDeflRepA.rw4_of_cellA m' M1 _ 0 _ O2 WM1 CAI).
          - change (F + 32 + AddrAUS.o_z_stream__next_out) with (F + 32 + 24) in O3 |- *.
            exact (ZdDeflRepA.rw8_of_cellA m' M1 _ dst _ O3 WM1 CNO).
          - change (F + 32 + AddrAUS.o_z_stream__avail_out) with (F + 32 + 32) in O4 |- *.
            exact (ZdDeflRepA.rw4_of_cellA m' M1 _ 0 _ O4 WM1 CAO). }
        assert (SR1 : ZdRepA.srep_defA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC)
                        (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) M1 (LibRepA.bmapA nb NL) (fun _ => None) (F + 32)
                        (zr_strm (zret_of_cs (ds_strm SOK) Z_OK)) SOK).
        { apply (ZcC2CurA.srep_cursA _ _ _ m' M1 _ _ _ _ _ _ src 0 dst 0 (SREP (fun _ => None)) MU1 WM1).
          -  
            repeat constructor; unfold ZcC2CurA.curz; cbn [fst snd]; first [ (clear; lia) | idtac "FB23-L1048"; lia ].
          - unfold amem_rng in *. clear - DAF FIN1 FIN2. lia.
          - exact CUR1. }
        assert (DST1 : rw_cells psegsAUS M1 dst [CB (Z.to_nat dlen) junk]).
        { apply (ZcC2KeepA.rw_cells_keep_pw m M1); [clear - DSTI; lia| cbn; clear - DL DST47; lia| | exact DSTC].
          intros x Hx. cbn [Lib.Cells.cells_size csize] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia.
          apply KM1.
          - exact (ZcMainKitA.aclient_addr_mono _ _ _ _ _ (ZcMainKitA.lbk_sub LB LBL FK) (CDST (bv_unsigned x) ltac:(clear - Hx; lia))).
          - clear - Hx AP2. lia.
          - unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. clear - Hx HHd Hd1 Hd2 FIN1 FIN2 EPB2 DSTI. lia.
          - cbn [in_franges]. clear - Hx HHd Hd1 Hd2 FIN1 FIN2. lia. }
        assert (DSP : rw_cells psegsAUS M1 dst ([CB 0 []] ++ [CB (Z.to_nat dlen) junk])).
        { apply (ZcC2KeepA.rw_cells_recastA M1 dst [CB (Z.to_nat dlen) junk]); [exact DST1| |reflexivity].
          destruct DST1 as [[W _] _]. exact (conj eq_refl (conj (proj1 W) I)). }
        apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS M1 dst _ _)) in DSP. destruct DSP as [DS0 DS1].
        assert (MI1' : Mem.mem_inv psegsAUS M1).
        { apply (IbRt6a.mem_inv_agree _ m' M1 AG1); [| exact MI2].
          intros y Hy. apply FM'. cbn [in_franges] in Hy. clear - Hy. lia. }
        assert (RT1' : RtCellsA.rt_cellsA M1).
        { apply (IbRt6a.rt_cellsA_agree _ m' M1 AG1); [| exact RT2].
          intros z Hz Hin. cbn [in_franges] in Hin. clear - Hz Hin FB. lia. }
        assert (ST1 : stk psegsAUS M1 lo FA).
        { apply (ZcC2KeepA.stk_keep_pw m' M1 lo FA ST2); [clear - HHI' IH0; lia|].
          intros y Hy. apply AG1. cbn [in_franges]. clear - Hy FB ATL. lia. }
        assert (SZ1' : stk_shz0 psegsAUS M1 FA ZcDeflStmtA.DEFL_STACK_A).
        { unfold stk_shz0, ZcDeflStmtA.DEFL_STACK_A. unfold stk_shz0, CompressClientStmtAU.ZC_STACK_A in SZ.
          unfold stk_shz0, A_d2wStmt.D2W_STACK_A in SZ2.
          pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF'. unfold AF.FAKESZ in FIN2.
          assert (SA : shz0 Segs6a.s6a_segs m (FA - 45056) 36864).
          { eapply (ZcC2EntA4.zc_shz0_mid m (SP - 65472) 65472); [exact SZ | | | | | | reflexivity | |];
              clear - Fa1 Fa2 SP16 LOSP' HHI'; Z.div_mod_to_equations; lia. }
          assert (SA1 : shz0 Segs6a.s6a_segs M1 (FA - 45056) 36864).
          { apply (ZcC2KeepA.shz0_keep_pw m M1 (FA - 45056) 36864); [| | | exact SA].
            - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by (clear - Fa1 LOSP' HHI'; lia). change (2 ^ 3) with 8.
              clear - Fa1 LOSP' HHI'. Z.div_mod_to_equations. lia.
            - unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by (clear - Fa1 LOSP' HHI'; lia).
              change (2 ^ 3) with 8. clear - Fa1 Fa2 LOSP' HHI' SPT Ly3. Z.div_mod_to_equations. lia.
            - intros x Hx.
              assert (XB : ATOP <= 8 * (bv_unsigned x - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF) < 2 ^ 47
                           /\ 2147450880 <= bv_unsigned x < 17594333495296).
              { unfold nshz, shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in Hx |- *.
                rewrite !Z.shiftr_div_pow2 in Hx by (clear - Fa1 LOSP' HHI'; lia). change (2 ^ 3) with 8 in Hx.
                clear - Hx Fa1 Fa2 LOSP' HHI' ATL SPT Ly3 ALo AHi. Z.div_mod_to_equations. lia. }
              apply KM1.
              + right. right. right. exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF)).
                split; [left; clear - XB; lia| symmetry; apply AM.shad_unshad].
              + clear - XB DAM. unfold amem_rng, SHB, HIGHMEM_LO in DAM. lia.
              + unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. clear - XB DAF' FIN1 FIN2 EPB2 IH0. lia.
              + cbn [in_franges]. clear - XB DAF' FIN1 FIN2. lia. }
          assert (SB1' : shz0 Segs6a.s6a_segs M1 (FA - 8192) 8192).
          { eapply (ShadowE1.shz0_agree Segs6a.s6a_segs _ m' M1); [exact AG1| | exact SZ2].
            intros x Hx Hin. cbn [in_franges] in Hin.
            unfold nshz, shadow_of, SHB in Hx. rewrite !Z.shiftr_div_pow2 in Hx by (clear - Fa1 LOSP' HHI'; lia).
            change (2 ^ 3) with 8 in Hx. clear - Hx Hin DAF' FIN1 FIN2 Fa1 Fa2 LOSP' HHI' SPT Ly3.
            Z.div_mod_to_equations. lia. }
          replace 45056 with (36864 + 8192) by reflexivity.
          apply (ShadowKitA.shz0_app psegsAUS M1 (FA - (36864 + 8192)) 36864 8192);
            [clear - Fa1 LOSP' HHI'; lia| lia| lia| clear - Fa2; Z.div_mod_to_equations; lia
            | clear - Fa2; Z.div_mod_to_equations; lia| clear - Fa1 SPT Ly3; lia| exact SA1|].
          replace (FA - (36864 + 8192) + 36864) with (FA - 8192) by lia. exact SB1'. }
        assert (HP1 : AHEAPa L RNGS (psa_m sS) LBk M1).
        { apply (AM.AI_frame AI L RNGS (psa_m sS) LBk m' M1 _ HP2 MU1 WM1).
          apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst snd]; right; left;
            exists (FKBo 2 F); (split; [unfold LBk; apply in_or_app; right; left; reflexivity|]);
            cbn [AB.ab_addr AB.ab_size]; change (AF.fk_fsize 2) with 256; clear - F0; lia. }
        assert (ISO1 : ZcC2KeepA.img_sh_out [(F + 32, 12); (F + 32 + 24, 12)]).
        { intros z Hz Hin. cbn [in_franges] in Hin. pose proof DAF as DAF'.
          unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF'. unfold AF.FAKESZ in FIN2.
          unfold shadow_of, SHB in Hz. rewrite Z.shiftr_div_pow2 in Hz by (vm_compute; discriminate).
          change (2 ^ 3) with 8 in Hz. clear - Hz Hin DAF' FIN1 FIN2 IH0. Z.div_mod_to_equations. lia. }
        assert (DC1' : DeflPremA.dcfg_okA M1).
        { pose proof DC2 as (_ & DCS). split; [exact (AM.AI_relro AI _ _ _ _ _ HP1)|].
          eapply (ZcC2KeepA.img_shz0_agree _ m' M1); [exact AG1| exact ISO1| vm_compute; discriminate| reflexivity
                                                     | vm_compute; discriminate| exact DCS]. }
        assert (MM0 : ZcC2LoopA3.c2_memA AI src dst dlen L RNGS (psa_m sS) LBk NL (LibRepA.bmapA nb NL) F FA lo M1 x0 0 0
                        M1).
        { unfold ZcC2LoopA3.c2_memA, x0. cbn [c2_s c2_z c2_in_pos c2_avail_in c2_avail_out c2_out_rev].
          refine (conj SR1 (conj GZ0 (conj _ (conj _ (conj _ (conj MI1' (conj RT1' (conj ST1 (conj SZ1' (conj HP1
                    (conj (ZcC2KeepA.trees_tab_agreeA _ m' M1 AG1 ISO1 TT2) (conj DC1'
                    (conj (ZcC2KeepA.ck_tabs_agreeA _ m' M1 AG1 ISO1 CK2) (conj (agree_out_refl _ _)
                    (conj (ZcC2LoopA3.fk_of_agree _ _ _ _ (agree_out_refl _ _)) (fun y H => H)))))))))))))))).
          - unfold ZcC2LoopA3.LU.c2_out. cbn [c2_in_pos c2_out_rev List.rev_append].
            replace (zlength (@nil Z)) with 0 by reflexivity. rewrite !Z.add_0_r. exact CUR1.
          - unfold ZcC2LoopA3.LU.c2_out. cbn [c2_out_rev List.rev_append]. exact DS0.
          - exists junk. unfold ZcC2LoopA3.LU.c2_out. cbn [c2_out_rev List.rev_append].
            replace (zlength (@nil Z)) with 0 by reflexivity. rewrite Z.sub_0_r. exact DS1. }
         
        

        assert (LBA1 : forall b, In b LBk -> AB.ablk (AB.ab_addr b) (AB.ab_addr b + AB.ab_size b)).
        { intros b Hb. destruct b as [[p | c] A n].
          - pose proof (AM.AI_block AI _ _ _ _ _ p A n HP1 Hb) as (_ & (AB1 & _) & _). exact AB1.
          - pose proof (FFA _ _ _ _ _ c A n HP1 Hb) as (_ & _ & _ & _ & _ & _ & _ & FF1 & FF2).
            cbn [AB.ab_addr AB.ab_size]. eapply AB.ablk_sub; [exact DAK | lia | lia]. }
        assert (SBk : exists p A n, In (AB.mkABlock (AB.ABHeap p) A n) LBk /\ A <= src - 1 /\ src + zlength inb <= A + n)
          by (exists ps, As, ks; exact (conj INs' (conj Hs1 Hs2))).
        assert (DBk : exists p A n, In (AB.mkABlock (AB.ABHeap p) A n) LBk /\ A <= dst - 1 /\ dst + dlen <= A + n)
          by (exists pd, Ad, kd; exact (conj INd' (conj Hd1 Hd2))).
        assert (SLZ1 : ZdStmtA.slice_okA RNGS M1 (F + 32) 112).
        { assert (KS : forall x, F <= x < F + 256 ->
                    M1 (Mem.wa (shadow_of x)) = M (Mem.wa (shadow_of x))
                    /\ (wview psegsAUS M (Mem.wa (shadow_of x)) <> None -> wview psegsAUS M1 (Mem.wa (shadow_of x)) <> None)).
          { intros x Hx.
            assert (XB : SHB <= shadow_of x < HIGHMEM_LO).
            { pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO, shadow_of in *.
              rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - Hx DAF' FIN1 FIN2. unfold SHB.
              Z.div_mod_to_equations. lia. }
            assert (US : bv_unsigned (Mem.wa (shadow_of x)) = shadow_of x).
            { change (Mem.wa (shadow_of x)) with (zw (shadow_of x)). apply u_zw_small. unfold SHB, HIGHMEM_LO in XB. lia. }
            destruct (KP2 (shadow_of x) ltac:(unfold SHB, HIGHMEM_LO in XB; lia)) as [K1 K2].
            - right. right. right. exists x. split.
              + right. right. do 3 eexists. split; [apply in_or_app; right; left; reflexivity|].
                rewrite ZcC2TopA1.fk_fsize2. lia.
              + unfold shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, SHB,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF. lia.
            - unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. pose proof DAF as DAF'.
              unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF', FIN2, XB.
              clear - XB DAF' FIN1 FIN2 EPB2 IH0. lia.
            - split.
              + rewrite (AG1 (Mem.wa (shadow_of x))); [exact K1|]. rewrite US. cbn [in_franges]. pose proof DAF as DAF'.
                unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF', FIN2, XB. clear - XB DAF' FIN1 FIN2. lia.
              + intros WV. apply WM1. exact (K2 WV). }
          destruct (ZcDeflA1K.frame_shadow_keepZ M M1 F 256 (F + 32) 112 SZS SWF
                      ltac:(clear - F64; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                      ltac:(clear - FIN1 FIN2 DAF; unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in *; lia) KS)
            as (SZM & SWM).
          apply (ZcDeflA1K.slice_of_frameZ RNGS M1 F 256 (F + 32) 112 SZM SWM).
          - exact F64.
          - reflexivity.
          - lia.
          - lia.
          - lia.
          - lia.
          - clear - DAF FIN1 FIN2. unfold amem_rng, AF.FAKESZ in *. lia.
          -  
            apply (ZcC2KeepA.rng_fpk_ablk L RNG RNGS _ _ FPL);
              [eapply AB.ablk_sub; [exact DAK| clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia
                                  | clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia]|].
            apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia.
          -  
            apply (ZcC2KeepA.rng_fpk_fake L RNG RNGS _ _ FPL);
              [clear - FIN1 FIN2 F64 DA8; unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, AF.FAKESZ in *;
               rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
              |clear - FIN1 FIN2 F64 DA8; unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, AF.FAKESZ in *;
               rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia|].
            apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8;
              unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, AF.FAKESZ in *;
              rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
        refine (ZcC2LoopA3.c2_loopA AI DEF HHB inb src dst dlen dlc L RNGS (psa_m sS) LBk NL (LibRepA.bmapA nb NL) F FA SP lo
                  level gp tp M1 _ _ _ _ _ INBB _ SRCW DSTW SLS1 SLD1 LBA1 SBk DBk SLZ1 FAKE1 RNG1 (conj INB1 (conj STW1 FM1))
                  (Z.to_nat (dlen + zlength inb + 2)) (LibInvD.def_blks SOK) IMP x0 M1 FR' fc'
                  (zw ZcC2EntA3.pcz_c2di_ret) t0' t1' t2' (zw 0) (OP.getr R1 11) a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                  _ C0 _ _ MM0 FRM' TP _).
        + intros b blk H. exact (LibRepAP.bmapA_In _ _ _ _ H).
        + intros blk H. exact (proj1 (NLD _ (in_or_app _ _ _ (or_introl INs)) blk H)).
        + unfold LBk. apply in_or_app. right. left. reflexivity.
        + exact (conj F0 (conj F64 (conj (proj1 FB) (conj (proj2 FB) (conj FIN1 FIN2))))).
        + unfold HIGHMEM_LO. clear - ATL HHI' LOD Fa1 Fa2 SPT Ly3. repeat split; lia.
        + clear - INL SRC0 SRCI Hs2 Bs3 ATL DL DST0 DSTI Hd2 Bd3. repeat split; lia.
        + unfold ZcC2LoopA3.LU.c2M, x0. cbn [c2_avail_in c2_sourceLen c2_avail_out c2_left]. clear - DL ZIN.
          cbv beta delta [ZIface.zlength Prelim.zlength] in *. rewrite Z2Nat.id by lia. lia.
        + unfold x0, SOK, ZLogCompress.sOK. cbn [c2_s]. apply ZcHwlU.HWL_LM.
        + unfold ZcC2LoopA3.c2_bookA, ZcC2LoopA3.LU.c2_out, x0.
          cbn [c2_in_pos c2_avail_in c2_sourceLen c2_avail_out c2_left c2_out_rev List.rev_append]. clear - DL ZIN.
          replace (zlength (@nil Z)) with 0 by reflexivity. cbv beta delta [ZIface.zlength Prelim.zlength] in *.
          repeat split; try lia; try (left; reflexivity); try constructor.
        +  
          Local Strategy opaque [ZLogCompress.sOK Deflate.compress2_loop].
          cbv beta zeta delta [SOK x0 X] in C0, CX, CHK.
          assert (blocks_permuted : Permutation (map fst nb) (LibRepA.def_blksA SOK))
            by (rewrite PERM; symmetry; apply Permutation_rev).
          let ty := type of ERR2 in lazymatch ty with rw_cells _ _ _ [C4 ?v] => pose (returned_errno := v) end.
          exact (CompressClientSuccessAU.c2m_exitA AI RESV FFA FREL marked marked_ci marked_heap DEND L RNG d s LB LBL FK m returned_errno ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fc lo dst dlc src dlen level inb junk AH HCI STK ATL SPT SP16 SZ SW TP RA2 FRM FRE RLO RLS RIM RIS INB INBB INL SRC0 DSTC DL DST0 DLC D8 CSRC CDST CDLC AP1 AP2 AP3 SRCI DSTI DLCI SRC47 DST47 DLC47 DSZ0 DAM DRNG DRDS ps As ks INs Hs1 Hs2 pd Ad kd INd Hd1 Hd2 EDLC DAF DA8 DAK DLC0 F M HA1 F0 F64 ABK FIN1 FIN2 SV C24 SZS FLW SWF FMP CDL SZ1 FKK G1 Fa1 Fa2 AGM' Ly3 AF1 AF2 HHI' LOSP' UFA SB1 SB2 SB3 SB4 RF1 RF2 RF3 C0 CX CHK d1 sS RNGS FPL t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m' nb NL FRM' ED1 TK1 IDB NDB LBR1 HP2 SO2 AEF2 MI2 RT2 ERR2 SH ST2 SZ2 KP2 WR2 TT2 DC2 CK2 RCB RC0 blocks_permuted SREP GZ0 EPB2 FB FRAMEK FM' C24' RS40 R24 ZIN R1 M1 MS1 G22 KEEP1 CNI CAI CNO CAO AG1 GR1 RFR1 NLD INs' INd' Bs1 Bs3 Bd1 Bd3 LOD SRCW DSTW SLS1 SLD1 FAKE1 RNG1 HHs HHd KM1 INB1 FM1 STW1 IH0 WM1 MU1 ni0 ai0 no0 ao0 O1 O2 O3 O4 CUR1 SR1 DST1 DS0 DS1 MI1' RT1' ST1 SZ1' HP1 ISO1 DC1' MM0 LBA1 SBk DBk SLZ1). }
  Qed.

   
  Theorem compress2_proofA : CompressClientStmtAU.compress2_stmtSAE AI RESV.
  Proof. exact (CompressClientWrapAU.compress2_of_z AI RESV compress2z_proofA). Qed.

  Theorem compress_proofA : CompressClientStmtAU.compress_stmtSAE AI RESV.
  Proof. exact (CompressClientWrapAU.compress_of_z AI RESV compress2z_proofA). Qed.
End MainA.
