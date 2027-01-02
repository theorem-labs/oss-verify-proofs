(*              (               ),           , edition r0 over                                                         (round o15's bytes, the twin
                            ), placed by              (via                 ): THE deflateCopy CALL's FILL at the no-patch
   ASan image. A_defcopyA (the patched arm 12's kit) is RED in o15 (a missing library, A_tr_CA) and leaves; this text
   needed only ONE name of it, keep_defA, whose body is word for word arm 12's top's A12_keepA.keep_def12A (          the
   copy keeps gzhead, status, wrap, gzindex). ONLY CHANGE: `A_defcopyA.keep_defA` -> `A12_keepA.keep_def12A` (1x) and
   `A_defcopyA` -> `A12_keepA` in the Require line (1x); base lines 37, 84. A12_keepA's cone holds no deflateCopy
   layer-C text (no cycle). No statement of arm 12's top changes; this text's statements change only in the keep
   predicate's NAME (the same body). Comments that name A_defcopyA are kept as they were. *)
(*         (ASan arm 12's DCOPY, layer C, r0           ): THE BRIDGE. deflateCopy(dest, source) on the dsl ASan image
   implies A_copyCS.copy_call_stmtA at srep_defA / def_blksA / keep_defA with tk = 5, the entry AddrA.f_deflateCopy,
   the stack DC_STACK_C and the free traces [TRS_DC], given        's machine pieces (A_dcStmt) as Section hypotheses:
   - the source opened (A_dcOpenC.src_openC: its twin, cells and where its runs lie);
   - the model's run (its log split at the state's event, the sizes read off the twin);
   - the machine: A_dcStmt.adcA_enter to the state's zalloc, the invariant set up (A_dcMidC.inv_startC), then
     A_dcAfterSC.after_sC.             's ZdInitTopA2 shape.
   zlib 1.4 (                 , rewritten):
   - THE MODEL IS Api14.deflateCopy14_m (was DeflateApi2.deflateCopy_m); its run is A_dcRun14A.dcopy14_run;
   - TRS_DC is the five zfree calls of deflateCopy's own failure path, [AFREE_PC; r] for r in A_dcKit2C.dc_frasC
     (1.3.1: deflateEnd's five);
   - the entry piece writes only the frame (1.3.1 copied the z_stream to dest there), so the invariant starts from
     the frame's stores alone and dest's 112 bytes travel unchanged;
   - the Section also holds the copy's three rows: DEQ_DC14, RDI_DC14, PH_DEQ (A_dcRepA's row definitions:
     ZdCopyClosedU's rows word for word, with the PH premise and DREL_dcpy14's seven ranges). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate Api14.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_zallocA A_u32 A_copyCS A12_keepA ShadowKitA A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdEndA2 ZdHeapKitA ZdKillA1 A_drkStmt A_dcStmt A_dcMidC A_dcKitA A_dcOpenC A_dcBlit2A A_dcRun14A A_dcKit2C A_dcCtxC A_dcStageC A_dcAfterSC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zd Require Import A_dcCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_dcKitC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import LiaTuning.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
#[local] Abbreviation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).
Local Notation wz z := (Z_to_bv 64 z).

(** deflateCopy's unwinder traces at 1.4: its failure path's five zfree calls (the four buffers and the copy) *)
Definition TRS_DC : list (list Z) :=
  map (fun r => [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; r]) A_dcKit2C.dc_frasC.

(** a fact out of lia's sight (a disjunction lia would split) *)
Local Ltac hd H := let T := type of H in change (id T) in H.

Section Top.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  Hypothesis ENH : A_dcStmt.adcA_enter.
  Hypothesis OKH : A_dcStmt.adcA_ok.
  Hypothesis DEQ_DC14 : A_dcRepA.DEQ_DC14_rowA.
  Hypothesis RDI_DC14 : A_dcRepA.RDI_DC14_rowA.
  Hypothesis PH_DEQ : A_dcRepA.PH_DEQ_rowA.
  Hypothesis FHH : A_dcStmt.adcA_fH.
  Hypothesis FPH : A_dcStmt.adcA_fP.
  Hypothesis FWH : A_dcStmt.adcA_fW.
  Hypothesis FSH : A_dcStmt.adcA_fS.
  Hypothesis FAILH : A_dcStmt.adcA_fail.
  Hypothesis FRETH : A_dcStmt.adcA_fret.
  Hypothesis HH : A_dcStmt.adcA_h.
  Hypothesis PH : A_dcStmt.adcA_p.
  Hypothesis WH : A_dcStmt.adcA_w.
  Hypothesis S0H : A_dcStmt.adcA_s0.
  Hypothesis SSH : A_dcStmt.adcA_sS.

  Theorem deflateCopy_A : A_copyCS.copy_call_stmtA AI RESV ZdRepA.srep_defA LibRepA.def_blksA A12_keepA.keep_def12A
    (fun hk st => Api14.deflateCopy14_m hk st) 5 AddrA.f_deflateCopy A_dcMidC.DC_STACK_C TRS_DC.
  Proof.
    unfold A_copyCS.copy_call_stmtA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
      t6 FR fc lo pv pd z st pdj
      HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ TP RA2 FRM0 U2 U1 TRS SRD PV0 PVB ZDj PD8
      PD0 SHZ PDR PDI PDS PDB PDX FSTK FSTKS FIMG FIMGS FPD FPDS FPV FPVS.
    (* sp as a number *)
    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (spZ := bv_unsigned sp) in *. clearbody spZ. subst sp tp.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI. unfold ATOP_MAX, ATOP_MIN in ALO, AHI.
    pose proof LOS as LOS'. unfold A_dcMidC.DC_STACK_C in LOS'.
    pose proof (proj1 ST) as LO0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    hd PDS.
    pose proof PVB as (kv & IKV & KV1 & KV2).
    (* the source opened *)
    destruct (A_dcOpenC.src_openC LB LBL (d_blocks d) m HA pv z st pd SRD PVB PDX)
      as (dt & S & p & gh & b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10 & b11 & b12 & b13 & b14 & b15 & z0 & z1
          & wsrc & psrc & hsrc & bsrc & DQ & SAt & R4 & LG & SY & RD & SRC & SIV & Est & Ews & Ehs & Elb).
    set (src := dc_src dt p S (ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) in *.
    pose proof SAt as (ZS & PS & S0 & S8 & _ & _ & _ & _ & _ & _ & DSZ & _ & _ & _ & _ & _ & _ & _ & APT & _).
    pose proof DSZ as (DZ1 & DZ2 & DZ3 & DZ4 & DZ5 & DZ6 & DZ7 & DZ8 & _).
    assert (WSR : 512 <= ds_w_size dt <= 2 ^ 15)
      by (rewrite DZ3; split; [change 512 with (2 ^ 9)|]; apply Z.pow_le_mono_r; lia).
    assert (HSR : 256 <= ds_hash_size dt <= 2 ^ 16)
      by (rewrite DZ5; split; [change 256 with (2 ^ 8)|]; apply Z.pow_le_mono_r; lia).
    assert (LBR : 128 <= ds_lit_bufsize dt <= 2 ^ 15)
      by (rewrite DZ8; split; [change 128 with (2 ^ 7)|]; apply Z.pow_le_mono_r; lia).
    clear DZ1 DZ2 DZ3 DZ4 DZ5 DZ6 DZ7 DZ8.
    assert (STOK : A_drkStmt.drk_status_ok (ds_status dt))
      by (rewrite Est; exact (ZdKillA1.drk_status_of_checkA st (proj1 LG))).
    destruct (srcC_elim _ _ _ _ _ _ _ _ _ _ _ _ _ SRC) as (SC & ZV & _).
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV8 & _).
    (* where the source's struct and stream lie *)
    pose proof SIV as SIV0.
    unfold srcC_ivls in SIV. unfold src in SIV. cbn [c_win c_prv c_hd c_pb dc_src] in SIV.
    apply Forall_cons_iff in SIV as [(KS & APS & IHS) SIV]. apply Forall_cons_iff in SIV as [(KV & APV & IHV) _].
    cbn [fst snd] in KS, APS, IHS, KV, APV, IHV.
    destruct KS as (kS & IkS & kS1 & kS2). destruct KV as (kV & IkV & kV1 & kV2). hd APS. hd APV.
    destruct PDB as (bz & IZ & Z1 & Z2).
    assert (INB : forall k, In k (LB ++ LBL) -> In (to_ablock k) (map to_ablock (LB ++ LBL) ++ FK))
      by (intros k Hk; apply in_or_app; left; apply in_map; exact Hk).
    assert (IZL : In bz (LB ++ LBL)) by (apply in_or_app; left; exact IZ).
    destruct (A_dcMidC.blk_rangeC AI L RNG _ _ m kS S 5968 HP (INB _ IkS) kS1 kS2 ltac:(lia) S8 ltac:(reflexivity))
      as (RSS & WSS & ASS & ZSS & ISS & TSS & MSS & SSS).
    destruct (A_dcMidC.blk_rangeC AI L RNG _ _ m kV pv 112 HP (INB _ IkV) kV1 kV2 ltac:(lia) PV8 ltac:(reflexivity))
      as (RSV & WSV & ASV & ZSV & ISV & TSV & MSV & _).
    destruct (A_dcMidC.blk_rangeC AI L RNG _ _ m bz pd 112 HP (INB _ IZL) Z1 Z2 ltac:(lia) PD8 ltac:(reflexivity))
      as (RSD & WSD & ASD & _ & _ & TSD & _ & _).
    change (5968 / 8) with 746 in SSS.
    assert (PVD : pd + 112 <= pv \/ pv + 112 <= pd).
    { apply (A_dcOpenC.apart_ptwC pv 112 pd ltac:(lia)). intros x Hx Rx. apply (proj1 (PDX x Hx)).
      unfold LibRepA.fp_strmA. lia. }
    hd PVD.
    assert (GEO : A_dcStmt.adcA_geo spZ lo pv pd).
    { unfold A_dcStmt.adcA_geo, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
      split; [lia|]. split; [exact SP16|].
      split; [lia|]. split; [lia|]. split; [exact PV0|]. split; [exact PV8|]. split; [exact MSV|].
      split; [left; lia|]. split; [exact ISV|]. split; [lia|]. split; [exact PD8|]. split; [exact PDR|].
      split; [exact PDS|]. split; [exact PDI|]. split; [exact PVD|]. lia. }
    assert (SGS : A_dcStmt.adcA_sgeo spZ lo pv pd S).
    { unfold A_dcStmt.adcA_sgeo, A_dcStmt.DC_SIZE.
      split; [lia|]. split; [exact S8|]. split; [exact MSS|]. split; [left; lia|]. split; [lia|].
      split; [| clear - APS; unfold id in APS; lia].
      destruct APT as (APV0 & _). apply Forall_cons_iff in APV0 as [X _]. cbn [fst snd] in X.
      unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in X. clear - X. lia. }
    assert (NZ14 : forall P, P mod 8 = 0 -> 0 <= P -> Z.of_nat (nshz P 112) = 14)
      by (intros P P8' P0'; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.nshz_val by lia;
          clear - P8'; Z.div_mod_to_equations; lia).
    assert (FP : A_dcStmt.adcA_fp RNG spZ pv pd).
    { unfold A_dcStmt.adcA_fp, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
      split; [exact FIMG|]. split; [eapply rng_sub; [exact FSTK| lia| lia]|].
      split; [exact FPV|]. split; [rewrite <- (NZ14 pv PV8 ltac:(lia)); exact FPVS|].
      split; [exact FPD|]. split; [rewrite <- (NZ14 pd PD8 ltac:(lia)); exact FPDS|].
      exact (conj WSV WSD). }
    (* the premises every stage carries *)
    unfold TRS_DC in TRS. rewrite Forall_map in TRS.
    assert (CTX : A_dcCtxC.dc_ctxC AI RESV L RNG d s LB LBL FK m HA z st dt S p gh src z0 z1 wsrc psrc hsrc bsrc
                    lo spZ pv pd bz kv fc).
    { unfold A_dcCtxC.dc_ctxC.
      exact (conj (conj AN0 (conj AN1 (conj IDS (conj LREL (conj SCH CFG)))))
               (conj (conj RV (conj HCI (conj U2 (conj U1 TRS))))
                  (conj (conj HP (conj DQ (conj SAt (conj R4 (conj LG (conj SY RD))))))
                     (conj (conj SRC (conj SIV0 (conj WSR (conj HSR LBR))))
                        (conj (conj GEO (conj LOA (conj LOH (conj LOS (conj SPT (conj FRM0 (conj FSTK FIMG)))))))
                           (conj (conj IZ (conj Z1 Z2)) (conj IKV (conj KV1 KV2)))))))). }
    (* ===== the model: its run, its log split at the state's event, the twin's sizes ===== *)
    assert (W32 : forall x, 0 <= x < 2^32 -> wrap32 x = x)
      by (intros x Hx; unfold wrap32; change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia;
          apply Z.mod_small; lia).
    unfold zliftD. apply A_zallocA.implMDA_getD. cbv beta.
    rewrite (A_dcRun14A.dcopy14_run G0 st (d_alloc_n d) (d_sched32 d) (d_cfg d) (proj1 LG)).
    cbn [zg_log zg_tick]. rewrite rev_involutive, ZdHeapKitA.di_log_consA.
    rewrite <- Ews, <- Ehs, <- Elb, !W32 by lia.
    apply A_zallocA.implMDA_prefix.
    (* ===== the entry, the checks, on to the state's zalloc ===== *)
    eapply (ENH RNG FR fc spZ lo pv pd S _ m ZA0 ZF0 0 z0 z1 src).
    - exact GEO.
    - exact SGS.
    - exact FP.
    - eapply rng_sub; [exact RSS| lia| lia].
    - eapply rng_sub; [exact SSS| lia| lia].
    - exact ST.
    - exact MI.
    - exact RT.
    - exact ZV.
    - exact ZSV.
    - exact SC.
    - unfold src; cbn [dc_src c_strm]. exact PS.
    - unfold A_dcStmt.adc_status_ok. unfold src; cbn [dc_src c_st]. exact STOK.
    - apply (ShadowKitA.shz0_sub psegs m S 5968); [lia| lia| lia| lia| lia| exact ZSS].
    - cbv [ZRepA.hka_za ZRepA.HKA_FA A_hookStmt.A_FA_ZALLOC]; first [reflexivity | lia].
    - cbv [ZRepA.hka_za ZRepA.HKA_FA A_hookStmt.A_FA_ZALLOC]; first [reflexivity | lia].
    - cbv [ZRepA.hka_zf ZRepA.HKA_FA A_hookStmt.A_FA_ZFREE]; lia.
    - lia.
    - intros m1 j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j88 a4' a5' a6' MU1 WM1 MI1 RT1 ST1 EF1.
      apply evtF_done.
      assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(spZ - 208, spZ)] x).
      { intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in Hx, LOH. split; [lia| exact I]. }
      pose proof (A_u32.shz0_munch psegs _ m m1 pd 112 ltac:(lia) ltac:(unfold amem_rng, SHB in PDR; lia) ltac:(lia)
                    BAND SHZ MU1) as SHZ1.
      assert (FW : Forall (fun iv => (pd <= fst iv /\ snd iv <= pd + 112) \/ (lo <= fst iv /\ snd iv <= spZ))
                     [(spZ - 208, spZ)]).
      { apply Forall_cons; [right; cbn [fst snd]; lia| apply Forall_nil]. }
      pose proof (A_dcMidC.inv_startC AI L RNG s LB LBL FK m m1 spZ lo pd bz _ HP MI1 RT1 ST1 SZ SHZ1 MU1 WM1 FW
                    IZ Z1 Z2 PDR ltac:(lia) LOA LOH LOS ltac:(lia)) as MID.
      assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 (sd_alloc_n d (d_alloc_n d))).
      { rewrite ZdHeapKitA.sd_alloc_n_self0A. apply (ZdHeapKitA.aef_cells_munchI _ m m1 _ AEF MU1 WM1).
        apply A_dcStageC.aef_disj_aboveS.
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst]; clear - LOA LOS' ALO; lia. }
      assert (PDJ1 : rw_cells psegs m1 pd [CB 112 pdj]).
      { eapply rw_cells_transport; [exact ZDj| exact MU1| exact WM1|].
        cbn [disjoint_from cells_size csize]. repeat split; try exact I; clear - PDS LO0 LOS'; unfold id in PDS; lia. }
      exact (A_dcAfterSC.after_sC AI RESV OKH DEQ_DC14 RDI_DC14 PH_DEQ FHH FPH FWH FSH FAILH FRETH HH PH WH S0H SSH
               L RNG RNG d s s LB LBL FK m m1 HA z st dt S p
               gh b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z0 z1 wsrc psrc hsrc bsrc pdj
               j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j88
               ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo spZ pv pd bz kv _ _ _ _ _ _ _ _ _ _ _
               CTX FP MID AEF1 EF1 PDJ1).
  Qed.
End Top.
