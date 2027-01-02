(*              (               ),           , edition r0 over                                                            (round o15's bytes, the twin
                            ), placed by              (via                 ): THE deflateCopy CALL's FILL at the no-patch
   ASan image. A_defcopyA (the patched arm 12's kit) is RED in o15 (a missing library, A_tr_CA) and leaves; this text
   needed only ONE name of it, keep_defA, whose body is word for word arm 12's top's A12_keepA.keep_def12A (          the
   copy keeps gzhead, status, wrap, gzindex). ONLY CHANGE: `A_defcopyA.keep_defA` -> `A12_keepA.keep_def12A` (1x) and
   `A_defcopyA` -> `A12_keepA` in the Require line (1x); base lines 30, 110. A12_keepA's cone holds no deflateCopy
   layer-C text (no cycle). No statement of arm 12's top changes; this text's statements change only in the keep
   predicate's NAME (the same body). Comments that name A_defcopyA are kept as they were. *)
(*         (ASan arm 12's DCOPY, layer C, r0           ): AT THE STATE'S ZALLOC: the hook step (A_dcHookC.hook_midC),
   then denied ->        's A_dcStmt.adcA_s0 (return Z_MEM_ERROR; A_copyCS.copy_postA's None branch, nothing granted),
   granted -> A_dcStmt.adcA_sS, the invariant across its stores (__asan_memcpy's shadow window dropped,
   A_dcMidC.inv_munchC), then A_dcAfterWC.after_wC.             's ZdInitTopA1.after_sA shape.
   zlib 1.4 (                 , rewritten on the 1.4 walks): the 13-slot frame at sp - 208; the hook words come from
   the SOURCE's z_stream; adcA_sS only copies the state (dest->state and NS->strm are set at the end at 1.4);
   adcA_s0 now writes dest->state := NULL, so the denied branch carries that store through the post; dest travels
   as 112 arbitrary bytes; the premises from the entry are A_dcCtxC.dc_ctxC. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_zallocA A_u32 A_copyCS A12_keepA ShadowKitA A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitHookU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdEndWalkU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdEndA2 ZdEndA4 ZdHeapKitA ZdInitLibA A_dcStmt A_dcMidC A_dcKitA A_dcHookC A_dcBlit2A A_dcRun14A A_dcKit2C A_dcCtxC A_dcStageC A_dcAfterWC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zd Require Import A_dcCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_dcKitC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import LiaTuning.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
#[local] Abbreviation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation BITx d := (aef_bit (d_sched32 d) (sched_ext (d_cfg d))).

(** a fact out of lia's sight (a disjunction lia would split) *)
Local Ltac hd H := let T := type of H in change (id T) in H.

Section AfterS.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (replayD (amallocD RESV) afreeD (T:=DslZlib.zt) (H:=DslZlib.zobj)).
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

  Theorem after_sC : forall (L : alayout) (RNG0 RNG1 : footprint) (d : DS) (ps0 ps1 : PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m m1 : mem) (HA : Z -> option Z) (z : zstrm) (ds dt : deflate_state) (S : Z)
      (p : DSLayout.ds_ptrs) (gh : Z)
      (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z0 z1 wsrc psrc hsrc bsrc pdj
         j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j88 : list byte)
      (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo sp pv pd : Z) (bz kv : ablk3) (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    A_dcCtxC.dc_ctxC AI RESV L RNG0 d ps0 LB LBL FK m HA z ds dt S p gh
      (dc_src dt p S (ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) z0 z1 wsrc psrc hsrc bsrc
      lo sp pv pd bz kv fc ->
    A_dcStmt.adcA_fp RNG1 sp pv pd ->
    (* past the checks, at the state's zalloc call *)
    A_dcMidC.midC AI L RNG0 RNG1 ps0 ps1 LB LBL FK [] m m1 sp lo pd ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m1 (sd_alloc_n d (d_alloc_n d)) ->
    A_dcStmt.adcA_frame sp m1 (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32) (CB 8 j40) (CB 8 j48) (CB 8 j56)
      (CB 8 j64) (CB 8 j72) (C8 (wz pv)) (CB 8 j88) (C8 (wz pd))
      ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    rw_cells psegs m1 pd [CB 112 pdj] ->
    implMDA RNG1
      (bindD (RP (ZdInitHookU.zev_of (BITx d (d_alloc_n d)) (d_alloc_n d) 1 5968
                  :: (if BITx d (d_alloc_n d) then []
                      else ZdHeapKitA.di_restA (BITx d) (d_alloc_n d) (ds_w_size dt) (ds_hash_size dt)
                             (ds_lit_bufsize dt))))
             (fun _ => bindD (DslPrimD.modify (fun d0 => sd_alloc_n d0 (if BITx d (d_alloc_n d)
                                                                       then ZdInitModelU.tk1 (d_alloc_n d)
                                                                       else ZdInitModelU.tk5 (d_alloc_n d))))
                             (fun _ => DslPrimD.ret (A_dcRun14A.dc_res14 G0 (BITx d) ds (d_alloc_n d))))
         d)
      ps1
      (A_copyCS.copy_postA AI ZdRepA.srep_defA LibRepA.def_blksA A12_keepA.keep_def12A 5 A_dcMidC.DC_STACK_C
         ra (wz sp) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK HA lo pd z ds m)
      (MS (mkR (wz A_dcStmt.A_DC_RA_S) (wz (sp - 208)) gp (wz RATP_A) y5 y6 y7 s0 (wz SHB) (wz 0) (wz 1) (wz 5968)
               (wz ZA0) y14 y15 y16 y17
               (wz (pv + 72)) (wz (pv + 80)) (wz (shadow_of (pv + 80))) (wz 5968) (wz (shadow_of (pv + 72))) (wz S) s8
               (wz (shadow_of (pv + 64))) s10 (wz (pv + 64)) y28 y29 y30 y31)
          FR (wz A_hookStmt.A_FA_ZALLOC) fc None m1 (seg_rom psegs)).
  Proof.
    intros L RNG0 RNG1 d ps0 ps1 LB LBL FK m m1 HA z ds dt S p gh b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      z0 z1 wsrc psrc hsrc bsrc pdj j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j88
      ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv pd bz kv
      y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31
      CTX FP MID AEF1 EF1 PDJ1.
    pose proof CTX as ((AN0 & AN1 & IDS & LREL & SCH & CFGd) & (RV & HCI & U2 & U1 & TRS)
                       & (HP0 & DQ & SAt & R4 & LG & SY & RD) & (SRC & SIV & WSR & HSR & LBR)
                       & (GEO & LOA & LOH & LOS & SPT & FRM0 & FSTK & FIMG) & (IZ & Z1 & Z2) & (IKV & KV1 & KV2)).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI. unfold ATOP_MAX, ATOP_MIN in ALO, AHI.
    pose proof LOS as LOS'. unfold A_dcMidC.DC_STACK_C in LOS'.
    destruct (ZdInitLibA.tk_valsA (d_alloc_n d) AN0 AN1) as (TK1 & TK2 & TK3 & TK4 & TK5).
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & PD0 & PD8 & PDR & PDS & PDI & PVD & LOI).
    hd PVS. hd PDS. hd PVD.
    set (n := d_alloc_n d) in *.
    set (WS := ds_w_size dt) in *. set (HS := ds_hash_size dt) in *. set (LBS := ds_lit_bufsize dt) in *.
    set (src := dc_src dt p S (ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) in *.
    pose proof SAt as (ZS & PS & S0 & S8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & APT & _).
    pose proof SIV as SIV0.
    unfold srcC_ivls in SIV. unfold src in SIV. cbn [c_win c_prv c_hd c_pb dc_src] in SIV.
    apply Forall_cons_iff in SIV as [(KS & APS & IHS) _]. cbn [fst snd] in KS, APS, IHS.
    destruct KS as (kS & IkS & kS1 & kS2). hd APS.
    (* ===== the state's zalloc: the hook step ===== *)
    unfold A_dcStmt.adcA_frame in EF1.
    match type of EF1 with rw_cells _ _ _ ?FC =>
      pose (CL := [(sp - 208, FC); (pd, [CB 112 pdj])]) end.
    assert (FCL : Forall (A_dcHookC.clC ([] ++ LB ++ LBL) sp m1) CL).
    { unfold CL.
      apply Forall_cons; [split; [exact EF1| right; cbn; lia]|].
      apply Forall_cons; [| apply Forall_nil].
      split; [exact PDJ1|]. left. exists bz.
      split; [apply in_or_app; right; apply in_or_app; left; exact IZ|].
      cbn [fst snd cells_size csize]. lia. }
    change (wz ZA0) with (wz A_hookStmt.A_FA_ZALLOC).
    eapply (A_dcHookC.hook_midC AI RESV n L RNG0 RNG1 d ps0 ps1 LB LBL FK [] m m1) with (CL := CL) (bz := bz).
    - exact MID.
    - exact RV.
    - exact HCI.
    - exact U2.
    - exact U1.
    - exact AEF1.
    - exact SCH.
    - lia.
    - exact CFGd.
    - lia.
    - lia.
    - unfold A_hookStmt.HOOK_HDR_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX. lia.
    - exact FSTK.
    - exact FIMG.
    - exact IZ.
    - exact Z1.
    - exact Z2.
    - exact PD8.
    - lia.
    - exact LOA.
    - exact LOS.
    - exact SPT.
    - exact SP16.
    - exact FCL.
    - (* ===== the state's outcome ===== *)
      intros og ps2 RNG2 m2 u0 u1 u2 a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 BOS LE12 MID2 OBS AEF2 FCL2.
      unfold CL in FCL2.
      apply Forall_cons_iff in FCL2 as [(EF2 & _) FCa]. apply Forall_cons_iff in FCa as [(PDJ2 & _) _].
      cbn [fst snd] in EF2, PDJ2.
      pose proof MID2 as (HP2 & SO2 & LE2 & MI2 & RT2 & ST2 & SZ2 & SHZ2 & KEEP2).
      assert (FP2 : A_dcStmt.adcA_fp RNG2 sp pv pd).
      { unfold A_dcStmt.adcA_fp, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in FP |- *.
        destruct FP as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
        refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
        all: eapply ITreeAU2.rng_fp_le; [exact LE12| eassumption]. }
      assert (USP : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
      rewrite (ret_pc_even A_dcStmt.A_DC_RA_S) by (unfold A_dcStmt.A_DC_RA_S; first [reflexivity | lia]).   (* mod 2 of a literal: reflexivity (         ) *)
      destruct og as [[[p0 A0] body0]|].
      + (* ===== granted: the state's copy, then the window ===== *)
        assert (B0 : BITx d n = false) by (rewrite <- BOS; reflexivity).
        rewrite B0.
        set (NL1 := ZdInitLibA.onlA (Some (p0, A0, body0)) (req_fa 1 5968) ++ []) in *.
        assert (INN : forall b, In b (NL1 ++ LB ++ LBL) -> In (to_ablock b) (map to_ablock (NL1 ++ LB ++ LBL) ++ FK))
          by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
        assert (INS : In (p0, A0, 32 + 1 * 5968) NL1) by (left; reflexivity).
        assert (INO : forall k, In k (LB ++ LBL) -> In k (NL1 ++ LB ++ LBL)) by (intros k Hk; apply in_or_app; right; exact Hk).
        destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (p0, A0, 32 + 1 * 5968) HP2 (INN _ (in_or_app _ _ _ (or_introl INS))))
          as (KS0 & _ & TS0 & MS0 & _).
        unfold ab3_addr, ab3_size in KS0, TS0, MS0. cbn [fst snd] in KS0, TS0, MS0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in KS0.
        (* the new block apart from every old one *)
        assert (NEWAP : forall k P k', In k (LB ++ LBL) -> ab3_addr k <= P -> P + k' <= ab3_addr k + ab3_size k ->
                          P + k' <= A0 \/ A0 + (32 + 1 * 5968) <= P).
        { intros k P k' Ik K1 K2.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
          cbn [NL1 ZdInitLibA.onlA app map] in ND. apply NoDup_cons_iff in ND as [NI _].
          assert (NE : to_ablock (p0, A0, req_fa 1 5968) <> to_ablock k).
          { intros E. apply NI. rewrite E. apply in_or_app; left. apply in_map. exact Ik. }
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                        (INN _ (in_or_app _ _ _ (or_introl INS))) (INN _ (INO _ Ik)) NE) as DJ.
          destruct k as [[pk Ak] nk]. unfold ab3_addr, ab3_size in K1, K2. cbn in DJ, K1, K2. unfold req_fa in DJ. lia. }
        (* the source's struct, the copy: their facts at m2 *)
        destruct (A_dcMidC.blk_rangeC AI L RNG2 _ _ m2 kS S 5968 HP2 (INN _ (INO _ IkS)) kS1 kS2
                    ltac:(lia) S8 ltac:(reflexivity))
          as (RSS & WSS & ASS & ZSS & ISS & TSS & MSS & SSS).
        destruct (A_dcMidC.blk_rangeC AI L RNG2 _ _ m2 (p0, A0, 32 + 1 * 5968) (A0 + 32) 5968 HP2
                    (INN _ (in_or_app _ _ _ (or_introl INS))) ltac:(unfold ab3_addr; cbn; clear; lia)
                    ltac:(unfold ab3_addr, ab3_size; cbn; clear; lia) ltac:(lia)
                    ltac:(clear - MS0; Z.div_mod_to_equations; lia) ltac:(reflexivity))
          as (RNS & WNS & ANS & ZNS & INS' & TNS & MNS & SNS).
        change (5968 / 8) with 746 in SSS, SNS.
        pose proof (NEWAP kS S 5968 IkS kS1 kS2) as NSS. pose proof (NEWAP kv pv 112 (in_or_app _ _ _ (or_introl IKV)) KV1 KV2) as NSV.
        pose proof (NEWAP bz pd 112 (in_or_app _ _ _ (or_introl IZ)) Z1 Z2) as NSD.
        hd NSS. hd NSV. hd NSD.
        assert (SGS : A_dcStmt.adcA_sgeo sp lo pv pd S).
        { unfold A_dcStmt.adcA_sgeo, A_dcStmt.DC_SIZE.
          split; [lia|]. split; [exact S8|]. split; [exact MSS|]. split; [left; lia|]. split; [lia|].
          split; [| clear - APS; unfold id in APS; lia].
          destruct APT as (APV0 & _). apply Forall_cons_iff in APV0 as [X _]. cbn [fst snd] in X.
          unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in X. clear - X. lia. }
        assert (SGN : A_dcStmt.adcA_sgeo sp lo pv pd (A0 + 32)).
        { unfold A_dcStmt.adcA_sgeo, A_dcStmt.DC_SIZE.
          split; [lia|]. split; [clear - MS0; Z.div_mod_to_equations; lia|]. split; [exact MNS|].
          split; [left; lia|]. split; [lia|].
          split; [clear - NSV; unfold id in NSV; lia| clear - NSD; unfold id in NSD; lia]. }
        assert (SFP2 : A_dcStmt.adcA_sfp RNG2 S (A0 + 32)).
        { unfold A_dcStmt.adcA_sfp, A_dcStmt.DC_SIZE. exact (conj RSS (conj SSS (conj RNS (conj SNS (conj WSS WNS))))). }
        (* the source's cells and hook words at m2 *)
        assert (SRC2 : srcC m2 pv S src z0 z1 WS HS LBS wsrc psrc hsrc bsrc).
        { eapply (A_dcMidC.srcC_keep AI (map to_ablock (LB ++ LBL) ++ FK) (LB ++ LBL) sp pd m m2); [exact KEEP2| | exact SRC
                 | lia| lia| lia| exact SIV0].
          intros k Hk. apply in_or_app; left. apply in_map. exact Hk. }
        destruct (srcC_elim _ _ _ _ _ _ _ _ _ _ _ _ _ SRC2) as (SC2 & _).
        destruct (A_dcStageC.stage_factsC AI RESV L RNG0 RNG2 RNG2 d ps0 ps2 LB LBL FK m m2 HA z ds dt S p gh src z0 z1
                    wsrc psrc hsrc bsrc lo sp pv pd bz kv fc _ p0 A0 CTX MID2 INS SGN FP2 SFP2 (ITreeAU2.fp_le_refl RNG2))
          as (_ & _ & ZA2 & _ & OP2 & ZSV2 & _).
        destruct OBS as [BODY _].
        apply A_zallocA.implMDA_prefix.
        eapply (SSH RNG2 FR fc sp lo pv pd S (A0 + 32) _ m2 ZA0 0 body0 j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j88 src
                  ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  (wz A_dcStmt.A_DC_RA_S) gp (wz RATP_A) u0 u1 u2 s0 a1 a2 a3 a4 a5 a6 a7 s8 s10 u3 u4 u5 u6).
        * exact GEO.
        * exact SGS.
        * exact SGN.
        * unfold A_dcStmt.DC_SIZE. clear - NSS. unfold id in NSS. lia.
        * exact FP2.
        * exact SFP2.
        * exact ST2.
        * exact MI2.
        * exact RT2.
        * unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
          unfold A_dcMidC.DC_STACK_C in SZ2.
          apply (ShadowKitA.shz0_sub psegs m2 (sp - 16384) 16384); [lia| lia| lia| lia| lia| exact SZ2].
        * exact EF2.
        * exact ZA2.
        * exact OP2.
        * exact ZSV2.
        * exact SC2.
        * unfold A_dcStmt.DC_SIZE. exact ZSS.
        * unfold A_dcStmt.DC_SIZE. exact ASS.
        * exact BODY.
        * unfold A_dcStmt.DC_SIZE. exact ZNS.
        * unfold A_dcStmt.DC_SIZE. exact ANS.
        * cbv [ZRepA.hka_za ZRepA.HKA_FA A_hookStmt.A_FA_ZALLOC]; first [reflexivity | lia].
        * cbv [ZRepA.hka_za ZRepA.HKA_FA A_hookStmt.A_FA_ZALLOC]; first [reflexivity | lia].
        * lia.
        * unfold src; cbn [dc_src c_ws]; fold WS; lia.
        * intros m3 t0 t1 t2 a4' a5' a6' a7' t3 t4 t5 t6 MU3 WM3 MI3 RT3 ST3 SZ3 WF3 NC3.
          apply evtF_done.
          (* __asan_memcpy's stack window: its shadow is zero before and after, so it leaves the stores' list *)
          unfold stk_shz0 in SZ3. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK, A_dcStmt.DC_SIZE in MU3, SZ3.
          replace (shadow_of (sp - 208)) with (shadow_of (sp - 208 - 4096) + Z.of_nat (nshz (sp - 208 - 4096) 4096)) in MU3
            by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.nshz_val by lia; unfold shadow_of;
                rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - SP16; Z.div_mod_to_equations; lia).
          apply (A_dcMidC.munch_drop_shzC [(sp - 208 - 4096, sp)] _ m2 m3 _ _) in MU3;
            [| unfold stk_shz0, A_dcMidC.DC_STACK_C in SZ2; apply (ShadowKitA.shz0_sub psegs m2 (sp - 16384) 16384);
               [lia| lia| lia| lia| lia| exact SZ2]
             | exact SZ3 | lia | lia | lia].
          cbn [app] in MU3.
          assert (FW3 : Forall (fun iv => (exists p A k, In (p, A, k) NL1 /\ A <= fst iv /\ snd iv <= A + k)
                                          \/ (pd <= fst iv /\ snd iv <= pd + 112) \/ (lo <= fst iv /\ snd iv <= sp))
                           [(sp - 208 - 4096, sp); (A0 + 32, A0 + 32 + 5968)]).
          { apply Forall_cons; [right; right; cbn [fst snd]; lia|].
            apply Forall_cons; [left; exists p0, A0, (32 + 1 * 5968); split; [exact INS| cbn [fst snd]; lia]|].
            apply Forall_nil. }
          pose proof (A_dcMidC.inv_munchC AI L RNG0 RNG2 ps0 ps2 LB LBL FK _ m m2 m3 sp lo pd bz _ MID2 MU3 WM3 MI3 RT3
                        ST3 FW3 IZ Z1 Z2 PDR ltac:(lia) LOA LOH LOS SP47) as MID3.
          assert (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 (sd_alloc_n d (ZdInitModelU.tk1 n))).
          { apply (ZdHeapKitA.aef_cells_munchI _ m2 m3 _ AEF2 MU3 WM3). apply A_dcStageC.aef_disj_aboveS.
            repeat apply Forall_cons; try apply Forall_nil; cbn [fst]; clear - LOI LOS' PDI KS0; lia. }
          assert (PDJ3 : rw_cells psegs m3 pd [CB 112 pdj]).
          { eapply rw_cells_transport; [exact PDJ2| exact MU3| exact WM3|].
            cbn [disjoint_from cells_size csize]. repeat split; try exact I;
              clear - PDS NSD LOS'; unfold id in PDS, NSD; lia. }
          unfold ZdHeapKitA.di_restA. cbn [app].
          exact (A_dcAfterWC.after_wC AI RESV OKH DEQ_DC14 RDI_DC14 PH_DEQ FHH FPH FWH FSH FAILH FRETH HH PH WH
                   L RNG0 RNG2 d ps0 ps2 LB LBL FK m m3 HA z ds dt S
                   p gh b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z0 z1 wsrc psrc hsrc bsrc pdj
                   j0 j8 j16 j24 j32 j40 j56 j64 j72 j88
                   ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv pd p0 A0 bz kv
                   _ _ _ _ _ _ _ _ _ _ _ _ _
                   CTX B0 SGN FP2 SFP2 MID3 AEF3 WF3 PDJ3 NC3).
      + (* ===== denied: dest->state := NULL, Z_MEM_ERROR, nothing granted ===== *)
        assert (B0 : BITx d n = true) by (rewrite <- BOS; reflexivity).
        rewrite B0. cbn [replayD]. apply A_hookF.implMDA_ret_then. apply A_zallocA.implMDA_modify_ret.
        unfold A_dcRun14A.dc_res14. rewrite B0.
        destruct (A_dcKit2C.dst_stateC m2 pd pdj PDJ2 PDI) as (dst0 & DS2).
        eapply (S0H RNG2 FR fc sp lo pv pd _ m2 dst0 j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j88 (wz pv)
                  ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
          [exact GEO| exact FP2| exact ST2| exact MI2| exact RT2| exact EF2| exact DS2| exact SHZ2| ].
        intros m3 b1' MU3 WM3 MI3 RT3 ST3 ZS3. cbv beta.
        cbn [ZdInitLibA.onlA app] in HP2, KEEP2.
        assert (INZ2 : In (to_ablock bz) (map to_ablock (LB ++ LBL) ++ FK))
          by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact IZ).
        assert (HP3 : AHEAPa L RNG2 (psa_m ps2) (map to_ablock (LB ++ LBL) ++ FK) m3).
        { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 _ HP2 MU3 WM3 _).
          apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. right; left. exists (to_ablock bz).
          split; [exact INZ2|].
          clear - Z1 Z2. destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2. cbn. lia. }
        assert (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 (sd_alloc_n d (ZdInitModelU.tk1 n))).
        { apply (ZdHeapKitA.aef_cells_munchI _ m2 m3 _ AEF2 MU3 WM3). apply A_dcStageC.aef_disj_aboveS.
          repeat apply Forall_cons; try apply Forall_nil; cbn [fst]; clear - PDI; lia. }
        assert (SZ3 : stk_shz0 psegs m3 sp A_dcMidC.DC_STACK_C).
        { unfold stk_shz0, A_dcMidC.DC_STACK_C in SZ2 |- *.
          exact (A_u32.shz0_munch psegs [(pd + 56, pd + 64)] m2 m3 (sp - 16384) 16384 ltac:(lia) ltac:(lia) ltac:(lia)
                   ltac:(intros x Hx; pose proof PDR as PDR'; cbn [outside]; unfold amem_rng, SHB, HIGHMEM_LO in PDR', Hx;
                         split; [lia| exact I]) SZ2 MU3). }
        assert (ATS : ATOP <= sp) by lia.
        assert (KEEP3 : forall a, 0 <= a < 2^64 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) sp a ->
                  ~ A_copyCS.copyX pd a ->
                  m3 (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m3 (wa a) <> None)).
        { intros a Ha HC NX. destruct (KEEP2 a Ha HC NX) as [E2 W2].
          assert (NP : ~ (pd <= a < pd + 112)) by (intros X; apply NX; left; exact X).
          split; [| intros X; apply WM3, W2, X].
          rewrite (ZdHeapKitA.munch_keep_newA AI L RNG2 (psa_m ps2) [] (LB ++ LBL) FK m2 m2 m3 _ sp pd a HP2 ATS MU3
                     ltac:(unfold ZdHeapKitA.kiv; apply Forall_cons; [right; left; cbn [fst snd]; lia| apply Forall_nil])
                     Ha HC NP).
          exact E2. }
        unfold A_copyCS.copy_postA. cbv beta iota zeta.
        rewrite USP.
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ LE2)|].   (* release path *)
        do 14 eexists. exists FR, fc, m3, (@nil (N * (aptrA * Z))), (@nil ablk3).
        split; [reflexivity|].
        split; [exact FRM0|].
        split; [reflexivity|].
        split; [cbn [d_alloc_n sd_alloc_n]; rewrite TK1; lia|].
        split; [intros b []|]. split; [constructor|]. split; [exact I|].
        split; [exact HP3|].
        split; [exact SO2|].
        split; [exact AEF3|].
        split; [exact MI3|]. split; [exact RT3|]. split; [exact ST3|]. split; [exact SZ3|].
        split; [exact KEEP3|].
        split; [cbv [Z_MEM_ERROR]; lia|].
        split; [cbv [Z_MEM_ERROR Z_OK]; lia|].
        split; reflexivity.
  Qed.
End AfterS.
