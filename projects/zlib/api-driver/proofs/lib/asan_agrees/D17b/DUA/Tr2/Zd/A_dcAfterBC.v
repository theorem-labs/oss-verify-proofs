(*              (               ),           , edition r0 over                                                            (round o15's bytes, the twin
                            ), placed by              (via                 ): THE deflateCopy CALL's FILL at the no-patch
   ASan image. A_defcopyA (the patched arm 12's kit) is RED in o15 (a missing library, A_tr_CA) and leaves; this text
   needed only ONE name of it, keep_defA, whose body is word for word arm 12's top's A12_keepA.keep_def12A (          the
   copy keeps gzhead, status, wrap, gzindex). ONLY CHANGE: `A_defcopyA.keep_defA` -> `A12_keepA.keep_def12A` (1x) and
   `A_defcopyA` -> `A12_keepA` in the Require line (1x); base lines 29, 140. A12_keepA's cone holds no deflateCopy
   layer-C text (no cycle). No statement of arm 12's top changes; this text's statements change only in the keep
   predicate's NAME (the same body). Comments that name A_defcopyA are kept as they were. *)
(*         (ASan arm 12's DCOPY, layer C, r0           ): AFTER HEAD: at pending_buf's zalloc call, the hook step
   (A_dcHookC.hook_midC), then the four tests: some array denied -> A_dcFailC.fail_tailC, all granted ->
   A_dcOkC.ok_tailC. The grants so far (window, prev, head: optional) and the copy's state NS are in front of the
   invariant's list (A_dcMidC.midC).             's ZdInitMidA1.after_bA shape.
   zlib 1.4 (                 , rewritten): the frame is the 13-slot one at sp - 208, dest travels as 112 arbitrary
   bytes (1.4 writes it only at the end), the premises carried from the entry are A_dcCtxC.dc_ctxC, and the failure
   tail takes the source z_stream's two hook words at the hook's exit memory (A_dcMidC.srcC_keep). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_copyCS A12_keepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitHookU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdEndWalkU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdEndA2 ZdEndA4 ZdInitLibA A_dcStmt A_dcMidC A_dcKitA A_dcHookC A_dcFailC A_dcOkC A_dcBlit2A A_dcRun14A A_dcKit2C A_dcCtxC.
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
#[local] Abbreviation og := (option (aptrA * Z * list byte)).
#[local] Abbreviation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
#[local] Abbreviation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation BITx d := (aef_bit (d_sched32 d) (sched_ext (d_cfg d))).
(** the model's frees after a denied array (ZdInitModelU.di_log's tail) *)
Local Notation FREES5 d n :=
  (ZdEndWalkU.oZF (ZdInitModelU.ob (BITx d (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n))
   ++ ZdEndWalkU.oZF (ZdInitModelU.ob (BITx d (ZdInitModelU.tk3 n)) (ZdInitModelU.tk3 n))
   ++ ZdEndWalkU.oZF (ZdInitModelU.ob (BITx d (ZdInitModelU.tk2 n)) (ZdInitModelU.tk2 n))
   ++ ZdEndWalkU.oZF (ZdInitModelU.ob (BITx d (ZdInitModelU.tk1 n)) (ZdInitModelU.tk1 n)) ++ [ZF (Z.to_N n)]).

(** a membership in a literal list, by its first equal entry *)
Local Ltac inl_tac := cbn [In]; repeat (first [left; reflexivity| right]).

Section AfterB.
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

  (** a granted block's payload holds some bytes (it is writable, off the image) *)
  Lemma body_ofC : forall L RNG st LH (m : mem) p A k n,
    AHEAPa L RNG st LH m -> In (to_ablock (p, A, k)) LH -> 0 <= n -> 32 + n <= k ->
    exists bs, rw_cells psegs m (A + 32) [CB (Z.to_nat n) bs].
  Proof.
    intros L RNG st LH m p A k n HA IN N0 NK.
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (p, A, k) HA IN) as (BK & K1 & KT & _).
    unfold ab3_addr, ab3_size in BK, K1, KT. cbn [fst snd] in BK, K1, KT.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    unfold to_ablock in IN. cbn [fst snd] in IN.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as (_ & _ & _ & _ & _ & WR & _).
    pose proof (@ATOP_hi rc) as AHI. unfold ATOP_MAX in AHI.
    eapply A_dcKitA.cb_of_wrA; [exact WR| lia| rewrite Z2Nat.id by lia; lia| right; lia].
  Qed.

  Theorem after_bC : forall (L : alayout) (RNG0 RNG4 : footprint) (d : DS) (ps0 ps4 : PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m m4 : mem) (HA : Z -> option Z) (z : zstrm) (ds dt : deflate_state) (S : Z)
      (p : DSLayout.ds_ptrs) (gh : Z)
      (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z0 z1 wsrc psrc hsrc bsrc pdj j0 : list byte)
      (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo sp pv pd : Z) (p0 : aptrA) (A0 : Z) (ow op oh : og) (bz kv : ablk3)
      (y5 y6 y7 y15 y16 y17 y28 y29 y30 y31 : word),
    A_dcCtxC.dc_ctxC AI RESV L RNG0 d ps0 LB LBL FK m HA z ds dt S p gh
      (dc_src dt p S (ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) z0 z1 wsrc psrc hsrc bsrc
      lo sp pv pd bz kv fc ->
    (* the model: the state granted, the window / prev / head outcomes *)
    BITx d (d_alloc_n d) = false -> BITx d (ZdInitModelU.tk1 (d_alloc_n d)) = ZdInitLibA.isnoneA ow ->
    BITx d (ZdInitModelU.tk2 (d_alloc_n d)) = ZdInitLibA.isnoneA op ->
    BITx d (ZdInitModelU.tk3 (d_alloc_n d)) = ZdInitLibA.isnoneA oh ->
    A_dcStmt.adcA_sgeo sp lo pv pd (A0 + 32) -> A_dcStmt.adcA_fp RNG4 sp pv pd ->
    A_dcStmt.adcA_sfp RNG4 S (A0 + 32) ->
    (* the state at head's zalloc return, on to pending_buf's call *)
    A_dcMidC.midC AI L RNG0 RNG4 ps0 ps4 LB LBL FK
      (ZdInitLibA.onlA oh (32 + ds_hash_size dt * 2) ++ ZdInitLibA.onlA op (32 + ds_w_size dt * 2)
       ++ ZdInitLibA.onlA ow (32 + ds_w_size dt * 2) ++ [(p0, A0, 32 + 1 * 5968)]) m m4 sp lo pd ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m4 (sd_alloc_n d (ZdInitModelU.tk4 (d_alloc_n d))) ->
    A_dcStmt.adcA_frame sp m4 (CB 8 j0) (C8 (wz (A0 + 32 + 5896))) (C8 (wz (shadow_of (A0 + 32 + 132))))
      (C8 (wz (shadow_of (A0 + 32 + 5896)))) (C8 (wz (A0 + 32 + 5888))) (C8 (wz (shadow_of (A0 + 32 + 80))))
      (C8 (wz S)) (C8 (wz (A0 + 32 + 80))) (C8 (wz (A0 + 32 + 132))) (C8 (wz (shadow_of (A0 + 32 + 120))))
      (C8 (wz pv)) (C8 (wz (shadow_of (A0 + 32 + 96)))) (C8 (wz pd))
      ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    rw_cells psegs m4 pd [CB 112 pdj] ->
    rw_cells psegs m4 (A0 + 32)
      (dc_cells (dc_hd (dc_prv (dc_win (dc_src dt p S (ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)
                                        (ZdInitLibA.ovalA ow)) (ZdInitLibA.ovalA op)) (ZdInitLibA.ovalA oh))) ->
    implMDA RNG4
      (bindD (RP (ZdInitHookU.zev_of (BITx d (ZdInitModelU.tk4 (d_alloc_n d))) (ZdInitModelU.tk4 (d_alloc_n d))
                                     (ds_lit_bufsize dt) 4
                  :: (if ZdInitModelU.anyd (BITx d) (d_alloc_n d) then FREES5 d (d_alloc_n d) else [])))
             (fun _ => bindD (DslPrimD.modify (fun d0 => sd_alloc_n d0 (ZdInitModelU.tk5 (d_alloc_n d))))
                             (fun _ => DslPrimD.ret (A_dcRun14A.dc_res14 G0 (BITx d) ds (d_alloc_n d))))
         (sd_blocks d (ZdInitLibA.onbA oh (ZdInitModelU.tk3 (d_alloc_n d)) (32 + ds_hash_size dt * 2)
                       ++ ZdInitLibA.onbA op (ZdInitModelU.tk2 (d_alloc_n d)) (32 + ds_w_size dt * 2)
                       ++ ZdInitLibA.onbA ow (ZdInitModelU.tk1 (d_alloc_n d)) (32 + ds_w_size dt * 2)
                       ++ [(Z.to_N (d_alloc_n d), (p0, 32 + 1 * 5968))] ++ d_blocks d)))
      ps4
      (A_copyCS.copy_postA AI ZdRepA.srep_defA LibRepA.def_blksA A12_keepA.keep_def12A 5 A_dcMidC.DC_STACK_C
         ra (wz sp) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK HA lo pd z ds m)
      (MS (mkR (wz A_dcStmt.A_DC_RA_B) (wz (sp - 208)) gp (wz RATP_A) y5 y6 y7 (wz (A0 + 32)) (wz SHB) (wz 0)
               (wz (ds_lit_bufsize dt)) (wz 4) (wz ZA0) (wz (A0 + 32 + 5896)) y15 y16 y17
               (wz (pv + 72)) (wz (pv + 80)) (wz (shadow_of (pv + 80))) (wz (A0 + 32 + 112))
               (wz (shadow_of (pv + 72))) (wz (shadow_of (A0 + 32 + 112))) (wz (A0 + 32 + 96))
               (wz (shadow_of (pv + 64))) (wz (A0 + 32 + 120)) (wz (pv + 64)) y28 y29 y30 y31)
          FR (wz A_hookStmt.A_FA_ZALLOC) fc None m4 (seg_rom psegs)).
  Proof.
    intros L RNG0 RNG4 d ps0 ps4 LB LBL FK m m4 HA z ds dt S p gh b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      z0 z1 wsrc psrc hsrc bsrc pdj j0 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv pd p0 A0 ow op oh bz kv
      y5 y6 y7 y15 y16 y17 y28 y29 y30 y31
      CTX B0 B1 B2 B3 SGEO FP SFP MID AEF4 BF4 PDJ4 NC4.
    pose proof CTX as ((AN0 & AN1 & IDS & LREL & SCH & CFGd) & (RV & HCI & U2 & U1 & TRS)
                       & (HP0 & DQ & SAt & R4 & LG & SY & RD) & (SRC & SIV & WSR & HSR & LBR)
                       & (GEO & LOA & LOH & LOS & SPT & FRM0 & FSTK & FIMG) & (IZ & Z1 & Z2) & (IKV & KV1 & KV2)).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct (ZdInitLibA.tk_valsA (d_alloc_n d) AN0 AN1) as (TK1 & TK2 & TK3 & TK4 & TK5).
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & PD0 & PD8 & PDR & PDS & PDI & PVD & LOI).
    change (id (pv + 112 <= lo \/ sp <= pv)) in PVS. change (id (pd + 112 <= lo \/ sp <= pd)) in PDS.
    change (id (pd + 112 <= pv \/ pv + 112 <= pd)) in PVD.
    set (n := d_alloc_n d) in *.
    set (WS := ds_w_size dt) in *. set (HS := ds_hash_size dt) in *. set (LBS := ds_lit_bufsize dt) in *.
    set (NL4 := ZdInitLibA.onlA oh (32 + HS * 2) ++ ZdInitLibA.onlA op (32 + WS * 2) ++ ZdInitLibA.onlA ow (32 + WS * 2)
                ++ [(p0, A0, 32 + 1 * 5968)]) in *.
    assert (INS : In (p0, A0, 32 + 1 * 5968) NL4)
      by (unfold NL4; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
    set (src := dc_src dt p S (ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) in *.
    set (c4 := dc_hd (dc_prv (dc_win src (ZdInitLibA.ovalA ow)) (ZdInitLibA.ovalA op)) (ZdInitLibA.ovalA oh)) in *.
    (* ===== pending_buf's zalloc: the hook step ===== *)
    unfold A_dcStmt.adcA_frame in BF4.
    match type of BF4 with rw_cells _ _ _ ?FC =>
      pose (CL := [(sp - 208, FC); (pd, [CB 112 pdj]); (A0 + 32, dc_cells c4)]) end.
    assert (FCL : Forall (A_dcHookC.clC (NL4 ++ LB ++ LBL) sp m4) CL).
    { unfold CL.
      apply Forall_cons; [split; [exact BF4| right; cbn; lia]|].
      apply Forall_cons.
      { split; [exact PDJ4|]. left. exists bz.
        split; [apply in_or_app; right; apply in_or_app; left; exact IZ|].
        cbn [fst snd cells_size csize]. lia. }
      apply Forall_cons; [| apply Forall_nil].
      split; [exact NC4|]. left. exists (p0, A0, 32 + 1 * 5968).
      split; [apply in_or_app; left; exact INS|].
      cbn [fst snd]. rewrite A_dcKitA.dc_cells_sizeZA. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    set (D4 := sd_blocks d (ZdInitLibA.onbA oh (ZdInitModelU.tk3 n) (32 + HS * 2)
                            ++ ZdInitLibA.onbA op (ZdInitModelU.tk2 n) (32 + WS * 2)
                            ++ ZdInitLibA.onbA ow (ZdInitModelU.tk1 n) (32 + WS * 2)
                            ++ [(Z.to_N n, (p0, 32 + 1 * 5968))] ++ d_blocks d)).
    change (wz ZA0) with (wz A_hookStmt.A_FA_ZALLOC).
    eapply (A_dcHookC.hook_midC AI RESV (ZdInitModelU.tk4 n) L RNG0 RNG4 D4 ps0 ps4 LB LBL FK NL4 m m4)
      with (CL := CL) (bz := bz).
    - exact MID.
    - exact RV.
    - exact HCI.
    - exact U2.
    - exact U1.
    - exact AEF4.
    - exact SCH.
    - rewrite TK4. lia.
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
    - (* ===== pending_buf's outcome ===== *)
      intros ob ps5 RNG5 m5 u0 u1 u2 a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 BOB LE45 MID5 OBB AEF5 FCL5.
      assert (B4 : BITx d (ZdInitModelU.tk4 n) = ZdInitLibA.isnoneA ob) by (rewrite BOB; reflexivity).
      unfold CL in FCL5.
      apply Forall_cons_iff in FCL5 as [(BF5 & _) FCa]. apply Forall_cons_iff in FCa as [(PDJ5 & _) FCa].
      apply Forall_cons_iff in FCa as [(NC5 & _) _].
      cbn [fst snd] in BF5, PDJ5, NC5.
      assert (FP5 : A_dcStmt.adcA_fp RNG5 sp pv pd).
      { unfold A_dcStmt.adcA_fp, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in FP |- *.
        destruct FP as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
        refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
        all: eapply ITreeAU2.rng_fp_le; [exact LE45| eassumption]. }
      assert (SFP5 : A_dcStmt.adcA_sfp RNG5 S (A0 + 32)).
      { unfold A_dcStmt.adcA_sfp, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in SFP |- *.
        destruct SFP as (F1 & F2 & F3 & F4 & F5 & F6).
        refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
        all: eapply ITreeAU2.rng_fp_le; [exact LE45| eassumption]. }
      assert (ED : sd_blocks D4 (ZdInitLibA.onbA ob (ZdInitModelU.tk4 n) (req_fa LBS 4) ++ d_blocks D4)
                   = sd_blocks d (ZdInitLibA.nb5A ow op oh ob n p0 (32 + WS * 2) (32 + HS * 2) (req_fa LBS 4)
                                  ++ d_blocks d)).
      { unfold D4. rewrite ZdEndA4.d_blocks_sdA, ZdEndA4.sd_blocks_sdA. unfold ZdInitLibA.nb5A. rewrite <- !app_assoc.
        reflexivity. }
      rewrite ED. clear ED.
      rewrite (ret_pc_even A_dcStmt.A_DC_RA_B) by (unfold A_dcStmt.A_DC_RA_B; first [reflexivity | lia]).   (* mod 2 of a literal: reflexivity (           lia fails on literal mod here) *)
      destruct (ZdInitModelU.anyd (BITx d) n) eqn:AD.
      + (* some array denied: the failure tail *)
        assert (ANY : (ZdInitLibA.isnoneA ow || ZdInitLibA.isnoneA op || ZdInitLibA.isnoneA oh
                       || ZdInitLibA.isnoneA ob)%bool = true)
          by (unfold ZdInitModelU.anyd in AD; rewrite B1, B2, B3, B4 in AD; exact AD).
        (* the source's two hook words and its z_stream's zero shadow at m5 *)
        pose proof MID5 as (HP5 & _ & _ & _ & _ & _ & _ & _ & KEEP5).
        assert (SRC5 : srcC m5 pv S src z0 z1 WS HS LBS wsrc psrc hsrc bsrc).
        { eapply (A_dcMidC.srcC_keep AI (map to_ablock (LB ++ LBL) ++ FK) (LB ++ LBL) sp pd m m5); [exact KEEP5| | exact SRC
                 | lia| lia| lia| exact SIV].
          intros k Hk. apply in_or_app; left. apply in_map. exact Hk. }
        destruct (srcC_elim _ _ _ _ _ _ _ _ _ _ _ _ _ SRC5) as (_ & ZV5 & _).
        pose proof (ZdInitLibA.cell_nthA m5 _ _ 3 72 _ _ ZV5 eq_refl eq_refl) as ZFC5.
        pose proof (ZdInitLibA.cell_nthA m5 _ _ 4 80 _ _ ZV5 eq_refl eq_refl) as OPC5.
        destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m5 kv pv 112 HP5
                    ltac:(apply in_or_app; left; apply in_map; apply in_or_app; right; apply in_or_app; left; exact IKV)
                    KV1 KV2 ltac:(lia) PV8 ltac:(reflexivity)) as (_ & _ & _ & ZSV5 & _).
        exact (A_dcFailC.fail_tailC AI RESV FHH FPH FWH FSH FAILH FRETH L RNG0 RNG5 d ps0 ps5 LB LBL FK m m5 HA z ds
                 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv pd S p0 A0 (32 + WS * 2) (32 + HS * 2)
                 (req_fa LBS 4) ow op oh ob c4 j0 pdj bz kv (wz A_dcStmt.A_DC_RA_B) u0 u1 u2 a1 a2 a3 a4 a5 a6 a7
                 u3 u4 u5 u6
                 B0 B1 B2 B3 B4 ANY AN0 AN1 IDS LREL ltac:(lia) ltac:(lia) ltac:(unfold req_fa; lia)
                 GEO SGEO FP5 SFP5 LOA LOH LOS SPT FRM0 FSTK FIMG TRS HCI IZ Z1 Z2 IKV KV1 KV2 MID5 AEF5 BF5 PDJ5
                 ZFC5 OPC5 ZSV5 NC5 eq_refl eq_refl eq_refl).
      + (* all four granted: the success tail *)
        assert (ALL : ZdInitLibA.isnoneA ow = false /\ ZdInitLibA.isnoneA op = false /\ ZdInitLibA.isnoneA oh = false
                      /\ ZdInitLibA.isnoneA ob = false).
        { unfold ZdInitModelU.anyd in AD. rewrite B1, B2, B3, B4 in AD.
          destruct (ZdInitLibA.isnoneA ow), (ZdInitLibA.isnoneA op), (ZdInitLibA.isnoneA oh), (ZdInitLibA.isnoneA ob);
            cbn in AD; try discriminate AD; repeat split. }
        destruct ALL as (NW & NP & NH & NB).
        destruct ow as [[[pW AW] bW]|]; [| discriminate NW].
        destruct op as [[[pP AP] bP]|]; [| discriminate NP].
        destruct oh as [[[pH AH] bH]|]; [| discriminate NH].
        destruct ob as [[[pB AB] bB]|]; [| discriminate NB].
        (* the four bodies: some bytes in each granted block *)
        pose proof MID5 as (HP5 & _).
        assert (INB5 : forall k, In k ((ZdInitLibA.onlA (Some (pB, AB, bB)) (req_fa LBS 4) ++ NL4) ++ LB ++ LBL) ->
                         In (to_ablock k) (map to_ablock (((ZdInitLibA.onlA (Some (pB, AB, bB)) (req_fa LBS 4) ++ NL4)
                                                            ++ LB ++ LBL)) ++ FK))
          by (intros k Hk; apply in_or_app; left; apply in_map; exact Hk).
        destruct (body_ofC _ _ _ _ m5 pW AW (32 + WS * 2) (2 * WS) HP5
                    ltac:(apply INB5; unfold NL4; cbn [ZdInitLibA.onlA app]; inl_tac) ltac:(lia) ltac:(lia))
          as (bW' & CW).
        destruct (body_ofC _ _ _ _ m5 pP AP (32 + WS * 2) (2 * WS) HP5
                    ltac:(apply INB5; unfold NL4; cbn [ZdInitLibA.onlA app]; inl_tac) ltac:(lia) ltac:(lia))
          as (bP' & CP).
        destruct (body_ofC _ _ _ _ m5 pH AH (32 + HS * 2) (2 * HS) HP5
                    ltac:(apply INB5; unfold NL4; cbn [ZdInitLibA.onlA app]; inl_tac) ltac:(lia) ltac:(lia))
          as (bH' & CH).
        destruct (body_ofC _ _ _ _ m5 pB AB (req_fa LBS 4) (4 * LBS) HP5
                    ltac:(apply INB5; unfold NL4; cbn [ZdInitLibA.onlA app]; inl_tac) ltac:(lia)
                    ltac:(unfold req_fa; lia))
          as (bB' & CB).
        exact (A_dcOkC.ok_tailC AI RESV OKH DEQ_DC14 RDI_DC14 PH_DEQ L RNG0 RNG5 d ps0 ps5 LB LBL FK m m5 HA z ds dt S p gh
                 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z0 z1 wsrc psrc hsrc bsrc pdj j0
                 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv pd p0 pW pP pH pB A0 AW AP AH AB
                 bW' bP' bH' bB' bz (wz A_dcStmt.A_DC_RA_B) u0 u1 u2 a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6
                 B0 B1 B2 B3 B4 AN0 AN1 IDS LREL HP0 DQ SAt R4 LG SY RD SRC SIV GEO LOA LOH LOS SPT FRM0 FSTK FIMG
                 IZ Z1 Z2 MID5 AEF5 BF5 PDJ5 NC5 CW CP CH CB).
  Qed.
End AfterB.
