(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b2 (                ), seat of             ,             the both image's edition of                     (ASan text md5         , first 8), made by                           with the rules                                  A COMPOSITION, no walk. What differs from the ASan text: NUMBERS ONLY: deflateCopy's frame is 192 bytes on the both image (listing L106942; the ASan text: 208): stage_storeC's munch list and stack fact are at sp - 192; the Requires and whole paths point at the Both texts (          ,                 , E1, DU and the image-free DslSpec texts stay). adcA_geo, adcA_sgeo, adcA_fp, adcA_sfp of the laid                      keep the ASan conjunct structure (my diff: numbers only), so the destructs stand. It stands on EDITION 2 of                      (midC at sp - 192). Other comments are the ASan text's. *)
(*        (zlib 1.4,           ; NEW): what every stage of deflateCopy's layer C derives the same way, stated once
   (the 1.3.1 stage texts repeated it inline):
   - [stage_factsC]: at a hook's exit memory, from the invariant A_dcMidC.midC: the footprints at the grown
     footprint, the source z_stream's three hook words (zalloc, zfree, opaque: 1.4 allocates and frees through the
     SOURCE's hooks) by the invariant's keep, the stream's and the copy's zero shadow from the heap;
   - [stage_storeC]: after a piece that stores into deflateCopy's frame and one word of the copy: the invariant,
              's cells and dest's 112 bytes at the piece's exit memory.
   No walk. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_copyCS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU ZdRdiDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdHeapKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcMidC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcKit2C. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcCtxC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcKitC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import LiaTuning.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ZA0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_za OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
#[local] Abbreviation ZF0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_zf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
Local Notation wz z := (Z_to_bv 64 z).

(** stores above the image miss          's cells (                       , restated: this text is below it) *)
Lemma aef_disj_aboveS : forall W, Forall (fun iv => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= fst iv) W ->
  forall X n, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK <= X /\ X + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK + 24) \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT <= X /\ X + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT + 4096) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from W X n.
Proof.
  intros W FW X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX.
  induction FW as [|[l h] W' Hl FW' IH]; cbn [disjoint_from]; [exact I|].
  split; [| exact IH]. cbn [fst] in Hl. lia.
Qed.

Section Stage.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Variable RESV : list (Z * Z).

  Lemma stage_factsC : forall (L : alayout) (RNG0 RNG RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (ps0 ps' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
      (LB LBL : list ablk3) (FK : list ablock) (m m' : mem) (HA : Z -> option Z) (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm) (ds dt : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state)
      (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (gh : Z) (src : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (z0 z1 wsrc psrc hsrc bsrc : list byte) (lo sp pv pd : Z)
      (bz kv : ablk3) (fc : bv 32) (NL : list ablk3) (p0 : aptrA) (A0 : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcCtxC.dc_ctxC AI RESV L RNG0 d ps0 LB LBL FK m HA z ds dt S p gh src z0 z1 wsrc psrc hsrc bsrc lo sp pv pd bz kv fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.midC AI L RNG0 RNG' ps0 ps' LB LBL FK NL m m' sp lo pd ->
    In (p0, A0, 32 + 1 * 5968) NL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sgeo sp lo pv pd (A0 + 32) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fp RNG sp pv pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sfp RNG S (A0 + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fp RNG' sp pv pd /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sfp RNG' S (A0 + 32)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (pv + 64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz ZA0)] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (pv + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz ZF0)]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 0)]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' pv 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (A0 + 32) 5968.
  Proof.
    intros L RNG0 RNG RNG' d ps0 ps' LB LBL FK m m' HA z ds dt S p gh src z0 z1 wsrc psrc hsrc bsrc lo sp pv pd bz kv fc
      NL p0 A0 CTX MID INS SGEO FP SFP LE.
    pose proof CTX as (_ & _ & _ & (SRC & SIV & WSR & HSR & LBR) & (GEO & _) & _ & (IKV & KV1 & KV2)).
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & PD0 & PD8 & PDR & PDS & PDI & PVD & LOI).
    pose proof SGEO as (NS0 & NS8 & _).
    pose proof MID as (HP & _ & _ & _ & _ & _ & _ & _ & KEEP).
    assert (FP' : A_dcStmt.adcA_fp RNG' sp pv pd).
    { unfold A_dcStmt.adcA_fp, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in FP |- *.
      destruct FP as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      all: eapply ITreeAU2.rng_fp_le; [exact LE| eassumption]. }
    assert (SFP' : A_dcStmt.adcA_sfp RNG' S (A0 + 32)).
    { unfold A_dcStmt.adcA_sfp, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in SFP |- *.
      destruct SFP as (F1 & F2 & F3 & F4 & F5 & F6).
      refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      all: eapply ITreeAU2.rng_fp_le; [exact LE| eassumption]. }
    assert (SRC' : srcC m' pv S src z0 z1 (ds_w_size dt) (ds_hash_size dt) (ds_lit_bufsize dt) wsrc psrc hsrc bsrc).
    { eapply (A_dcMidC.srcC_keep AI (map to_ablock (LB ++ LBL) ++ FK) (LB ++ LBL) sp pd m m'); [exact KEEP| | exact SRC
             | lia| lia| lia| exact SIV].
      intros k Hk. apply in_or_app; left. apply in_map. exact Hk. }
    destruct (srcC_elim _ _ _ _ _ _ _ _ _ _ _ _ _ SRC') as (_ & ZV & _).
    destruct (A_dcMidC.blk_rangeC AI L RNG' _ _ m' kv pv 112 HP
                ltac:(apply in_or_app; left; apply in_map; apply in_or_app; right; apply in_or_app; left; exact IKV)
                KV1 KV2 ltac:(lia) PV8 ltac:(reflexivity)) as (_ & _ & _ & ZSV & _).
    destruct (A_dcMidC.blk_rangeC AI L RNG' _ _ m' (p0, A0, 32 + 1 * 5968) (A0 + 32) 5968 HP
                ltac:(apply in_or_app; left; apply in_map; apply in_or_app; left; exact INS)
                ltac:(unfold ab3_addr; cbn; clear; lia) ltac:(unfold ab3_addr, ab3_size; cbn; clear; lia) ltac:(lia)
                NS8 ltac:(reflexivity)) as (_ & _ & _ & ZNS & _).
    split; [exact FP'|]. split; [exact SFP'|].
    split; [exact (ZdInitLibA.cell_nthA m' _ _ 2 64 _ _ ZV eq_refl eq_refl)|].
    split; [exact (ZdInitLibA.cell_nthA m' _ _ 3 72 _ _ ZV eq_refl eq_refl)|].
    split; [exact (ZdInitLibA.cell_nthA m' _ _ 4 80 _ _ ZV eq_refl eq_refl)|].
    split; [exact ZSV| exact ZNS].
  Qed.

  Lemma stage_storeC : forall (L : alayout) (RNG0 RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (ps0 ps' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
      (LB LBL : list ablk3) (FK : list ablock) (m m' m'' : mem) (HA : Z -> option Z) (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm) (ds dt : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state)
      (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (gh : Z) (src : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (z0 z1 wsrc psrc hsrc bsrc : list byte) (lo sp pv pd : Z)
      (bz kv : ablk3) (fc : bv 32) (NL : list ablk3) (p0 : aptrA) (A0 a b : Z) (dk : DS) (pdj : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcCtxC.dc_ctxC AI RESV L RNG0 d ps0 LB LBL FK m HA z ds dt S p gh src z0 z1 wsrc psrc hsrc bsrc lo sp pv pd bz kv fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.midC AI L RNG0 RNG' ps0 ps' LB LBL FK NL m m' sp lo pd ->
    In (p0, A0, 32 + 1 * 5968) NL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sgeo sp lo pv pd (A0 + 32) ->
    A0 + 32 <= a -> a <= b -> b <= A0 + 32 + 5968 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 192, sp); (a, b)] m' m'' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' m'' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m'' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m'' lo (sp - 192) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m' dk -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' pd [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 112 pdj] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.midC AI L RNG0 RNG' ps0 ps' LB LBL FK NL m m'' sp lo pd
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m'' dk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m'' pd [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 112 pdj].
  Proof.
    intros L RNG0 RNG' d ps0 ps' LB LBL FK m m' m'' HA z ds dt S p gh src z0 z1 wsrc psrc hsrc bsrc lo sp pv pd bz kv fc
      NL p0 A0 a b dk pdj CTX MID INS SGEO A1 A2 A3 MU WM MI RT ST AEF PDJ.
    pose proof CTX as (_ & _ & _ & _ & (GEO & LOA & LOH & LOS & SPT & _) & (IZ & Z1 & Z2) & _).
    pose proof LOS as LOS'. unfold A_dcMidC.DC_STACK_C in LOS'.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI. unfold ATOP_MAX, ATOP_MIN in ALO, AHI.
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & PD0 & PD8 & PDR & PDS & PDI & PVD & LOI).
    pose proof SGEO as (NS0 & NS8 & NSR & NSS & NSI & NSV & NSD).
    unfold A_dcStmt.DC_SIZE in NSD, NSS.
    assert (FW : Forall (fun iv => (exists p A k, In (p, A, k) NL /\ A <= fst iv /\ snd iv <= A + k)
                                   \/ (pd <= fst iv /\ snd iv <= pd + 112) \/ (lo <= fst iv /\ snd iv <= sp))
                   [(sp - 192, sp); (a, b)]).
    { apply Forall_cons; [right; right; cbn [fst snd]; lia|].
      apply Forall_cons; [left; exists p0, A0, (32 + 1 * 5968); split; [exact INS| cbn [fst snd]; lia]|].
      apply Forall_nil. }
    split; [exact (A_dcMidC.inv_munchC AI L RNG0 RNG' ps0 ps' LB LBL FK _ m m' m'' sp lo pd bz _ MID MU WM MI RT ST FW
                     IZ Z1 Z2 PDR ltac:(lia) LOA LOH LOS SP47)|].
    split.
    - apply (ZdHeapKitA.aef_cells_munchI _ m' m'' _ AEF MU WM). apply aef_disj_aboveS.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst]; lia.
    - eapply rw_cells_transport; [exact PDJ| exact MU| exact WM|].
      cbn [disjoint_from cells_size csize]. repeat split; try exact I; lia.
  Qed.
End Stage.
