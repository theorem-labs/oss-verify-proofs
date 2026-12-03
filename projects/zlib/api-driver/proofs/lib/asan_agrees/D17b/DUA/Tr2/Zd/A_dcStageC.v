(*        (zlib 1.4,           ; NEW): what every stage of deflateCopy's layer C derives the same way, stated once
   (the 1.3.1 stage texts repeated it inline):
   - [stage_factsC]: at a hook's exit memory, from the invariant A_dcMidC.midC: the footprints at the grown
     footprint, the source z_stream's three hook words (zalloc, zfree, opaque: 1.4 allocates and frees through the
     SOURCE's hooks) by the invariant's keep, the stream's and the copy's zero shadow from the heap;
   - [stage_storeC]: after a piece that stores into deflateCopy's frame and one word of the copy: the invariant,
              's cells and dest's 112 bytes at the piece's exit memory.
   No walk. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_copyCS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdDeqU ZdRdiDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdEndA2 ZdHeapKitA ZdInitLibA A_dcStmt A_dcMidC A_dcKitA A_dcKit2C A_dcCtxC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zd Require Import A_dcCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_dcKitC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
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
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
#[local] Abbreviation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).
Local Notation wz z := (Z_to_bv 64 z).

(** stores above the image miss          's cells (                       , restated: this text is below it) *)
Lemma aef_disj_aboveS : forall W, Forall (fun iv => AddrA.img_hi <= fst iv) W ->
  forall X n, (PAEF_BLOCK <= X /\ X + n <= PAEF_BLOCK + 24) \/ (PAEF_EXT <= X /\ X + n <= PAEF_EXT + 4096) ->
  disjoint_from W X n.
Proof.
  intros W FW X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX.
  induction FW as [|[l h] W' Hl FW' IH]; cbn [disjoint_from]; [exact I|].
  split; [| exact IH]. cbn [fst] in Hl. lia.
Qed.

Section Stage.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Variable RESV : list (Z * Z).

  Lemma stage_factsC : forall (L : alayout) (RNG0 RNG RNG' : footprint) (d : DS) (ps0 ps' : PStateA)
      (LB LBL : list ablk3) (FK : list ablock) (m m' : mem) (HA : Z -> option Z) (z : zstrm) (ds dt : deflate_state)
      (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) (src : dcs) (z0 z1 wsrc psrc hsrc bsrc : list byte) (lo sp pv pd : Z)
      (bz kv : ablk3) (fc : bv 32) (NL : list ablk3) (p0 : aptrA) (A0 : Z),
    A_dcCtxC.dc_ctxC AI RESV L RNG0 d ps0 LB LBL FK m HA z ds dt S p gh src z0 z1 wsrc psrc hsrc bsrc lo sp pv pd bz kv fc ->
    A_dcMidC.midC AI L RNG0 RNG' ps0 ps' LB LBL FK NL m m' sp lo pd ->
    In (p0, A0, 32 + 1 * 5968) NL -> A_dcStmt.adcA_sgeo sp lo pv pd (A0 + 32) ->
    A_dcStmt.adcA_fp RNG sp pv pd -> A_dcStmt.adcA_sfp RNG S (A0 + 32) -> ITreeAU2.fp_le RNG RNG' ->
    A_dcStmt.adcA_fp RNG' sp pv pd /\ A_dcStmt.adcA_sfp RNG' S (A0 + 32)
    /\ rw_cells psegs m' (pv + 64) [C8 (wz ZA0)] /\ rw_cells psegs m' (pv + 72) [C8 (wz ZF0)]
    /\ rw_cells psegs m' (pv + 80) [C8 (wz 0)]
    /\ shz0 psegs m' pv 112 /\ shz0 psegs m' (A0 + 32) 5968.
  Proof.
    intros L RNG0 RNG RNG' d ps0 ps' LB LBL FK m m' HA z ds dt S p gh src z0 z1 wsrc psrc hsrc bsrc lo sp pv pd bz kv fc
      NL p0 A0 CTX MID INS SGEO FP SFP LE.
    pose proof CTX as (_ & _ & _ & (SRC & SIV & WSR & HSR & LBR) & (GEO & _) & _ & (IKV & KV1 & KV2)).
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & PD0 & PD8 & PDR & PDS & PDI & PVD & LOI).
    pose proof SGEO as (NS0 & NS8 & _).
    pose proof MID as (HP & _ & _ & _ & _ & _ & _ & _ & KEEP).
    assert (FP' : A_dcStmt.adcA_fp RNG' sp pv pd).
    { unfold A_dcStmt.adcA_fp, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in FP |- *.
      destruct FP as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      all: eapply ITreeAU2.rng_fp_le; [exact LE| eassumption]. }
    assert (SFP' : A_dcStmt.adcA_sfp RNG' S (A0 + 32)).
    { unfold A_dcStmt.adcA_sfp, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in SFP |- *.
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

  Lemma stage_storeC : forall (L : alayout) (RNG0 RNG' : footprint) (d : DS) (ps0 ps' : PStateA)
      (LB LBL : list ablk3) (FK : list ablock) (m m' m'' : mem) (HA : Z -> option Z) (z : zstrm) (ds dt : deflate_state)
      (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) (src : dcs) (z0 z1 wsrc psrc hsrc bsrc : list byte) (lo sp pv pd : Z)
      (bz kv : ablk3) (fc : bv 32) (NL : list ablk3) (p0 : aptrA) (A0 a b : Z) (dk : DS) (pdj : list byte),
    A_dcCtxC.dc_ctxC AI RESV L RNG0 d ps0 LB LBL FK m HA z ds dt S p gh src z0 z1 wsrc psrc hsrc bsrc lo sp pv pd bz kv fc ->
    A_dcMidC.midC AI L RNG0 RNG' ps0 ps' LB LBL FK NL m m' sp lo pd ->
    In (p0, A0, 32 + 1 * 5968) NL -> A_dcStmt.adcA_sgeo sp lo pv pd (A0 + 32) ->
    A0 + 32 <= a -> a <= b -> b <= A0 + 32 + 5968 ->
    munch [(sp - 208, sp); (a, b)] m' m'' -> wmono psegs m' m'' -> mem_inv psegs m'' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m'' -> stk psegs m'' lo (sp - 208) ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' dk -> rw_cells psegs m' pd [CB 112 pdj] ->
    A_dcMidC.midC AI L RNG0 RNG' ps0 ps' LB LBL FK NL m m'' sp lo pd
    /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m'' dk /\ rw_cells psegs m'' pd [CB 112 pdj].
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
                   [(sp - 208, sp); (a, b)]).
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
