(*                      (                            , helper scope (2);                     YES, relabel it): D17b/DUAU/Tr2/Sp/A4_parLA.v
   = the AU RELABEL of the placed ASan                            (md5         , 0 replay lines) by            's
                                           (paths only);         no REVIEW-ZLIB (code-free: the library part of arm 4's
   deflateParams call); REVIEW-VOCAB ArmStmtA: the build over                    fits. By hand: two unused Requires dropped
   (Sp/A_wisiteA, Zd/ZdSetDictBrA: no AU copy, nothing of them is used here).
   RELABEL DATA CHECK (every numeric literal): image / runtime data, each checked on AU: 11571200 = the fake region's size,
   AU AsanW/AFake_iface.FAKESZ (the same value); 112 = sizeof z_stream, 24 / 32 = its next_out / avail_out offsets (AU
   AddrAUo.osz_z_stream 112, o_z_stream__next_out 0x18, o_z_stream__avail_out 0x20; next_in 0x0, avail_in 0x8 as the cells
   here). Layout / model values: 16 (the arena block header), 128 = 16 + 112 (a stream block's least size), 64 (2^64). *)
(* r0 (      ,                 ,           ; G2, the ASan ORIGINAL image; arm 4's own helper text, MINE). UNREAD.
   THE ORIGINAL's EDITION of the patched                (       ), over the mover's Orig twin of it (the patched
   text under the Orig module paths, l.13-221 and l.266-571 kept line for line) with these changes, all in par4A:
   - the call runs in target_run's own frame: sp = s1 = ac_s1 F (the patched text's `ac_sp F + -224` is `ac_s1 F`
     everywhere; one new premise `ac_sp F = ac_s1 F + A_TRF_SIZE`, named EFR, joins two `clear -` lists);
   - THE STATEMENT STARTS AT deflateParams' ENTRY (ra = A4_RET_PARAMS, a0 = s, a1 = the level, a2 = the strategy):
     my Orig A4_segA's a4A_b ends there; the patched a4A_p (the three argument moves) has no original form, so its
     line is gone and the saved registers are all free words;
   - `zs_cursors_of4p` is the patched A4_grdA.zs_cursors_of4, word for word (A4_grdA, the guards' calls, is dead in
     the original; only this cursor lemma of it was cited here).
   THE THREE GUARD PREMISES STAND AS IN THE PATCHED TEXT (flush = false \/ deflate_bad = false ; d2 = false ;
   c1 = false): they are ZdParamsStmtA.deflateParams_stmtA's. In the patched arm the refusal sites gave them; in
   the original THE TOP (A4A) gives them: the first by the dsk_rdi projection (ZdNoGuardU.rdi_deflate_bad_false),
   the other two by the Section hypothesis SD_BLK at one line (board        /       ). This text has no SD_BLK.
   The patched header follows. *)
(*           (               )             D17b/DUA/Tr2/Sp/A4_parLA.v, a LIBRARY text (                         's A_A10
   tops use it; row A_A04's route Pf/A_A04_par Requires it): the CODE-FREE part of the 11-15         D17b/DUA/Sp/A4_parA.v
   (          's relabel e11 base) up to, NOT including, the walk-bound par4A: disj_ofF4p, in_rngs_XoA, call_frame_fkA,
   slot_pay4A, outside_strm4, zs_cursors_of4p, with their 11-15 names, Section hypotheses and statements. Changes:
   the Requires of A4_segA / A4_curA dropped; outside_strm4's proof uses the local outside_ofF4p (= A4_curA's
   outside_ofF4c) instead of A4_curA's. The 11-15 header follows. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader DeflateGz DeflInvBk.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem InitMem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA ZtRepA ZtLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdRepLawsA ZdStmtA ZdDeflRepA ZdParamsStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameA GlobRelroA DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU ZtKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpApiU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU A4_bk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP A_hsiteA A_refileS A_refileOS A_refileA A_refileOA A_ksiteA A_pendGLA A8_tailA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF.
Local Notation wz z := (Z_to_bv 64 z).

Lemma disj_ofF4p : forall W A0 n0, Forall (fun iv : Z * Z => A0 + n0 <= fst iv \/ snd iv <= A0) W -> disjoint_from W A0 n0.
Proof.
  induction W as [|[l h] W IH]; intros A0 n0 H; cbn [disjoint_from]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [cbn in H1; lia| exact (IH _ _ H2)].
Qed.

(** A4_curA's outside_ofF4c (a code-free list lemma), restated under a local name so that this library text needs
    no walk (         ;    ) *)
Lemma outside_ofF4p : forall W x, Forall (fun iv : Z * Z => ~ (fst iv <= x < snd iv)) W -> outside W x.
Proof.
  induction W as [|[l h] W IH]; intros x H; cbn [outside]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [exact H1| exact (IH x H2)].
Qed.

Section Par4A.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBX := (LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation srep_defA := ZdRepA.srep_defA.
  #[local] Abbreviation srep_infA := ZiRepA.srep_infA.
  #[local] Abbreviation trepA := ZtRepA.trepA.
  #[local] Abbreviation tfpA := ZtRepA.tfpA.
  Hypothesis PARAMS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdParamsStmtA.deflateParams_stmtA AI.
  Hypothesis REFILEO : A_refileOS.refile_def_outA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.
  (** r2 (ZdParamsStmtA r2's heap premises): the allocator's laws (FrameShA: a heap block apart from the fake region,
      the fake region's geometry) and the image tables' shadow from glob_shzA (A_ipushA.GS_CK's form) *)
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameShA.frame_hb_a AI.
  Hypothesis FGEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameShA.frame_geo_a AI.
  (* GS_TT r2 (                  ,          ,           FIT       ): GS_ZTAB r2's AHEAP form. trees_tab_shz includes
     the three RELRO static_tree_desc records, whose zero shadow AHEAP gives (AI_rtcells); the instance is
     GlobShzImg2A.gs_ttHeapA *)
  Hypothesis GS_TT : forall L RNG st LB m, AHEAPa L RNG st LB m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz m.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.

  (** r2: the rows fk_keep_out names (the stream's and the output's) lie in strm_XoA *)
  Lemma in_rngs_XoA : forall L pv ds outp oc a,
    MemRel.in_franges (ZdParamsStmtA.strm_rngsA L pv ds ++ [(outp, oc)]) a -> A_refileOS.strm_XoA L pv ds outp oc a.
  Proof.
    intros L pv ds outp oc a. unfold ZdParamsStmtA.strm_rngsA, A_refileOS.strm_XoA, A_refileS.strm_XA.
    cbn [app MemRel.in_franges]. intros [H|H]; [left; left; unfold fp_strmA; lia|].
    assert (G : forall ids, (forall b, In b ids -> In b (def_blksA ds)) ->
               MemRel.in_franges (flat_map (fun b => match L b with Some blk => [(snd (fst blk), snd blk)] | None => [] end)
                                           ids ++ [(outp, oc)]) a ->
               fp_blksA L (def_blksA ds) a \/ outp <= a < outp + oc).
    { induction ids as [|b ids IH]; intros SUB R; cbn [flat_map app MemRel.in_franges] in R.
      - destruct R as [R|[]]. right. lia.
      - revert R. destruct (L b) as [blk|] eqn:E; cbn [app MemRel.in_franges]; intros R.
        + destruct R as [R|R].
          * left. exists b, blk. split; [apply SUB; left; reflexivity|]. split; [exact E|].
            unfold ab3_addr, ab3_size. exact R.
          * apply IH; [intros b' Hb'; apply SUB; right; exact Hb'| exact R].
        + apply IH; [intros b' Hb'; apply SUB; right; exact Hb'| exact R]. }
    destruct (G (def_blksA ds) (fun b Hb => Hb) H) as [X|X]; [left; right; exact X| right; exact X].
  Qed.

  (** r2: a call whose write set also names the fake region and its shadow (ZdParamsStmtA r2's post) keeps every client
      address off X: a live block or the shadow of a live fake frame by fk_keep_out, the rest by munch as in
      A8_tailA.call_frame_okA (the fake region lies below ATOP and apart from the image, its shadow below HighMem) *)
  Lemma call_frame_fkA : forall F RNG s LA LBL m m' (X : Z -> Prop) (W WK : list (Z * Z)) sp,
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_geom (ac_L F) ->
    munch ((W ++ ZdParamsStmtA.fake_ivlsA (ac_L F)) ++ [(ac_lo F, sp)]) m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> X a) W -> ac_lo F <= sp <= ac_sp F ->
    FrameA.fk_keep_out WK (LBa F LA LBL) m m' -> (forall a, MemRel.in_franges WK a -> X a) ->
    forall a, 0 <= a < 2^64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
      m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).
  Proof.
    intros F RNG s LA LBL m m' X W WK sp AOK HP GEO MU WM FW SPS FK WKX a Ha HC NX.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof GEO as (G4096 & GBLK & GTOP & _).
    set (FK0 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F)) in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in GBLK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in GTOP, GBLK.
    assert (F8 : FK0 mod 8 = 0) by (clear - G4096; Z.div_mod_to_equations; lia).
    split; [| intros Y; exact (WM _ Y)].
    assert (NWK : ~ MemRel.in_franges WK a) by (intros R; exact (NX (WKX a R))).
    assert (OW : outside W a).
    { clear - FW NX. induction FW as [|[lo hi] W' H1 _ IH]; cbn [outside]; [exact I|].
      split; [intros R; exact (NX (H1 a R))| exact IH]. }
    (* the munch case: [a] off the fake region, its shadow and the free stack *)
    assert (MUa : ~ (FK0 <= a < FK0 + 11571200) -> ~ (shadow_of FK0 <= a < shadow_of FK0 + 11571200 / 8) ->
                  ~ (ac_lo F <= a < sp) -> m' (Mem.wa a) = m (Mem.wa a)).
    { intros N1 N2 N3. apply MU. rewrite Mem.wa_unsigned by lia.
      apply A8_tailA.outside_appA; [apply A8_tailA.outside_appA; [exact OW|]|].
      - unfold ZdParamsStmtA.fake_ivlsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ. fold FK0.
        cbn [outside]. split; [exact N1| split; [exact N2| exact I]].
      - cbn [outside]. split; [exact N3| exact I]. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr in HC.
    destruct HC as [H|[(iv & Hiv & Hr)|[HB|(a' & Ha' & Ea)]]].
    - (* above sp *)
      apply MUa; [lia| |lia]. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      unfold HIGHMEM_LO in *. clear - H SPS ALO AL GBLK GTOP. Z.div_mod_to_equations. lia.
    - (* the image's client ranges *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as X1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in X1.
      apply MUa; [lia| |lia]. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      clear - Hr X1 GBLK. Z.div_mod_to_equations. lia.
    - (* a live block *)
      exact (FK a Ha NWK (or_introl HB)).
    - (* a shadow byte *)
      destruct Ha' as [STK|[(iv & Hiv & Hr)|FKa]].
      + apply MUa.
        * rewrite Ea. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - STK AH GBLK. Z.div_mod_to_equations. lia.
        * rewrite Ea. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - STK AH GBLK GTOP F8. Z.div_mod_to_equations. lia.
        * rewrite Ea. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          unfold HIGHMEM_LO in *. clear - STK AH ALO AL SPS. Z.div_mod_to_equations. lia.
      + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as X1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as X2.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in X1.
        apply MUa.
        * rewrite Ea. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - Hr X1 X2 GBLK. Z.div_mod_to_equations. lia.
        * rewrite Ea. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - Hr X1 X2 GBLK F8. Z.div_mod_to_equations. lia.
        * rewrite Ea. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          unfold HIGHMEM_LO in *. clear - Hr X1 X2 ALO AL SPS. Z.div_mod_to_equations. lia.
      + apply (FK a Ha NWK). right. exists a'. split; [exact FKa|].
        rewrite Ea. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB. lia.
  Qed.

  (** a K_DEF slot's stream: 16 bytes into a payload block of the library arena (its membership kept) *)
  Lemma slot_pay4A : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (slot : N) (z : zstrm) (ds : deflate_state) (hn pv : Z),
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    exists (p : aptrA) A k, In (p, A, k) (lib_arenaA LA) /\ pv = A + 16 /\ 128 <= k.
  Proof.
    intros F RNG d s m c LA LBL errv slot z ds hn pv MO SLT NTH PWSL.
    pose proof MO as (_ & _ & _ & _ & _ & _ & LR & _). destruct LR as [HA LX].
    pose proof LX as (_ & (_ & SLOTS) & _).
    pose proof (SLOTS (N.to_nat slot) ltac:(lia)) as SR0.
    rewrite <- !nthN_nth in SR0. rewrite NTH, PWSL in SR0.
    unfold slot_repA in SR0. cbn [h_p h_kind h_n] in SR0.
    destruct SR0 as (_ & _ & (blk & INB & EPV & BSZ) & _).
    destruct blk as [[p A] k]. unfold ab3_addr, ab3_size in EPV, BSZ. cbn [fst snd] in EPV, BSZ.
    exists p, A, k. split; [exact (LibRepAP.pay_arenaA_sub _ _ INB)|]. split; [exact EPV| lia].
  Qed.

  (** the outside of a stream's footprint list, piece by piece *)
  Lemma outside_strm4 : forall L pv ds a, ~ (pv <= a < pv + 112) -> ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a ->
    outside (ZdStmtA.strm_ivlsA L pv ds) a.
  Proof.
    intros L pv ds a NS NB. apply outside_ofF4p. constructor; [cbn [fst snd]; exact NS|].
    apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E Ha. apply NB. exists b, blk. cbn [fst snd] in Ha.
    split; [exact Hb|]. split; [exact E| exact Ha].
  Qed.

  (** the patched A4_grdA.zs_cursors_of4, word for word: the three cursor cells as the call's cursor record *)
  Lemma zs_cursors_of4p : forall (m : mem) pv DO oc,
    rw_cells psegs m pv [C8 (wz 0); C4 (wz 0)] -> rw_cells psegs m (pv + 24) [C8 (wz DO)] ->
    rw_cells psegs m (pv + 32) [C4 (wz oc)] -> ZdDeflRepA.zs_cursorsA m pv 0 0 DO oc.
  Proof.
    intros m pv DO oc C0 C24 C32.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m pv [C8 (wz 0)] [C4 (wz 0)])
                  C0) as [X1 X2].
    unfold ZdDeflRepA.zs_cursorsA. rewrite Z.add_0_r. split; [exact X1|]. split; [exact X2|]. split; [exact C24| exact C32].
  Qed.

End Par4A.
