(*                      (                            , helper of             , scope (2);                          ): PROOF of the
   AU site                                   (           , placed; AU_A04's DPAR). Tree path
   D17b/DUAU/Tr2/Sites/deflateParams_siteO_r2_proof.v. Theorem deflateParams_siteO_r2_proof : deflateParams_siteO_r2_stmt LIB HPA
   AI glob_shzA at the concrete instance LIB = LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA,
   HPA = LibRepA.hpA (the form AU_A04's top consumes).
   Route: the placed ASan                (md5                                 ;           /       's par4A, deflateParams' call and the re-file),
   relabelled by relabel_au r14 (its one REVIEW-ZLIB line is the CALL address f_deflateParams: a contract use, no walk) and
   cut to the site by                        par4AU = par4A with the call from sp = ac_sp F (the ASan arm called from
   target_run's frame base ac_sp F; the AU site is an arm-level call at ac_sp F), ra = x1 free (premise bv_unsigned x1 mod 2
   = 0), s1 = x9 free, no frame cells; then THE SITE over par4AU (the cursors from zs_curwA, the post dpar_postA_r2 from
   par4AU's continuation facts). Library part: my AU relabels Sp/A4_parLA, Sp/A_refileOS / A_refileOA, Sp/A_pendGLO.
       copies (sources named at each): outside_ofF4c, la_lbl_neq4 (ASan Pf/A_A04_cur.v l.59 / l.110), slice_subA (ASan
                     l.116);                  is the placed AU                                                     (the
   same statement).
   Section hypotheses (    OK): PARAMS : AU Zd/ZdParamsStmtA.deflateParams_stmtA AI; REFILEO : my AU
   Sp/A_refileOS.refile_def_outA_stmt (closed at the row by my AU Sp/A_refileOA.refile_def_outA); FHB / FGEO : AU
   FrameShA.frame_hb_a / frame_geo_a; GS_TT (AHEAP -> glob_shzA -> trees_tab_shz; at a consumer:          's AU
   Sp/GlobShzImg3A.GS_TT_I, e5d3049a); GS_CK (CkTabsTopA 58d1e977). Symbol plus offset only.
   RELABEL DATA CHECK (every numeric literal; none is an image-data value): 32784 / 16400 / 8208 = the three AU scratch
   blocks (sc_win 32768, sc_out 16384, sc_in 8192, each + the 16-byte arena header): TL3 PROVES them from the AU MemInvAc
   scratch layer by the placed AU                        , so the AU build checks them; 16384 = sc_out's capacity (the
   statement's oc bound); 24 / 32 = z_stream next_out / avail_out (AU AddrAUo.o_z_stream__next_out 0x18,
   o_z_stream__avail_out 0x20; next_in 0x0 / avail_in 0x8 as the cells here; the statement's zs_curwA by name); 16 (the
   slot bound and the arena header), 31 / 64 (2^31, 2^64), 256 (a byte), 32 (bv 32 of fc): model / layout values. *)
(* Modified by Theorem Labs, 2026-12. Normalize the shared output count before splitting the buffer. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A4_parLA.   (* the library part (          32dc0669) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require NoteKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require deflateTune_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import deflateParams_siteO_r2.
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

(**     copy (ASan Pf/A_A04_cur.v l.59) *)
Lemma outside_ofF4c : forall W x, Forall (fun iv : Z * Z => ~ (fst iv <= x < snd iv)) W -> outside W x.
Proof.
  induction W as [|[l h] W IH]; intros x H; cbn [outside]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [exact H1| exact (IH x H2)].
Qed.

(**     copy (ASan Zd/ZdSetDictBrA.v l.116): a slice of a slice *)
Lemma slice_subA : forall RNG (m : mem) A k A' k', ZdStmtA.slice_okA RNG m A k -> A <= A' -> A' + k' <= A + k ->
  ZdStmtA.slice_okA RNG m A' k'.
Proof. intros RNG m A k A' k' H H1 H2 P0 n HP Hn Hn0. apply H; lia. Qed.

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

  (**     copy (ASan Pf/A_A04_cur.v l.110): a library-arena block and an LBL block are two blocks of the heap list *)
  Lemma la_lbl_neq4 : forall L RNG st F LA LBL m b b', AHEAPa L RNG st (LBa F LA LBL) m -> In b LA -> In b' LBL ->
    to_ablock b <> to_ablock b'.
  Proof.
    intros L RNG st F LA LBL m b b' HP Hb Hb'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (E1 : LBa F LA LBL = map to_ablock (ac_lb F ++ LA) ++ (map to_ablock LBL ++ ac_fk F))
      by (unfold LBa; rewrite !map_app, <- !app_assoc; reflexivity).
    rewrite E1 in ND.
    exact (nodup_app_neq _ _ _ _ ND (in_map _ _ _ (in_or_app _ _ _ (or_intror Hb)))
             (in_or_app _ _ _ (or_introl (in_map _ _ _ Hb')))).
  Qed.

  (** r2: the rows fk_keep_out names (the stream's and the output's) lie in strm_XoA *)
  (** THE ORIGINAL: deflateParams(s, level, strategy) from its entry (a4A_b's end) back to A4_RET_PARAMS, the slot
      re-filed with sc_out's payload written; target_run's frame [fr] at ac_sp F rides through *)
  Lemma par4AU : forall (F : actxA) (FR : bvmap 5 word) (fc : bv 32) (RNG : footprint) (d : DS) (s : PStateA) (m : mem)
      (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hn pv lvl strat DO oc : Z)
      (Q : machine_state -> Prop)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    actx_siteA F -> fpA F RNG -> MemInvAc LIB hp AI glob_shzA F RNG d s m c ->
    dinv d -> frm0 fc ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv -> Z.land hn DslZlib.DEF_USED <> 0 ->
    -2^31 <= lvl < 2^31 -> -2^31 <= strat < 2^31 -> 0 <= oc <= 16384 -> 0 <= DO < 2^64 ->
    rw_cells psegs m pv [C8 (wz 0); C4 (wz 0)] -> rw_cells psegs m (pv + 24) [C8 (wz DO)] ->
    rw_cells psegs m (pv + 32) [C4 (wz oc)] -> rw_cells psegs m AddrAU.d_sc_out [C8 (wz DO)] ->
    (ZArmsD.dslp_params_flush ds lvl strat = false
     \/ ZArmsD.dslp_deflate_bad (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds 0 oc Z_BLOCK = false) ->
    ZArmsD.dslp_params_d2 ds lvl strat = false ->
    ZArmsD.dslp_params_c1 ds lvl strat = false ->
    x4 = wz RATP_A -> bv_unsigned x1 mod 2 = 0 ->
    (forall (m' : mem) (fc' : bv 32) (ds' : deflate_state) (zr : ZRet)
            (q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 : word),
       DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds
         {| zc_input := []; zc_avail_out := oc; zc_strm := z |} lvl strat = (ds', zr) ->
       MemInvAc LIB hp AI glob_shzA F RNG (A_refileS.refile_dA d slot (zr_strm zr) ds' hn) s m' c ->
       dinv (A_refileS.refile_dA d slot (zr_strm zr) ds' hn) -> frm0 fc' -> mem_inv psegs m' ->
       presFA AI F (winVA F) m m' ->
       (forall A cs, 0 <= A -> A + Z.of_nat (cells_size cs) <= AddrAU.img_hi -> rw_cells psegs m A cs ->
                     rw_cells psegs m' A cs) ->
       -2^31 <= zr_rc zr < 2^31 ->
       rw_cells psegs m' pv [C8 (wz 0); C4 (wz 0)] ->
       rw_cells psegs m' (pv + 24) [C8 (wz (DO + Z.of_nat (length (zr_output zr))));
                                    C4 (wz (oc - Z.of_nat (length (zr_output zr))))] ->
       bytes_at psegs m' DO (to_bytes (zr_output zr)) -> Z.of_nat (length (zr_output zr)) <= oc ->
       Forall (fun b => 0 <= b < 256) (zr_output zr) ->
       evtF psegs RNG Q
         (MS (mkR x1 (wz (ac_sp F)) x3 x4 q5 q6 q7 x8 x9
                  (wz (zr_rc zr)) q11 q12 q13 q14 q15 q16 q17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                  x27 q28 q29 q30 q31)
             FR (ret_pc x1) fc' None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (wz (ac_sp F)) x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz lvl) (wz strat)
               x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAU.f_deflateParams) fc None m (seg_rom psegs)).
  Proof.
    intros F FR fc RNG d s m c slot z ds hn pv lvl strat DO oc Q x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17
           x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK FP MC DI FC SLT NTH PWSL USED LVR STR OCR DOR
           C0 C24 C32 SCO GRD D2G C1G TPE RA K.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RT & SZ0 & SW & SHZV & GLOB & _).
    fold (LBa F LA LBL) in HP. destruct LR as [HA LX].
    (* r2: the fake region's geometry (FrameShA.frame_geo_a) *)
    pose proof (FGEO _ _ _ _ _ HP) as GEO.
    pose proof GEO as (G4096 & GBLK & GTOP & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ
      in GBLK, GTOP.
    set (L := bmapA (d_blocks d) LBL) in *.
    (* ---- the stream's block (in the library arena) ---- *)
    destruct (A4_parLA.slot_pay4A AI glob_shzA F RNG d s m c LA LBL errv slot z ds hn pv MO SLT NTH PWSL) as (pb & Ab & kb & INLb & EPV & BSZ).
    assert (INLb' : In (pb, Ab, kb) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arenaA _ _ INLb)).
    pose proof (blkA_range AI _ _ _ F LA LBL m (pb, Ab, kb) HP INLb') as (BKb & _ & BTb).
    unfold ab3_addr, ab3_size in BKb, BTb. cbn [fst snd] in BKb, BTb.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BKb.
    (* ---- the scratch layer: sc_out's block (p2, A2, 16400), DO its payload ---- *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                       & S1c & S2c & S3c & S4c & J1 & J2 & J3).
    assert (TL3 : scr_tailA LA = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)])
      by (rewrite ELA; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGLA.scr3_tailA).
    assert (HBO : In (p2, A2, 16400) (scr_tailA LA)) by (rewrite TL3; cbn; tauto).
    assert (INO : In (p2, A2, 16400) LA) by exact (In_scr_tailA _ _ HBO).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact INO)) as (BKo & BSo & BTo).
    unfold ab3_addr, ab3_size in BKo, BSo, BTo. cbn [fst snd] in BKo, BSo, BTo.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKo.
    assert (EO : DO = A2 + 16).
    { pose proof (A_refileOA.C8_detO m _ _ _ SCO (proj1 S2c)) as E.
      apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap, bv_modulus in E.
      change (2 ^ Z.of_N 64) with (2 ^ 64) in E. rewrite !Z.mod_small in E by lia. lia. }
    subst DO.
    (* the output: the first oc bytes of sc_out's payload *)
    pose proof (rw_cells_split_CB psegs m (A2 + 16) [] 16384 j2 [] [Z.to_nat oc; Z.to_nat (16384 - oc)] J2
                  ltac:(cbn [sum_nat]; rewrite Nat.add_0_r, <- Z2Nat.inj_add by lia;
                        replace (oc + (16384 - oc)) with 16384 by lia; reflexivity)) as J2s.
    cbn [mk_CB_cells app] in J2s.
    lazymatch type of J2s with rw_cells _ _ _ (CB _ ?x1 :: CB _ ?x2 :: _) => set (jh := x1) in J2s; set (jt := x2) in J2s end.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (A2 + 16)
                         [CB (Z.to_nat oc) jh] [CB (Z.to_nat (16384 - oc)) jt]) J2s) as [JO _].
    (* the output block apart from every block of the library arena, of LBL and of the arm's list *)
    assert (APO : forall b, In b (ac_lb F ++ lib_arenaA LA ++ LBL) ->
                  ab3_addr b + ab3_size b <= A2 \/ A2 + 16400 <= ab3_addr b).
    { intros b Hb.
      assert (NEb : to_ablock (p2, A2, 16400) <> to_ablock b)
        by (apply (scr_neqA AI _ _ _ F LA LBL m _ _ HP HBO); apply in_or_app; left; apply in_map; exact Hb).
      assert (Hb' : In b (ac_lb F ++ LA ++ LBL)).
      { apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb|].
        apply in_app_or in Hb. destruct Hb as [Hb|Hb]; apply in_or_app; right; apply in_or_app;
          [left; exact (In_lib_arenaA _ _ Hb)| right; exact Hb]. }
      pose proof (blkA_disjoint AI _ _ _ F LA LBL m _ _ HP
                    (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl INO)))))
                    (In_LBa_l _ _ _ _ Hb') NEb) as D.
      destruct b as [[q0 B0] k0].
      cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]
        in D. cbn [fst snd] in D. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    pose proof (APO (pb, Ab, kb) ltac:(apply in_or_app; right; apply in_or_app; left; exact INLb)) as APS.
    unfold ab3_addr, ab3_size in APS. cbn [fst snd] in APS.
    assert (BLB : forall b blk, In b (LibRepA.def_blksA ds) -> L b = Some blk -> In blk LBL)
      by (intros b blk _ E; exact (LibRepAP.bmapA_In _ _ _ _ E)).
    assert (APB : forall a, A2 <= a < A2 + 16400 -> ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a).
    { intros a Ha (b & blk & Hb & E & Ra). pose proof (APO blk ltac:(apply in_or_app; right; apply in_or_app; right;
                                                                         exact (BLB b blk Hb E))) as X. lia. }
    (* ---- the slot's table facts (the library's ztinv) ---- *)
    pose proof LX as (_ & (TR & SLOTS) & _ & _ & SAPT & _ & HL & _ & _ & ZTI & _).
    pose proof ZTI as (_ & _ & DGN & _ & _ & _ & DGX & _ & _ & _ & DHP).
    assert (INE : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite HL; lia).
    assert (EPE : h_p (nth (N.to_nat slot) (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite <- nthN_nth, NTH; reflexivity).
    pose proof (DGN _ z ds INE EPE) as GZ.
    pose proof (DHP _ z ds INE EPE) as DH. pose proof DH as (HDRP & _).
    assert (INC : forall b, In b LA -> In (to_ablock b) (LBa F LA LBL))
      by (intros b Hb; apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact Hb).
    assert (DCFG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.dcfg_okA m).
    { split.
      - intros i Hi. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ m HP i Hi).
      - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobRelroA.cfg_shz_artA m
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ m HP)). }
    (* the stream's footprint: the struct and the state blocks, every one in LBL, above the image, below ATOP *)
    assert (FWL : Forall (fun iv : Z * Z => snd iv <= ATOP /\ AddrAU.img_hi <= fst iv) (ZdStmtA.strm_ivlsA L pv ds)).
    { constructor.
      - cbn [fst snd]. lia.
      - apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. cbn [fst snd].
        pose proof (blkA_range AI _ _ _ F LA LBL m blk HP
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact (BLB b blk Hb E))) as (X1 & _ & X2).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in X1. lia. }
    (* the tables' footprint misses the stream, its blocks, the output with the byte below it, and the free stack *)
    assert (TFA : forall a, 0 <= a < 2^64 -> tfpA (d_t d) LA HA a ->
                  outside (ZdStmtA.strm_ivlsA L pv ds ++ [(A2 + 16 - 1, A2 + 16 + oc); (ac_lo F, ac_sp F)]) a).
    { intros a Ra TA. pose proof (ZtRepLawsA.trepA_fp m (d_t d) LA HA a TR TA) as [IH|(b & Hb & Rb)].
      - unfold ihdr_rangeA in IH. apply A8_tailA.outside_appA.
        + apply outside_ofF4c. eapply Forall_impl; [| exact FWL]. intros [l h] (X1 & X2) X3. cbn [fst snd] in *.
          lia.
        + cbn [outside]. repeat split; try exact I; lia.
      - apply A8_tailA.outside_appA.
        + apply outside_strm4.
          * intros Rs. apply (SAPT (N.to_nat slot) a ltac:(lia)); [rewrite EPE; reflexivity| |exact TA].
            rewrite <- nthN_nth, PWSL. unfold fp_strmA. exact Rs.
          * intros (b' & blk & Hb' & E & Ra'). pose proof (BLB b' blk Hb' E) as INbl.
            assert (NEq : to_ablock b <> to_ablock blk)
              by exact (la_lbl_neq4 _ _ _ F LA LBL m b blk HP (In_lib_arenaA _ _ Hb) INbl).
            pose proof (blkA_disjoint AI _ _ _ F LA LBL m _ _ HP
                          (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (In_lib_arenaA _ _ Hb))))))
                          (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror INbl))))) NEq) as D.
            destruct b as [[q0 B0] k0], blk as [[q1 B1] k1].
            cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D.
            unfold in_ablk3, ab3_addr, ab3_size in *. cbn [fst snd] in *. lia.
        + pose proof (APO b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as X.
          pose proof (blkA_range AI _ _ _ F LA LBL m b HP
                        ltac:(apply in_or_app; right; apply in_or_app; left; exact (In_lib_arenaA _ _ Hb))) as (_ & _ & X2).
          unfold in_ablk3, ab3_addr, ab3_size in *. cbn [outside]. repeat split; try exact I; lia. }
    assert (TRK : forall m' : mem, munch (ZdStmtA.strm_ivlsA L pv ds ++ [(A2 + 16 - 1, A2 + 16 + oc);
                                                                       (ac_lo F, bv_unsigned (wz (ac_sp F)))]) m m' ->
                                    wmono psegs m m' -> trepA m' (d_t d) LA HA).
    { intros m' MU' WM'. rewrite unsigned_lit in MU' by lia.
      apply (ZtRepLawsA.trepA_frame m m' (d_t d) LA HA TR). intros a Ra TA. split; [| apply WM'].
      apply MU'. rewrite Mem.wa_unsigned by lia. exact (TFA a Ra TA). }
    (* ---- PARAMS's premises at the call ---- *)
    destruct (A8_tailA.a8A_callpreA AI glob_shzA F RNG d s m c LA LBL errv HA slot z ds hn pv (ac_sp F)
                ZdParamsStmtA.PARAMS_STACK_A x1 fc AOK FP MO LX SLT NTH PWSL
                ltac:(unfold ZdParamsStmtA.PARAMS_STACK_A; lia)
                ltac:(unfold ARM_STACK_A, ZdParamsStmtA.PARAMS_STACK_A; lia) ltac:(lia)
                ltac:(clear - A32; Z.div_mod_to_equations; lia) RA FC)
      as (SR & ZP & SA & ZF).
    destruct (DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds
                {| zc_input := []; zc_avail_out := oc; zc_strm := z |} lvl strat) as [ds' zr] eqn:ESP.
    (* the original: no segment before the call (a4A_b ends at deflateParams' entry) *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (PARAMS RNG L HA LA (d_t d) m (ac_L F) (psa_m s) (LBa F LA LBL) FR fc) with (lo := ac_lo F) (pv := pv)
        (level := lvl) (strategy := strat) (outp := A2 + 16) (out_cap := oc) (z := z) (ds := ds) (junk := jh).
      - exact SR.
      - exact TR.
      - exact ZP.
      - exact SA.
      - exact ZF.
      - exact DCFG.
      - exact (zs_cursors_of4p m pv (A2 + 16) oc C0 C24 C32).
      - exact JO.
      - lia.
      - lia.
      - lia.
      - rewrite unsigned_lit by lia. left. lia.
      - (* r1: the output buffer's placement (sc_out's payload, an arena block) *)
        unfold amem_rng, SHB, HIGHMEM_LO. pose proof (@ATOP_hi rc) as AH'.
        destruct BKo as [BK1|BK1]; [left| right]; lia.
      - intros a Ha. split; [unfold fp_strmA; lia| apply APB; lia].
      - apply (slice_subA RNG m A2 16400).
        + intros P n X1 X2 X3.
          exact (A_ksiteA.blk_factsK AI _ _ _ _ m p2 A2 16400 P n HP (INC _ INO) X1 X2 X3).
        + lia.
        + lia.
      - exact LVR.
      - exact STR.
      - exact GRD.
      - exact D2G.
      - exact C1G.
      - exact TRK.
      - exact HDRP.
      - intros NZ. destruct GZ as [G0|(HIn & HN1 & HN2)]; [exfalso; exact (NZ G0)|].
        split; [exact HN1| split; [exact HN2| exact (DGX _ z ds INE EPE NZ)]].
      - intros [[pq Aq] kq] Hq P n X1 X2 X3. cbn [fst snd] in X1, X2.
        exact (A_ksiteA.blk_factsK AI _ _ _ _ m pq Aq kq P n HP (INC _ Hq) X1 X2 X3).
      (* ---- r2: the heap premises ---- *)
      - exact HP.
      - (* r3: every live block a client window (ArmFrameA.lb_ablk_LBa: the fake frames from actx_siteA) *)
        pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & _).
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk_LBa AI); [exact HP | exact FKA].
      - pose proof FP as (_ & _ & _ & _ & FAKR & _). exact FAKR.
      - unfold amem_rng, SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ.
        destruct GBLK as [GB|GB]; [left| right]; lia.
      - clear - G4096. Z.div_mod_to_equations. lia.
      - rewrite unsigned_lit by lia. pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & ATP & _). lia.
      - exact ALO.
      - exact TPE.
      - pose proof FP as (FS1 & _). exact FS1.
      - pose proof FP as (_ & FS2 & _). exact FS2.
      - pose proof FP as (_ & _ & FS3 & _). exact FS3.
      - pose proof FP as (_ & _ & _ & FS4 & _). exact FS4.
      - (* the stack's shadow, a sub-window of the arm's *)
        rewrite unsigned_lit by lia. unfold stk_shw in SW |- *.
        apply (ShadowKitA.shw_sub psegs m (ac_sp F - ARM_STACK_A) ARM_STACK_A);
          [unfold ARM_STACK_A; lia | unfold ARM_STACK_A, ZdParamsStmtA.PARAMS_STACK_A; lia
          | unfold ZdParamsStmtA.PARAMS_STACK_A; lia | unfold ZdParamsStmtA.PARAMS_STACK_A; lia
          | unfold ARM_STACK_A; lia | exact SW].
      - exact (GS_TT _ _ _ _ m HP GLOB).
      - exact (GS_CK m GLOB).
      - (* the z_stream's block *)
        exists (to_ablock (pb, Ab, kb)). split; [exact (INC _ (In_lib_arenaA _ _ INLb))|]. cbn. lia.
      - intros b blk Hb E. apply In_LBa_l. apply in_or_app. right. apply in_or_app. right. exact (BLB b blk Hb E).
      - pose proof (FHB _ _ _ _ _ pb Ab kb HP (INC _ (In_lib_arenaA _ _ INLb))) as X.
        unfold ZdParamsStmtA.fake_apartA. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in X |- *.
        lia.
      - intros b [[q B] k] Hb E.
        pose proof (FHB _ _ _ _ _ q B k HP
                      (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror (BLB b _ Hb E))))))) as X.
        unfold ZdParamsStmtA.fake_apartA. cbn [fst snd]. exact X.
      - (* the output's block *)
        right. exists (to_ablock (p2, A2, 16400)). split; [exact (INC _ INO)|]. cbn. lia.
      - (* the output apart from the fake region and from its shadow (the output is application memory) *)
        pose proof (FHB _ _ _ _ _ p2 A2 16400 HP (INC _ INO)) as X.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in X.
        intros a Ha. unfold FrameA.fake_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ.
        cbn [MemRel.in_franges]. intros [R|[R|[]]]; [lia|].
        unfold shadow_of, SHB in R. rewrite Z.shiftr_div_pow2 in R by lia. change (2 ^ 3) with 8 in R.
        unfold HIGHMEM_LO in *. clear - R Ha BKo GBLK GTOP AH OCR. Z.div_mod_to_equations. lia.
      - exact INC.
      - intros [[q B] k] Hq. pose proof (FHB _ _ _ _ _ q B k HP (INC _ Hq)) as X.
        unfold ZdParamsStmtA.fake_apartA. cbn [fst snd]. exact X.
      - intros NZ. destruct GZ as [G0|(HIn & _ & _)]; [exfalso; exact (NZ G0)| exact HIn]. }
    cbv beta. intros ms1 PO. rewrite ESP in PO. cbv beta iota in PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & -> & FC'
                    & RCR & MU & WM & MI' & RT' & ST' & SZ' & SREP' & CUR' & (junk' & OUT') & OLEN & OBY & HDRP' & HP2
                    & FKK).
    rewrite !unsigned_lit in MU, ST' by lia.
    rewrite app_assoc in MU.
    set (W := ZdStmtA.strm_ivlsA L pv ds ++ [(A2 + 16, A2 + 16 + oc)]) in MU.
    (* ---- the re-file (REFILEO) at the same n ---- *)
    assert (FW : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> A_refileOS.strm_XoA L pv ds (A2 + 16) oc a) W).
    { subst W. apply Forall_app. split.
      - constructor.
        + intros a Ha. left. left. unfold LibRepA.fp_strmA. cbn [fst snd] in Ha. lia.
        + apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E a Ha. left. right. exists b, blk. cbn [fst snd] in Ha.
          split; [exact Hb|]. split; [exact E| exact Ha].
      - constructor; [intros a Ha; right; cbn [fst snd] in Ha; lia| constructor]. }
    (* r2: the fake region joined the write set; fk_keep_out and the post's AHEAP carry the arm's memory *)
    pose proof (A4_parLA.call_frame_fkA AI F RNG s LA LBL m m' (A_refileOS.strm_XoA L pv ds (A2 + 16) oc) W
                  (ZdParamsStmtA.strm_rngsA L pv ds ++ [(A2 + 16, oc)]) (ac_sp F) AOK HP GEO MU WM FW
                  ltac:(lia) FKK (in_rngs_XoA L pv ds (A2 + 16) oc)) as FRA.
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m') by exact HP2.
    assert (WIMG : Forall (fun iv : Z * Z => AddrAU.img_hi <= fst iv)
                     ((W ++ ZdParamsStmtA.fake_ivlsA (ac_L F)) ++ [(ac_lo F, ac_sp F)])).
    { subst W. apply Forall_app. split; [apply Forall_app; split; [apply Forall_app; split|]|].
      - eapply Forall_impl; [| exact FWL]. intros iv X. exact (proj2 X).
      - constructor; [cbn [fst]; lia| constructor].
      - unfold ZdParamsStmtA.fake_ivlsA. constructor; [cbn [fst]; lia| constructor; [| constructor]].
        cbn [fst]. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia.
        pose proof (Z.div_pos (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F)) (2 ^ 3) ltac:(lia)
                      ltac:(lia)). lia.
      - constructor; [cbn [fst]; lia| constructor]. }
    assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateTune_siteA_r2_proof.wd_aef_cells_munch _ m m' d AEF MU WM WIMG).
    assert (JO' : exists jo : list byte, rw_cells psegs m' (A2 + 16) [CB (Z.to_nat oc) jo]).
    { exists (to_bytes (zr_output zr) ++ junk').
      unfold ZIface.zlength in OLEN, OUT'.
      pose proof OUT' as [[OW _] _]. cbn in OW.
      eapply ZtRepLawsA.rw_cells_resplitA; [exact OUT'| | |].
      - cbn. unfold to_bytes in OW |- *. rewrite List.length_app. clear - OW OLEN OCR. intuition lia.
      - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
      - cbn [cells_size csize]. unfold to_bytes in OW |- *. rewrite ?List.length_map. clear - OW OLEN OCR.
        intuition lia. }
    assert (EBLK : LibRepA.def_blksA ds' = LibRepA.def_blksA ds).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A4_bk.params_bk _ _ _ _ _ _ _ ESP) as B.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflInvBk.bk in B. injection B as E1 E2 E3 E4 E5 _ _ _.
      unfold LibRepA.def_blksA. rewrite E1, E2, E3, E4, E5. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtKeepD.dparams_gzhead _ _ _ _ _ _ _ ESP) as EGZ.
    assert (DSTEP : ZtInvU.def_hdr_ok (d_t d) hn ds -> ZtInvU.def_hdr_ok (d_t d) hn ds').
    { intros D. apply (A_deffU.dho_used_on _ _ ds ds' D USED HDRP' EGZ).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdHdrpApiU.wr_params_pm
                    (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds
                    {| zc_input := []; zc_avail_out := oc; zc_strm := z |} lvl strat) as Wr.
      rewrite ESP in Wr. cbn [fst] in Wr. exact Wr. }
    destruct (REFILEO F RNG d s m m' c LA LBL errv HA slot z (zr_strm zr) ds ds' hn hn pv (ac_sp F) (A2 + 16) oc
                AOK MO LX DI SLT NTH PWSL SCO ltac:(lia) OCR ltac:(lia) ltac:(lia) FRA JO' HP' AEF' MI' RT' ST' SREP'
                EBLK EGZ DSTEP)
      as (MOr & PR & DIr & _).
    assert (MC' : MemInvAc LIB hp AI glob_shzA F RNG (A_refileS.refile_dA d slot (zr_strm zr) ds' hn) s m' c)
      by (apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG _ s m' c)); exists LA, LBL, errv; exact MOr).
    (* ---- what the continuation reads at m' ---- *)
    assert (IMGK : forall A cs, 0 <= A -> A + Z.of_nat (cells_size cs) <= AddrAU.img_hi -> rw_cells psegs m A cs ->
                                rw_cells psegs m' A cs).
    { intros A0 cs A00 AH0 CC. eapply rw_cells_transport; [exact CC| exact MU| exact WM|].
      apply disj_ofF4p. eapply Forall_impl; [| exact WIMG]. intros iv X. cbv beta in X. left. clear - X AH0. lia. }
    pose proof CUR' as (CN' & CA' & CO' & CAO').
    rewrite Z.add_0_r in CN'.
    assert (C0' : rw_cells psegs m' pv [C8 (wz 0); C4 (wz 0)]).
    { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' pv [C8 (wz 0)] [C4 (wz 0)])).
      split; [exact CN'| exact CA']. }
    assert (C24' : rw_cells psegs m' (pv + 24)
                     [C8 (wz (A2 + 16 + Z.of_nat (length (zr_output zr)))); C4 (wz (oc - Z.of_nat (length (zr_output zr))))]).
    { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' (pv + 24)
                      [C8 (wz (A2 + 16 + Z.of_nat (length (zr_output zr))))] [C4 (wz (oc - Z.of_nat (length (zr_output zr))))])).
      split; [exact CO'|]. change (Z.of_nat (cells_size [C8 (wz (A2 + 16 + Z.of_nat (length (zr_output zr))))])) with 8.
      replace (pv + 24 + 8) with (pv + 32) by lia. exact CAO'. }
    assert (OBA : bytes_at psegs m' (A2 + 16) (to_bytes (zr_output zr))).
    { pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' (A2 + 16)
                           [CB (length (zr_output zr)) (to_bytes (zr_output zr))] _) OUT') as [OQ1 _].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ OQ1) as X.
      cbn [cells_bytes cbytes app] in X. rewrite app_nil_r in X. exact X. }
    exact (K m' fc' ds' zr t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' eq_refl MC' DIr FC' MI' PR IMGK RCR
             C0' C24' OBA OLEN OBY).
  Qed.

  (** THE SITE: deflateParams(strm, level, strategy) from an inlined arm at sp = ac_sp F (par4AU), the slot re-filed *)
  Theorem deflateParams_siteO_r2_proof : deflateParams_siteO_r2_stmt LIB hp AI glob_shzA.
  Proof.
    intros F RNG d s m c slot z ds hnv lvl strat oc sout
           x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MC DI SLT NTH USED SCO CUR SOR OCR LVR STR D2G GRD C1G SZ0 RA FC.
    set (pv := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0) in *.
    destruct CUR as (CN & CA & CO & CAO).
    rewrite Z.add_0_r in CN.
    assert (C0 : rw_cells psegs m pv [C8 (wz 0); C4 (wz 0)]).
    { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m pv [C8 (wz 0)] [C4 (wz 0)])).
      split; [exact CN|]. change (Z.of_nat (cells_size [C8 (wz 0)])) with 8. exact CA. }
    eapply (par4AU F FR fc RNG d s m c slot z ds hnv pv lvl strat sout oc
              (dpar_postA_r2 LIB hp AI glob_shzA F RNG d s m c slot z ds hnv lvl strat oc sout FR x1 x8 x9 x18 x19 x20 x21 x22
                 x23 x24 x25 x26 x27)
              x1 (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
              x28 x29 x30 x31).
    - exact AOK.
    - exact FP.
    - exact MC.
    - exact DI.
    - exact FC.
    - exact SLT.
    - exact NTH.
    - reflexivity.
    - exact USED.
    - lia.
    - lia.
    - lia.
    - exact SOR.
    - exact C0.
    - exact CO.
    - exact CAO.
    - exact SCO.
    - exact GRD.
    - exact D2G.
    - exact C1G.
    - reflexivity.
    - exact RA.
    - intros m' fc' ds' zr q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 ESP MC' DIr FC' MI' PR IMGK RCR
             C0' C24' OBA OLEN OBY.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      unfold dpar_postA_r2. rewrite ESP. cbv beta iota zeta.
      exists q5, q6, q7, q11, q12, q13, q14, q15, q16, q17, q28, q29, q30, q31, fc', m'.
      split; [reflexivity|]. split; [exact FC'|]. split; [exact RCR|].
      split; [exact MC'|]. split; [exact DIr|].
      apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' pv [C8 (wz 0)] [C4 (wz 0)])) in C0' as [CN' CA'].
      apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' (pv + 24)
                [C8 (wz (sout + Z.of_nat (length (zr_output zr))))]
                [C4 (wz (oc - Z.of_nat (length (zr_output zr))))])) in C24' as [CO' CAO'].
      change (Z.of_nat (cells_size [C8 (wz 0)])) with 8 in CA'.
      change (Z.of_nat (cells_size [C8 (wz (sout + Z.of_nat (length (zr_output zr))))])) with 8 in CAO'.
      replace (pv + 24 + 8) with (pv + 32) in CAO' by lia.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength.
      split.
      { unfold zs_curwA. split; [rewrite Z.add_0_r; exact CN'|]. split; [exact CA'|]. split; [exact CO'| exact CAO']. }
      split; [lia|]. split; [exact OBY|]. split; [exact OBA|].
      split; [| exact PR].
      apply IMGK; [vm_compute; intro HH; discriminate HH| vm_compute; intro HH; discriminate HH| exact SCO].
  Qed.
End Par4A.
