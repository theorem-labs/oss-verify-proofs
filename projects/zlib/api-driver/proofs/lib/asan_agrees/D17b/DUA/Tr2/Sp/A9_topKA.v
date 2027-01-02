(*                     (row A_A09, SECOND WRITER on           's word          ; split agreed with                 ): THE r2
   RE-STATEMENT of A9_topKA over the r2 walk Sp/A9_segA (         , published         ). Base:          's retarget
            (frozen in                              ) of 11-15         D17b/DUA/Sp/A9_topKA.v (md5
                                   ); the r2 ASan pin (api r2         , ASan         , lps         ); names kept (   (c)).
   Row A_A09's calls (pending, reset, the hset scan). A walk-internal lemma: A9_topA (         ) uses p9_callsA.
   Its statement = a09/drafts/callsA.stmt md5          (                        ,                    ), word for word.
   HEADER MAP (11-15 -> r2; target_run + offset only; the walk's own map: A9_segA l.10-20): at deflatePending's entry
   (ra = + 0x1e68) a4 = FB + 192 (new), s6 = SHB, s7 = shadow_of FB, s8 = 2 (the rc preset; 11-15: s6), s9 = V + 576,
   s10 = V, s11 = V + 192 (11-15: a4 free, s7 shadow, s8 SHB, s9 1, s10 free, s11 V); l1's address in the frame word 240
   (aflo_cells word 30; 11-15: 232); the scan pointer &h[0].n = V + 208 in the frame word 192 (word 24; 11-15: 176,
   word 22); the clamp entry + 0x5660 (A_T_CLAMP; 11-15: + 0x58e8).
   CHANGED STATEMENT (old -> new), p9_callsA: binders s10 and y14 dropped; `arm_clampQA .. s0 s10` -> `.. s0`
   (A_tr_closeA l.491); its machine state = A9_topZA.arm9_headA's continuation word for word (`.. y13 y14 ..` -> `.. y13
   (wz (FB + 192)) ..`; `.. (wz 2) (wz shadow) (wz SHB) (wz 1) s10 (wz V) ..` -> `.. (wz SHB) (wz shadow) (wz 2) (wz (V +
   576)) (wz V) (wz (V + 192)) ..`). No premise added or removed. PROOF (r2 edits): the intros; C240 (word 30) for q9_pend;
   C192_8 (word 24) for q9_reset; the r2 calls of A9_topJA.p9_joinA / p9_exitA (no s10). *)
(*                   (G2 piece 4): ARM 9 [def_prime] OF THE ORIGINAL ASan IMAGE (dsl_step inlined in target_run),
   THE CALLS, at the CONCRETE representation: [p9_callsA] = the continuation premise [KZ] of the head
   (A9_topZA.arm9_headA), word for word: from deflatePending's entry (a stream in hand, the two locals in scope) to
   the clamp entry:
     the first deflatePending by A_locCallA.pend_locA ; q9_pend (the handle's DEF_USED bit in the out slot ; the
     pending count) ; then
       neither: the join at once (A9_topJA.p9_joinA with Dcur = d3) ;
       DEF_USED or pending output: deflateReset (RESET) with the slot re-filed (REFILE, at any name the table
       invariant allows: [RFL]) ; q9_reset ;
         rc != 0: the model stores the reset stream back under the OLD name and is SKIP: the exit
           (A9_topJA.p9_exitA with r = DSL_SKIP, the invariant at the re-filed D-state) ;
         rc == 0: the inlined dsl_hset at the name hn & ~DEF_USED: my code-free halves A_hsetGA.hset_factsA /
           hset_storeA around arm 9's own walks (A9_segA.hset_loop9o, q9_found) ; then the join with
           Dcur = the D-state re-filed at the new name.
   The pattern is the patched DUA/Sp/A9_dprimeA.v l.2068-2434 at the original's code (sp = s1 = ac_s1 F ; the
   locals are target_run's own, opened out of afkA by the head). UNREAD. Every proof ends in Qed; no stand-in declarations. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader ZApiMisc.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem Nodes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit Callee6a FrameA Segs6a FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_notecntL A10_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_nsiteSo A_rsiteSo RelroLawsA A_zallocA A_hsiteS A_hsiteA A_nsiteS A_rsiteS A_copyTA A8_tailA A_libfullA A_refileA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A10_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ATopKitA ASegKitA A_tr_tailA A_tr_closeA ASpKitS ASpPres AFrameWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inllwA A_inlrdS A38_kitA.   (*            A11_segA / A11_modelA dropped (nothing cited;                 ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_leavesA A4_ubA.                (* r4 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ArmKit25A LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdStmtA ZdStmt2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateApi2 Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A9_dlemA.   (* r4: the note's line (image-free lemmas of it) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A11_topCA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A9_segA A9_modelA A_locCallA A_refileS A_hsetGA A9_topJA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Api14 DeflInvBk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require A9_lem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsDef2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA GlobRelroA.

Section P9K.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBX := (LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis PEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePending_stmtA.
  Hypothesis RESET : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflateReset_stmtA.
  Hypothesis PRIME : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePrime_stmtA.
  Hypothesis REFILE : A_refileS.refile_defA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA hp AI glob_shzA.
  Hypothesis NSITE : A_nsiteSo.note_siteAo_stmt LIB hp AI glob_shzA.

  Lemma p9_callsA : forall (F : actxA) (RNG RNG1 : footprint) (m mZ m5 : mem) (d d1 d3 : DS) (s1 : PStateA)
      (c1 c3 : vmc) (LA LBL : list ablk3) (errv : word) (T : atrsA) (X : ascrA) (sn st h2 : word) (fsv : list cell)
      (slot : N) (hn : Z) (z : zstrm) (ds : deflate_state) (pv b0 b1 b2 : Z) (s0 : word)
      (FR3 : bvmap 5 word) (fc3 : bv 32) (y5 y6 y7 y13 y15 y16 y17 y28 y29 y30 y31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> cells_size fsv = 104%nat -> arm_room d ->
    0 < zlength (d_prog d) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG1 -> fpA F RNG1 ->
    presFA AI F (winVA F) m mZ -> mf 6 d d1 -> dinv d1 ->
    A_inlrdS.axWA LIB hp AI glob_shzA (winArmA F) F RNG1 mZ d1 d1 LA LBL (pws c1) (ac_s1 F)
      (aframe_cells (ac_fr F) T (AFrameWA.ascr_set424 X (Z.of_N 9%N)) (wz hn) sn st h2 fsv) 0 d3 s1 m5 c3 [] errv ->
    A_inllwA.loc_rest2A (ac_fr F) 144 4 18 160 4 20 m5 ->
    rw_cells psegs m5 (Z.shiftr (ac_fr F) 3 + SHB + 22) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs m5 (Z.shiftr (ac_fr F) 3 + SHB + 24) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs m5 (ac_fr F + 176) [C4 (wz 0)] -> rw_cells psegs m5 (ac_fr F + 192) [C4 (wz 0)] ->
    (slot < 16)%N -> nthN slot (d_h d1) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c1) 0 = pv -> 0 < pv < 2^64 -> 0 <= hn < 2^64 ->
    0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    frm0 fc3 -> mv_h c3 = mv_h c1 ->
    implMDA RNG1 (A9_modelA.p9A_someM slot hn z ds (Z.to_N b0 mod 18)%N (b1 + 256 * b2) d3) s1
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 9%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
      (MS (mkR (wz A9_segA.A9_RET_PEND) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F))
               (wz pv) (wz (ac_fr F + 176)) (wz (ac_fr F + 192)) y13 (wz (ac_fr F + 192)) y15 y16 y17
               (wz pv) (wz (b0 mod 18)) (wz b1) (wz (b2 * 256)) (wz SHB) (wz (Z.shiftr (ac_fr F) 3 + SHB)) (wz 2)
               (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) y28 y29 y30 y31)
          FR3 (wz AddrA.f_deflatePending) fc3 None m5 (seg_rom psegs)).
  Proof.
    intros F RNG RNG1 m mZ m5 d d1 d3 s1 c1 c3 LA LBL errv T X sn st h2 fsv slot hn z ds pv b0 b1 b2 s0 FR3 fc3
           y5 y6 y7 y13 y15 y16 y17 y28 y29 y30 y31
           AOK ESP FP FSV ROOM PLP FPK1 FP1 PRZ MF6 DI1 AX REST5 S22 S24 CLP CLB SLT NTH PWSL PVR HNR B0R B1R B2R FC3 MVH.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INBF & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF32 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (LAY : (ac_lo F + (ARM_STACK_A - 704) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
                  /\ (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) /\ V_A F + VSIZE <= ac_lo F)
      by (eapply A38_kitA.layout38A; eassumption).
    destruct LAY as ((S1a & S1b & S1c & S1d) & (FBa & FBb) & VLO). unfold ARM_STACK_A in S1a.   (* r2: ARM_STACK_A is an atom to lia *)
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (FWIN : (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= 2147446784)
                   \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1128 <= ATOP)).
    { clear - FKF FS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF. lia. }
    assert (AMB : amem_rng (ac_fr F) 512) by (clear - FWIN AH; unfold amem_rng, SHB, HIGHMEM_LO; lia).
    assert (SHDs : Z.shiftr (ac_fr F) 3 = ac_fr F / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (SHD : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply shadow_of_div.
    assert (IH : AddrA.img_hi <= AddrA.img_hi) by lia.   (*           r2: 11-15's IH is false on r2; kept trivial *)
    pose proof FP1 as (FSTK1 & FSTKS1 & FIMG1 & FIMGS1 & FAKR1 & FV1 & FVS1 & FFR1 & FFRS1).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    set (X9 := AFrameWA.ascr_set424 X (Z.of_N 9%N)) in *.
    pose proof AX as (MO & FRM & FSZ & SPL & PR & EH & ET & EB & EA & MF3 & DI3 & PWS3 & LR & ABO). cbn [app] in MO.
    assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |})
      by (rewrite EH; exact NTH).
    assert (PWSL3 : nthN slot (pws c3) 0 = pv) by (rewrite PWS3; exact PWSL).
    assert (MFT : mfA (6 + 0) d d3)
      by (eapply A8_axA.mfA_trans; [exact (A_libfullA.mfA_of_mf8 6 d d1 MF6)| exact MF3| lia| lia]).
    pose proof (ATopKitA.mf_of_mfA _ _ _ MFT) as MFm.
    assert (PLP3 : 0 < zlength (d_prog d3)) by (rewrite (mfa_prog _ _ _ MFT); exact PLP).
    assert (PR0_5 : presFA AI F (winArmA F) m m5).
    { eapply (A_hsiteA.presFA_transA AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PRZ| exact WVA]|].
      exact PR. }
    assert (RL1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_fr F + 176) 4)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia]).
    assert (RSH : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (shadow_of (ac_fr F)) 64)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS1| lia| lia]).
    assert (RLP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_fr F + 8 * 22) 4)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia]).
    assert (RLB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_fr F + 8 * 24) 4)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia]).
    assert (U22 : u8ro psegs m5 (shadow_of (ac_fr F) + 22) [Z_to_bv 8 4]).
    { pose proof S22 as [[_ B22] _]. cbn [cells_bytes cbytes] in B22. rewrite app_nil_r in B22. exact B22. }
    assert (U24 : u8ro psegs m5 (shadow_of (ac_fr F) + 24) [Z_to_bv 8 4]).
    { pose proof S24 as [[_ B24] _]. cbn [cells_bytes cbytes] in B24. rewrite app_nil_r in B24. exact B24. }
    assert (MAP5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m5 (shadow_of (ac_fr F) + 4) 56)
      by (apply (A9_topJA.shmap9 (ac_fr F) m5 _ _
                   ltac:(rewrite SHD; unfold SHB; clear - FBa IH; Z.div_mod_to_equations; lia) REST5 S22 S24)).
    (* ==== deflatePending(s, &l1, &l2) (A_locCallA.pend_locA) ==== *)
    eapply (A_locCallA.pend_locA AI glob_shzA GS_FRAME ACI_FILE ACI_BUF PEND
              (A9_modelA.p9A_someM slot hn z ds (Z.to_N b0 mod 18)%N (b1 + 256 * b2))
              F RNG1 m5 d3 s1 c3 LA LBL errv (aframe_cells (ac_fr F) T X9 (wz hn) sn st h2 fsv) slot hn pv
              (ac_fr F + 176) (ac_fr F + 192) A9_segA.A9_RET_PEND z ds (wz 0) (wz 0) _ FR3 fc3);
      [ exact MO | exact FRM
      | rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X9 (wz hn) sn st h2 fsv FSV); clear - ESPn; lia
      | exact AOK | exact ESP | exact FP1 | lia | lia | lia
      | clear - FR32; Z.div_mod_to_equations; lia | clear - FR32; Z.div_mod_to_equations; lia
      | exact CLP | exact CLB
      | exact (A11_topCA.loc_slice11 RNG1 m5 (ac_fr F) 22 FR32 AMB ltac:(lia) eq_refl U22 MAP5 RLP RSH)
      | exact (A11_topCA.loc_slice11 RNG1 m5 (ac_fr F) 24 FR32 AMB ltac:(lia) eq_refl U24 MAP5 RLB RSH)
      | exact SLT | exact NTH3 | exact PWSL3 | exact PVR
      | unfold A9_segA.A9_RET_PEND; cbn; lia | vm_compute; reflexivity | exact FC3 | ].
    intros m7 prc0 pend0 pb0 LA7 LBL7 errv7 fc7 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
           EPD0 MO7 FRM7 PR57 KX7 CLP7 CLB7 PRC0R PD0R PB0R FC7.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A9_dlemA.pend_cells ds prc0 pend0 pb0 EPD0) as [PCe BCe].
    rewrite PCe in CLP7. rewrite BCe in CLB7.
    assert (REST7 : A_inllwA.loc_rest2A (ac_fr F) 144 4 18 160 4 20 m7) by exact (A9_topJA.rest_ride9 (ac_fr F) m5 m7 KX7 REST5).
    assert (S22_7 : rw_cells psegs m7 (Z.shiftr (ac_fr F) 3 + SHB + 22) [C1 (Z_to_bv 8 4)])
      by (apply (A11_topCA.sh_ride11 (ac_fr F) m5 m7 _ 22 ltac:(intros a Ha; apply KX7; right; lia) S22)).
    assert (S24_7 : rw_cells psegs m7 (Z.shiftr (ac_fr F) 3 + SHB + 24) [C1 (Z_to_bv 8 4)])
      by (apply (A11_topCA.sh_ride11 (ac_fr F) m5 m7 _ 24 ltac:(intros a Ha; apply KX7; right; lia) S24)).
    assert (PR0_7 : presFA AI F (winArmA F) m m7)
      by (eapply (A_hsiteA.presFA_transA AI F); [exact PR0_5| exact PR57]).
    pose proof MO7 as (V7 & REL7 & WF7 & CH7 & SCR7 & HP7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37 & ERR7
                       & SPC7 & MI7 & STK7 & AUX7 & RT7 & SZS7 & SW7 & SZV7 & GS7 & VH7 & PEN7).
    fold (LBa F LA7 LBL7) in HP7.
    destruct (A11_topCA.q11_slotA m7 d3 (pws c3) LA7 LBL7 slot hn z ds pv LR7 SLT NTH3 PWSL3)
      as (HAq & zb & INzb & EPV & ZSZ & _).
    destruct LR7 as (HA7 & LX7).
    pose proof LX7 as (_ & _ & _ & _ & _ & _ & HL7 & _ & _ & ZTI7 & _).
    (* the slot's DEF facts (the table invariant): no DEF_USED -> INIT or GZIP (for Prime's status) *)
    assert (DHO0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtInvU.def_hdr_ok (d_t d3) hn ds).
    { pose proof (A_copyTA.ztinv_slotA d3 (N.to_nat slot) ZTI7 ltac:(rewrite HL7; lia)) as OK.
      rewrite <- nthN_nth, NTH3 in OK. exact (proj2 OK). }
    (* ---- the frame's words the pieces read at m7 ---- *)
    pose proof FRM7 as FRM7u. unfold aframe_cells in FRM7u.
    assert (C568 : rw_cells psegs m7 (ac_s1 F + 568) [C8 (wz hn)])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 71 FRM7u)).
    (* r2 (        ): l1's address in the frame word 240 (aflo_cells word 30; 11-15: 232, word 29) *)
    assert (C240 : rw_cells psegs m7 (ac_s1 F + 240) [C8 (wz (ac_fr F + 176))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 30 FRM7u)).
    assert (RST : forall o, 0 <= o -> o + 8 <= 672 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_s1 F + o) 8)
      by (intros o O1 O2; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub;
          [exact FSTK1| unfold ARM_STACK_A in *; lia| lia]).
    (* ==== q9_pend: DEF_USED || pend != 0 -> deflateReset | the join ==== *)
    apply A_zallocA.implMDA_prefix.
    eapply (A9_segA.q9_pend FR3 fc7 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m7 pv hn pend0);
      [ lia | lia | exact HNR | exact PD0R | exact AMB | exact (ASegKitA.c8_cb8S _ _ _ _ C568) | exact C240 | exact CLP7
      | exact (RST 568 ltac:(lia) ltac:(lia)) | exact (RST 240 ltac:(lia) ltac:(lia)) | exact RL1 | | ].
    - (* ===== neither: straight to the join ===== *)
      intros U0 P0 yJ10.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      assert (CF : (negb (Z.land hn DEF_USED =? 0) || negb (pend0 =? 0))%bool = false)
        by (unfold DEF_USED; rewrite U0, P0; reflexivity).
      unfold A9_modelA.p9A_someM. cbv beta zeta. rewrite EPD0. cbv beta iota zeta. rewrite CF. cbv beta iota zeta.
      rewrite Z.eqb_refl. cbn [negb]. cbv beta iota zeta.
      eapply (A9_topJA.p9_joinA AI glob_shzA GS_FRAME ACI_FILE ACI_BUF PEND PRIME REFILE NSITE
                F RNG RNG1 m m7 d d3 d3 s1 c3 LA7 LBL7 errv7 T X9 (wz hn) sn st h2 fsv slot hn pv b0 b1 b2 (6 + 0) z ds
                (wz pend0) (wz pb0) s0 FR3 fc7);
        [ exact AOK | exact ESP | exact FP | exact FPK1 | exact FSV | exact MO7 | exact DI3 | exact FRM7 | reflexivity
        | exact PR0_7 | exact REST7 | exact S22_7 | exact S24_7 | exact CLP7 | exact CLB7 | exact SLT | exact NTH3
        | exact PWSL3 | intros e; reflexivity | exact MFT | lia | exact ROOM | exact PVR | exact HNR | exact B0R
        | exact B1R | exact B2R
        | intros CHK; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.A9_lem.pend_check14 ds prc0 pend0 pb0 EPD0 CHK P0)
        | intros _; exact (proj2 (proj2 DHO0) U0)
        | exact FC7 ].
    - (* ===== DEF_USED or pending output: deflateReset ===== *)
      intros NR.
      assert (CT : (negb (Z.land hn DEF_USED =? 0) || negb (pend0 =? 0))%bool = true).
      { unfold DEF_USED. destruct NR as [N1|N1]; [rewrite (proj2 (Z.eqb_neq _ _) N1); reflexivity|].
        rewrite (proj2 (Z.eqb_neq _ _) N1). apply orb_true_r. }
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:ER.
      pose proof (A8_tailA.a8A_callpreA AI glob_shzA F RNG1 d3 s1 m7 c3 LA7 LBL7 errv7 HA7 slot z ds hn pv
                    (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.RESET_STACK_A
                    (wz A9_segA.A9_RET_RESET) fc7 AOKs FP1 MO7 LX7 SLT NTH3 PWSL3
                    ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.RESET_STACK_A,
                            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.RESETKEEP_STACK_A; lia)
                    ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.RESET_STACK_A,
                            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.RESETKEEP_STACK_A; clear - ESPn; lia)
                    ltac:(clear - ESPn; lia)
                    ltac:(clear - A32 ESPn; Z.div_mod_to_equations; lia) ltac:(vm_compute; reflexivity) FC7)
        as (SR7 & ZP7 & SA7 & ZF7).
      assert (DCFG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.DeflPremA.dcfg_okA m7).
      { split.
        - intros i Hi. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ m7 HP7 i Hi).
        - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobRelroA.cfg_shz_artA m7
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ m7 HP7)). }
      (* ==== deflateReset(s) (RESET) ==== *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
      { eapply (RESET RNG1 (bmapA (d_blocks d3) LBL7) HA7 m7 FR3 fc7) with (lo := ac_lo F) (pv := pv) (z := z) (ds := ds);
          [ exact SR7 | exact ZP7 | exact SA7 | exact ZF7 | exact DCFG ]. }
      cbv beta. intros ms8 PO8. rewrite ER in PO8. cbv beta iota in PO8.
      destruct PO8 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & fc8 & m8
                       & -> & FRM8 & RCR8 & MU78 & WM78 & MI8 & RT8 & ST8 & SZ8 & SREP8).
      rewrite (unsigned_lit (ac_s1 F)) in MU78, ST8 by (clear - S1b S1d; lia).
      set (L1 := bmapA (d_blocks d3) LBL7) in *.
      (* ---- the call's write set: the stream's z_stream and blocks, the free stack below s1 ---- *)
      assert (INzbL : In zb LA7) by (apply A_refileA.pay_arena_InA; exact INzb).
      assert (BLK1 : forall b blk, In b (def_blksA ds) -> L1 b = Some blk -> In blk LBL7)
        by (intros b blk _ E; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E)).
      assert (FW1 : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> A_refileS.strm_XA L1 pv ds a)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.strm_ivlsA L1 pv ds)).
      { constructor.
        - intros a Ha. left. unfold fp_strmA. cbn [fst snd] in Ha. lia.
        - apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E a Ha. right. exists b, blk. cbn [fst snd] in Ha.
          split; [exact Hb|]. split; [exact E| exact Ha]. }
      assert (FWB : Forall (fun iv : Z * Z => exists b, In b (LA7 ++ LBL7) /\ ab3_addr b <= fst iv
                                               /\ snd iv <= ab3_addr b + ab3_size b)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.strm_ivlsA L1 pv ds)).
      { constructor.
        - exists zb. split; [apply in_or_app; left; exact INzbL| cbn [fst snd]; lia].
        - apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. exists blk.
          split; [apply in_or_app; right; exact (BLK1 b blk Hb E)| cbn [fst snd]; lia]. }
      assert (FWL : Forall (fun iv : Z * Z => snd iv <= ATOP /\ AddrA.img_hi <= fst iv)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.strm_ivlsA L1 pv ds)).
      { constructor.
        - cbn [fst snd].
          pose proof (blkA_range AI _ _ _ F LA7 LBL7 m7 zb HP7
                        ltac:(apply in_or_app; right; apply in_or_app; left; exact INzbL)) as (Xa & _ & Xb).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in Xa. clear - Xa Xb EPV ZSZ. lia.
        - apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. cbn [fst snd].
          pose proof (blkA_range AI _ _ _ F LA7 LBL7 m7 blk HP7
                        ltac:(apply in_or_app; right; apply in_or_app; right; exact (BLK1 b blk Hb E))) as (Xa & _ & Xb).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in Xa. clear - Xa Xb. lia. }
      pose proof (A8_tailA.call_frame_okA AI F RNG1 s1 LA7 LBL7 m7 m8 _ _ (ac_s1 F) AOKs HP7 MU78 WM78 FW1
                    ltac:(clear - ESPn; lia)) as ZPC.
      pose proof (A8_tailA.call_heapA AI F RNG1 s1 LA7 LBL7 m7 m8 _ (ac_s1 F) AOKs HP7 MU78 WM78 FWB
                    ltac:(clear - S1a ESPn; lia)) as HP8.
      assert (AEF8 : aef_cells psegs PAEF_BLOCK PAEF_EXT m8 d3).
      { eapply (ATopKitA.aef_cells_munchNA _ m7 m8 d3 AEF7 MU78 WM78).
        apply Forall_app. split; [eapply Forall_impl; [| exact FWL]; intros iv Xa; exact (proj2 Xa)|].
        constructor; [cbn [fst snd]; clear - S1c FBa FBb IH; lia| constructor]. }
      (* ---- the slot re-filed (REFILE), at any name the table invariant allows ---- *)
      assert (EBLK : def_blksA dsr = def_blksA ds).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsDef2.reset_bk true ds (mkZCall [] 0 z) dsr zr ER) as Bk.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflInvBk.bk in Bk. injection Bk as E1 E2 E3 E4 E5 _ _ _.
        unfold def_blksA. rewrite E1, E2, E3, E4, E5. reflexivity. }
      assert (DSH0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtInvU.def_hdr_ok (d_t d3) hn ds ->
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtInvU.def_hdr_ok (d_t d3) hn dsr).
      { intros Dh. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.A_deffU.dho_reset_m _ _ ds (mkZCall [] 0 z) Dh) as Xh.
        rewrite ER in Xh. exact Xh. }
      assert (RFL : forall hnL, (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtInvU.def_hdr_ok (d_t d3) hn ds ->
                                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtInvU.def_hdr_ok (d_t d3) hnL dsr) ->
                MemInvAo (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 (A_refileS.refile_dA d3 slot (zr_strm zr) dsr hnL) ps0 LA0 LBL0)
                  hp AI glob_shzA F RNG1 (A_refileS.refile_dA d3 slot (zr_strm zr) dsr hn) s1 m8 c3 LA7 LBL7 errv7
                /\ presFA AI F (winVA F) m7 m8 /\ dinv (A_refileS.refile_dA d3 slot (zr_strm zr) dsr hn)
                /\ LIBX m8 (A_refileS.refile_dA d3 slot (zr_strm zr) dsr hnL) (pws c3) LA7 LBL7 HA7).
      { intros hnL DSH.
        apply (REFILE F RNG1 d3 s1 m7 m8 c3 LA7 LBL7 errv7 HA7 slot z (zr_strm zr) ds dsr hn hnL pv (ac_s1 F)
                 AOKs MO7 LX7 DI3 SLT NTH3 PWSL3 ltac:(clear - S1a; lia) ltac:(clear - ESPn; lia)
                 ZPC HP8 AEF8 MI8 RT8 ST8 SREP8 EBLK
                 ltac:(pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.A_deffU.reset_m_gzhead ds (mkZCall [] 0 z)) as Xg;
                       rewrite ER in Xg; exact Xg)).
        exact DSH. }
      destruct (RFL hn DSH0) as (MO8 & PR78 & DI8 & LX8).
      (* ---- what the call kept: target_run's frame, the locals (outside V's window) ---- *)
      assert (FRM8c : rw_cells psegs m8 (ac_s1 F) (aframe_cells (ac_fr F) T X9 (wz hn) sn st h2 fsv)).
      { apply (A4_ubA.aframe_keep4A F T X9 (wz hn) sn st h2 fsv _ m7 m8 FSV FRM7 MU78 WM78).
        apply A8_axA.disjoint_from_ForallA. apply Forall_app. split.
        - eapply Forall_impl; [| exact FWL]. intros iv (Xa & Xb). right. clear - Xa S1a S1c. lia.
        - constructor; [cbn [fst snd]; right; lia| constructor]. }
      assert (REST8 : A_inllwA.loc_rest2A (ac_fr F) 144 4 18 160 4 20 m8)
        by exact (A_inllwA.loc_rest2_keepVA AI F 144%nat 4%nat 18%nat 160%nat 4%nat 20%nat m7 m8 AOKs
                    ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) ltac:(lia) PR78 REST7).
      assert (S22_8 : rw_cells psegs m8 (Z.shiftr (ac_fr F) 3 + SHB + 22) [C1 (Z_to_bv 8 4)]).
      { apply (A_inllwA.lw_keepVA AI F m7 m8 _ _ AOKs PR78 S22_7). right.
        unfold shadow_of, A_FK_LSH_LO, A_FK_LSH_HI. cbn [cells_size csize]. lia. }
      assert (S24_8 : rw_cells psegs m8 (Z.shiftr (ac_fr F) 3 + SHB + 24) [C1 (Z_to_bv 8 4)]).
      { apply (A_inllwA.lw_keepVA AI F m7 m8 _ _ AOKs PR78 S24_7). right.
        unfold shadow_of, A_FK_LSH_LO, A_FK_LSH_HI. cbn [cells_size csize]. lia. }
      assert (CLP8 : rw_cells psegs m8 (ac_fr F + 176) [C4 (wz pend0)]).
      { apply (A_inllwA.lw_keepVA AI F m7 m8 _ _ AOKs PR78 CLP7). left.
        unfold A_FK_LOC, V_A, A_V_OFF. cbn [cells_size csize]. lia. }
      assert (CLB8 : rw_cells psegs m8 (ac_fr F + 192) [C4 (wz pb0)]).
      { apply (A_inllwA.lw_keepVA AI F m7 m8 _ _ AOKs PR78 CLB7). left.
        unfold A_FK_LOC, V_A, A_V_OFF. cbn [cells_size csize]. lia. }
      assert (PR0_8 : presFA AI F (winArmA F) m m8).
      { eapply (A_hsiteA.presFA_transA AI F); [exact PR0_7|].
        eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR78| exact WVA]. }
      assert (NTH8 : nthN slot (d_h (A_refileS.refile_dA d3 slot (zr_strm zr) dsr hn)) h_empty
                     = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hn |}).
      { unfold A_refileS.refile_dA. rewrite A_hsiteA.d_h_sd_hA. apply A_hsiteA.nthN_set_nthN_sameA. rewrite HL7. lia. }
      assert (MF8 : mf (6 + 0) d (A_refileS.refile_dA d3 slot (zr_strm zr) dsr hn)).
      { replace (6 + 0) with (6 + 0 + 0) by reflexivity. unfold A_refileS.refile_dA.
        eapply mf_trans; [exact MFm| exact (ArmKitM2A.hstore_mf0 _ _ _ _ MFm)| lia| lia]. }
      pose proof FRM8c as FRM8u. unfold aframe_cells in FRM8u.
      assert (C568_8 : rw_cells psegs m8 (ac_s1 F + 568) [C8 (wz hn)])
        by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 71 FRM8u)).
      (* r2 (        ): the scan pointer &h[0].n = V + 208 in the frame word 192 (aflo_cells word 24; 11-15: 176) *)
      assert (C192_8 : rw_cells psegs m8 (ac_s1 F + 192) [C8 (wz (V_A F + 208))])
        by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 24 FRM8u)).
      (* ==== q9_reset: rc != 0 -> the tail | the inlined dsl_hset ==== *)
      rewrite <- (ASegKitA.wz_modS (zr_rc zr)).
      assert (RCR8' : 0 <= zr_rc zr mod 2^64 < 2^64) by (apply Z.mod_pos_bound; lia).
      eapply (A9_segA.q9_reset FR3 fc8 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m8 (zr_rc zr mod 2^64) hn);
        [ lia | lia | exact RCR8' | exact HNR | exact C568_8 | exact C192_8
        | exact (RST 568 ltac:(lia) ltac:(lia)) | exact (RST 192 ltac:(lia) ltac:(lia)) | | ].
      + (* ===== rc != 0: the model files the reset stream at the old name ; SKIP ===== *)
        intros RC1.
        assert (RCN : (zr_rc zr =? Z_OK) = false).
        { apply Z.eqb_neq. unfold Z_OK. intros E0. rewrite E0 in RC1. cbn in RC1. lia. }
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        unfold A9_modelA.p9A_someM. cbv beta zeta. rewrite EPD0. cbv beta iota zeta. rewrite CT. cbv beta iota zeta.
        rewrite ER. cbv beta iota zeta. rewrite RCN. cbn [negb]. cbv beta iota zeta.
        unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
        change (sd_h d3 (set_nthN slot (d_h d3) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hn |}))
          with (A_refileS.refile_dA d3 slot (zr_strm zr) dsr hn).
        apply A_zallocA.implMDA_retD.
        assert (RBX : 0 <= DSL_SKIP < 2 ^ 64) by (unfold DSL_SKIP; lia).
        eapply (A9_topJA.p9_exitA AI glob_shzA GS_FRAME ACI_FILE ACI_BUF
                  F RNG RNG1 m m8 d (A_refileS.refile_dA d3 slot (zr_strm zr) dsr hn) s1 c3 LA7 LBL7 errv7
                  T X9 (wz hn) sn st h2 fsv DSL_SKIP (6 + 0) (wz pend0) (wz pb0) s0 FR3 fc8);
          [ exact AOK | exact ESP | exact FP | exact FPK1 | exact FSV | exact MO8 | exact DI8 | exact FRM8c | reflexivity
          | exact PR0_8 | exact REST8 | exact S22_8 | exact S24_8 | exact CLP8 | exact CLB8 | exact MF8 | lia
          | exact RBX | exact FRM8 ].
      + (* ===== rc == 0: the slot's name := hn & ~DEF_USED in V (hset_loop9o, q9_found), then the join ===== *)
        intros RC0.
        assert (RCZ : zr_rc zr = 0) by (clear - RC0 RCR8; Z.div_mod_to_equations; lia).
        assert (RCE : (zr_rc zr =? Z_OK) = true) by (rewrite RCZ; reflexivity).
        assert (NR' : 0 <= Z.land hn (-257) < 2^64)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsDef2.land_lnot_u64 hn 256 HNR ltac:(lia)).
        assert (DSH1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtInvU.def_hdr_ok (d_t d3) hn ds ->
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtInvU.def_hdr_ok (d_t d3) (Z.land hn (-257)) dsr).
        { intros Dh. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.A_deffU.dho_set_n _ hn);
            [ exact (DSH0 Dh)
            | change (-257) with (Z.lnot DslZlib.DEF_USED);
              exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.A_deffU.wb_clear_used hn) |].
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.A_deffU.reset_m_init ds (mkZCall [] 0 z)) as Yh.
          rewrite ER in Yh. exact (Yh RCZ). }
        destruct (RFL (Z.land hn (-257)) DSH1) as (MO8n & _ & _ & LX8n).
        assert (PLP8 : 0 < zlength (d_prog (A_refileS.refile_dA d3 slot (zr_strm zr) dsr hn)))
          by (change (d_prog (A_refileS.refile_dA d3 slot (zr_strm zr) dsr hn)) with (d_prog d3); exact PLP3).
        (* ---- what the scan needs (A_hsetGA.hset_factsA) ---- *)
        pose proof (A_hsetGA.hset_factsA AI glob_shzA F RNG1 (A_refileS.refile_dA d3 slot (zr_strm zr) dsr hn) s1 m8 c3
                      LA7 LBL7 errv7 HA7 slot (zr_strm zr) dsr hn pv (Z.land hn (-257)) AOKs) as HFA.
        rewrite A_hsetGA.refile_dA_twice10 in HFA.
        destruct (HFA MO8n LX8n DI8 PLP8 VLO SLT NTH8 PWSL3) as (V8 & WFC8 & V0 & VH47 & MI8' & NE3 & UNIQ).
        clear HFA.
        (* ---- the scan ---- *)
        replace (V_A F + 208) with (V_A F + 24 * 0 + 208) by (clear; lia).
        change (wz 16) with (wz (16 - 0)).
        eapply (A9_segA.hset_loop9o FR3 fc8 (ac_s1 F) (V_A F) (ac_fr F) 16 _ RNG1 0 pv (Z.land hn (-257)) c3 m8);
          [ exact V8 | exact WFC8 | exact V0 | exact VH47 | exact FV1 | lia | reflexivity | lia | lia | | ].
        { intros HN y11 y13' y14'. exfalso.
          exact (A_hsetGA.hset_find10_none _ 16 0 pv (Z.of_N slot) hn HN ltac:(lia) ltac:(lia)
                   ltac:(rewrite A_hsetGA.ZN_nat10h; exact NE3)). }
        intros slot' y13' y14' HS.
        destruct (ASegKitA.hset_findA_some _ _ _ _ _ HS) as (SL0 & SL16 & n' & NE').
        assert (ES : slot' = Z.of_N slot) by exact (UNIQ slot' n' ltac:(lia) NE').
        subst slot'.
        (* ---- the slot found: its name := hn & ~DEF_USED ---- *)
        eapply (A9_segA.q9_found FR3 fc8 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m8 (Z.of_N slot) pv hn (Z.land hn (-257)) c3);
          [ exact V8 | exact WFC8 | exact V0 | exact VH47 | exact MI8' | exact FV1 | lia
          | rewrite A_hsetGA.ZN_nat10h; exact NE3 | exact NR' | ].
        intros m9 MU89 WM89 MI9 V9.
        rewrite A_hsetGA.ZN_nat10h in V9.
        (* ---- the invariant closed at the D-state re-filed at the new name (A_hsetGA.hset_storeA) ---- *)
        pose proof (A_hsetGA.hset_storeA AI glob_shzA GS_FRAME ACI_FILE ACI_BUF F RNG1
                      (A_refileS.refile_dA d3 slot (zr_strm zr) dsr hn) s1 m8 m9 c3 LA7 LBL7 errv7 HA7 slot (zr_strm zr) dsr
                      hn pv (Z.land hn (-257)) AOKs) as HST.
        rewrite A_hsetGA.refile_dA_twice10 in HST.
        destruct (HST MO8n LX8n DI8 PLP8 VLO SLT NTH8 PWSL3 HNR ltac:(lia) NR' MU89 WM89 MI9 V9)
          as (MC9 & DI9 & PWS9 & PR89).
        clear HST.
        set (d9 := A_refileS.refile_dA d3 slot (zr_strm zr) dsr (Z.land hn (-257))) in *.
        set (c9 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h c3
                     (set_nth (N.to_nat slot) (mv_h c3) (3, pv, Z.land hn (-257)))) in *.
        destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d9 s1 m9 c9) MC9) as (LA9 & LBL9 & errv9 & MO9).
        (* ---- what the store kept ---- *)
        assert (FRM9c : rw_cells psegs m9 (ac_s1 F) (aframe_cells (ac_fr F) T X9 (wz hn) sn st h2 fsv)).
        { apply (A4_ubA.aframe_keep4A F T X9 (wz hn) sn st h2 fsv _ m8 m9 FSV FRM8c MU89 WM89).
          cbn [disjoint_from]. split; [right; clear - VLO S1a SLT; unfold VSIZE in *; lia| exact I]. }
        assert (REST9 : A_inllwA.loc_rest2A (ac_fr F) 144 4 18 160 4 20 m9)
          by exact (A_inllwA.loc_rest2_keepVA AI F 144%nat 4%nat 18%nat 160%nat 4%nat 20%nat m8 m9 AOKs
                      ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) ltac:(lia) PR89 REST8).
        assert (S22_9 : rw_cells psegs m9 (Z.shiftr (ac_fr F) 3 + SHB + 22) [C1 (Z_to_bv 8 4)]).
        { apply (A_inllwA.lw_keepVA AI F m8 m9 _ _ AOKs PR89 S22_8). right.
          unfold shadow_of, A_FK_LSH_LO, A_FK_LSH_HI. cbn [cells_size csize]. lia. }
        assert (S24_9 : rw_cells psegs m9 (Z.shiftr (ac_fr F) 3 + SHB + 24) [C1 (Z_to_bv 8 4)]).
        { apply (A_inllwA.lw_keepVA AI F m8 m9 _ _ AOKs PR89 S24_8). right.
          unfold shadow_of, A_FK_LSH_LO, A_FK_LSH_HI. cbn [cells_size csize]. lia. }
        assert (CLP9 : rw_cells psegs m9 (ac_fr F + 176) [C4 (wz pend0)]).
        { apply (A_inllwA.lw_keepVA AI F m8 m9 _ _ AOKs PR89 CLP8). left.
          unfold A_FK_LOC, V_A, A_V_OFF. cbn [cells_size csize]. lia. }
        assert (CLB9 : rw_cells psegs m9 (ac_fr F + 192) [C4 (wz pb0)]).
        { apply (A_inllwA.lw_keepVA AI F m8 m9 _ _ AOKs PR89 CLB8). left.
          unfold A_FK_LOC, V_A, A_V_OFF. cbn [cells_size csize]. lia. }
        assert (PR0_9 : presFA AI F (winArmA F) m m9).
        { eapply (A_hsiteA.presFA_transA AI F); [exact PR0_8|].
          eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR89| exact WVA]. }
        assert (NTH9 : nthN slot (d_h d9) h_empty
                       = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := Z.land hn (-257) |}).
        { subst d9. unfold A_refileS.refile_dA. rewrite A_hsiteA.d_h_sd_hA. apply A_hsiteA.nthN_set_nthN_sameA.
          rewrite HL7. lia. }
        (* ==== the model: the reset as the machine ran it ; the join at the new name ==== *)
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        unfold A9_modelA.p9A_someM. cbv beta zeta. rewrite EPD0. cbv beta iota zeta. rewrite CT. cbv beta iota zeta.
        rewrite ER. cbv beta iota zeta. rewrite RCE. cbn [negb]. cbv beta iota zeta.
        change (Z.lnot DEF_USED) with (-257).
        eapply (A9_topJA.p9_joinA AI glob_shzA GS_FRAME ACI_FILE ACI_BUF PEND PRIME REFILE NSITE
                  F RNG RNG1 m m9 d d3 d9 s1 c9 LA9 LBL9 errv9 T X9 (wz hn) sn st h2 fsv slot (Z.land hn (-257)) pv b0 b1 b2
                  (6 + 0) (zr_strm zr) dsr (wz pend0) (wz pb0) s0 FR3 fc8);
          [ exact AOK | exact ESP | exact FP | exact FPK1 | exact FSV | exact MO9 | exact DI9 | exact FRM9c | reflexivity
          | exact PR0_9 | exact REST9 | exact S22_9 | exact S24_9 | exact CLP9 | exact CLB9 | exact SLT | exact NTH9
          | rewrite PWS9; exact PWSL3
          | intros e; subst d9; unfold A_refileS.refile_dA; rewrite A_hsiteA.d_h_sd_hA, A_hsiteA.set_nthN_twiceA;
            apply A_hsiteA.sd_h_sd_hA
          | exact MFT | lia | exact ROOM | exact PVR | exact NR' | exact B0R | exact B1R | exact B2R
          | intros _; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.A9_lem.reset14_pending0 _ _ _ _ ER RCZ)
          | intros _; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.A_deffU.reset_m_init ds (mkZCall [] 0 z)) as RI;
            rewrite ER in RI; exact (RI RCZ)
          | exact FRM8 ].
  Qed.
End P9K.
