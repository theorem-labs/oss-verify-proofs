(*          (               )            (          , row A_A04,               the TOP, helper of           by the
       's        routing; api r2         , ASan pin         , lps         ): D17b/DUA/Tr2/Pf/A_A04_proof.v = THE TOP OF
   ARM 4 (OP_DEF_PARAMS) of r2 target_run: Theorem A_A04_proof : Seg/A_A04.A_A04_stmt (edition 2, RA-1).
   BASE:         D17b/DUA/Sp/A4A.v (0 replay lines by grep -c), relabelled / repathed (relabel_a1 + repath_a1) into my
   folder; ported by hand. r2 changes:
   - the route texts (         , all published): Pf/A_A04_walk / A_A04_hset / A_A04_cur / A_A04_ub / A_A04_par /
     A_A04_tl / A_A04_line, and the library Sp/A4_ubA (minvc_vw4u). The model ZArmsGen.op_def_params_r2 (   ) has
     no D2 / 14x / C1 refusals, but par4A still takes the three guard facts (ZdParamsStmtA's premises): d2 / c1 from
     dsk_blk (BlkSiteA.wk_someA at want_def's block site, fed by bud_pre), so the core stays in the P form
     ArmBudA.arm_stmtAxP (       's params_AP); flush / deflate_bad from ATopKitA.srep_defA_rdiA;
   - the r2 register file (ArmStmtA.arm_regsA: s6 = SHB, s7 = shadow_of FB, s8 = FB + 160, s9 = V + 576, s10 = V,
     s11 = V + 192; the op index in s4): no s6 / s10 binders; the clamp without s10;
   - the frame words a4A_l reads by AFrameWA.aframe_wordA (192, 224, 232, 472 = indices 24, 28, 29, 59); pend4A /
     fin4A take the frame as aframeA (scratch words by A_A04_ub.ascr_b4, then 248 := rc);
   - image literals by name (AddrA.img_hi, ShadowA.shadow_of AddrA.img_hi; their values computed in the proof);
   - THE LIFT (                 ,                 ): ArmBudA2.arm_stmtAxB_ofP at BudKeepC.PSd with ZdBudLiftA.MPS_A,
     then ArmBudAS.arm_stmtAxTSB_ofB (as ZdBudLiftA.LIFT_A13 lifts arm 13); BK4 / BKK4 at PSd; LAWS = RA-2's bundle.
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader ZApiMisc DeflateGz.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA ZtLawsA LibRepFullA FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdStmtA ZdStmt2A ZdDeflRepA ZdRepLawsA ZdParamsStmtA A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a FrameA FrameOccA Callee6a Segs6a TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmtF Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_u16 H_bounded U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdHdrpApiU ZdRdiDefU ZdNoGuardU ZdRdiBlkDefU.   (* image-free: dsk_rdi, dsk_blk and the guard-is-false laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A_refileA A_refileS A_refileOS A_copyTA A8_tailA A_nsiteS A_rsiteS A_notemsgS A_wdsiteS A_ksiteA ShadowKitA ASegKitA ArmKitM1A ArmKitM2A A_rsiteA A_nsiteSo A_inllwA A_inlrdPA A_tr_tailA A_tr_closeA AFrameWA ASpPres AFpZoneA ATopKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A4_ubA.   (* the library part (          f93b73da): minvc_vw4u *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A04_walk A_A04_hset A_A04_cur A_A04_ub A_A04_par A_A04_line A_A04_tl.   (* r2 route (         ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudA ArmBudA2 ArmBudAS.   (* the P form and its lift *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require BlkSiteA.   (* want_def's site in the block form (r2 path) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.   (* RA-2's LAWS bundle *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A04.   (* the row's statement, edition 2 (RA-1) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require BudKeepC.   (* PSd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdBudLiftA.   (* MPS_A *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation rw_app := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Local Notation rng_sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub.
Local Notation im_prefix := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
Local Notation im_mono := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.

(* r2: the image's end as its value, for lia (the text names it; the number is computed) *)
Ltac img_num := let v := eval vm_compute in AddrA.img_hi in change AddrA.img_hi with v.
Ltac img_num_in H := let v := eval vm_compute in AddrA.img_hi in change AddrA.img_hi with v in H.

Section Help4.
  Context {rc : runConstT}.

  (** arm 4's two locals (pend at FB + 128, bits at FB + 144; their shadow bytes at FB's shadow + 16 / + 18) joined
      back into the contract's afkA:       's A_inllwA.afk_join2A at (96, 4, 12) and (112, 4, 14), the addresses in
      the arm's own form *)
  Lemma afk_join4 : forall (F : actxA) (m : mem) (wp wb : word),
    A_inllwA.loc_rest2A (ac_fr F) 96 4 12 112 4 14 m ->
    rw_cells psegs m (ac_fr F + 128) [C4 wp] -> rw_cells psegs m (ac_fr F + 144) [C4 wb] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 16) [C1 (Z_to_bv 8 (-8))] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 18) [C1 (Z_to_bv 8 (-8))] ->
    afkA F m.
  Proof.
    intros F m wp wb R P B S16 S18.
    apply (A_inllwA.afk_join2A F m 96 4 12 112 4 14 (-8) (-8) [C4 wp] [C4 wb]);
      [ lia | unfold A_FK_LOCSZ; lia | lia | reflexivity | reflexivity | reflexivity | reflexivity | exact R
      | replace (ac_fr F + A_FK_LOC + Z.of_nat 96) with (ac_fr F + 128) by (unfold A_FK_LOC; lia); exact P
      | replace (ac_fr F + A_FK_LOC + Z.of_nat 112) with (ac_fr F + 144) by (unfold A_FK_LOC; lia); exact B
      | replace (shadow_of (ac_fr F) + 4 + Z.of_nat 12) with (shadow_of (ac_fr F) + 16) by lia; exact S16
      | replace (shadow_of (ac_fr F) + 4 + Z.of_nat 14) with (shadow_of (ac_fr F) + 18) by lia; exact S18 ].
  Qed.

  (** the shadow bytes FB's + 12 .. + 23 are mapped: they are locals' shadow cells (the rest's three runs and the two
      opened bytes); deflatePending's two slices take it (A_A04_tl.loc_slice4) *)
  Lemma shmap4 : forall FB (m : mem) (b1 b2 : byte), AddrA.img_hi <= shadow_of FB + 4 ->
    A_inllwA.loc_rest2A FB 96 4 12 112 4 14 m ->
    rw_cells psegs m (shadow_of FB + 16) [C1 b1] -> rw_cells psegs m (shadow_of FB + 18) [C1 b2] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (shadow_of FB + 12) 12.
  Proof.
    intros FB m b1 b2 HI (_ & _ & _ & SA & SM & SE) S16 S18 x Hx.
    pose proof (A_zallocA.cells_mapped m _ _ SA HI) as M1.
    pose proof (A_zallocA.cells_mapped m _ _ S16 ltac:(lia)) as M2.
    pose proof (A_zallocA.cells_mapped m _ _ SM ltac:(lia)) as M3.
    pose proof (A_zallocA.cells_mapped m _ _ S18 ltac:(lia)) as M4.
    pose proof (A_zallocA.cells_mapped m _ _ SE ltac:(lia)) as M5.
    change (Z.of_nat (cells_size (firstn 12 fkloc_shcells))) with 12 in M1.
    change (Z.of_nat (cells_size [C1 b1])) with 1 in M2.
    change (Z.of_nat (cells_size (firstn (14 - 13) (skipn 13 fkloc_shcells)))) with 1 in M3.
    change (Z.of_nat (cells_size [C1 b2])) with 1 in M4.
    change (Z.of_nat (cells_size (skipn 15 fkloc_shcells))) with 41 in M5.
    destruct (Z.lt_ge_cases (bv_unsigned x) (shadow_of FB + 16)) as [L1|G1]; [apply M1; lia|].
    destruct (Z.eq_dec (bv_unsigned x) (shadow_of FB + 16)) as [E1|N1]; [apply M2; lia|].
    destruct (Z.eq_dec (bv_unsigned x) (shadow_of FB + 17)) as [E2|N2]; [apply M3; lia|].
    destruct (Z.eq_dec (bv_unsigned x) (shadow_of FB + 18)) as [E3|N3]; [apply M4; lia| apply M5; lia].
  Qed.

  (** r2 (A_A07_proof's amem_of_ablk7): target_run's fake frame is in a client window, so in one of the two bands *)
  Lemma amem_of_ablk4 : forall B n, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk B (B + n) -> 512 <= n -> amem_rng B 512.
  Proof.
    intros B n H N. pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, amem_rng, SHB, HIGHMEM_LO in *. lia.
  Qed.
End Help4.

Section Arm4A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  (* the concrete representation's frame / VM laws (proved for LibRepFullA:       's A_libfullA) *)
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.
  #[local] Abbreviation srep_defA := ZdRepA.srep_defA.
  #[local] Abbreviation srep_infA := ZiRepA.srep_infA.
  #[local] Abbreviation trepA := ZtRepA.trepA.
  #[local] Abbreviation tfpA := ZtRepA.tfpA.
  (** r2 (   ): the arm family has op_def_params_r2 at index 4 *)
  Hypothesis Z4 : zstepD 4%N = ZArmsGen.op_def_params_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  (** the image ranges the closes read *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the sites: want_def, the note, the report, note_msg *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis NSITE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  Hypothesis REPORT : A_rsiteS.report_siteA_stmt LIB hp AI glob_shzA.
  Hypothesis NMSG : A_notemsgS.note_msg_siteAo_stmt LIB hp AI glob_shzA.
  (** the library calls: deflatePending, deflateParams; the re-files *)
  Hypothesis PEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePending_stmtA.
  Hypothesis REFILE : A_refileS.refile_defA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.
  Hypothesis PARAMS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdParamsStmtA.deflateParams_stmtA AI.
  Hypothesis REFILEO : A_refileOS.refile_def_outA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.
  Hypothesis FGEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_geo_a AI.
  Hypothesis GS_TT : forall L RNG st LB m, AHEAPa L RNG st LB m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.TreesApiF6a.trees_tab_shz m.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_hb_a AI.
  Hypothesis ZERRA : forall (m : mem) err p, mem_inv psegs m -> glob_shzA m -> -6 <= err <= 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs (fun _ => None)
      (AddrA.d_z_errmsg + 8 * (2 - err)) 8 p ->
    0 < p mod 2^64 /\ A_notemsgS.msg_strA m (p mod 2^64) (ZApiMisc.zmsg (MSG_ERR err)).

  Lemma mfA_trans4 : forall k1 k2 (d0 d1 d2 : DS), mfA k1 d0 d1 -> mfA k2 d1 d2 -> 0 <= k1 -> 0 <= k2 -> mfA (k1 + k2) d0 d2.
  Proof.
    intros k1 k2 d0 d1 d2 M1 M2 K1 K2.
    destruct M1 as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? (n1 & O1) (a1 & R1) ?].
    destruct M2 as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? (n2 & O2) (a2 & R2) ?].
    constructor; try congruence; try lia.
    - exists (n2 ++ n1). rewrite O2, O1, app_assoc. reflexivity.
    - exists (a2 ++ a1). rewrite R2, R1, app_assoc. reflexivity.
  Qed.

  Lemma mfA_prstep4 : forall (d d1 : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.prstep d d1 -> d_pc d <= d_fe d ->
    mfA 0 d d1.
  Proof.
    intros d d1 (pc & r & -> & B & R) LE. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia.
    all: exists []; reflexivity.
  Qed.

  Lemma mfA_hput4 : forall (d : DS) hs, d_pc d <= d_fe d -> mfA 0 d (sd_h d hs).
  Proof. intros d hs LE. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia. all: exists []; reflexivity. Qed.

  (** what every exit of the arm gives the walk's post predicate (arm 7's gd_endR7 at the concrete representation) *)
  Lemma endR4 : forall (F : actxA) (RNG0 RNGe : footprint) (d00 de : DS) (se : PStateA) (m00 me : mem)
      (ce : vmc) (T : atrsA) (X : ascrA) (hv sn stw h2 : word) (fsv : list cell) (n : Z) (fc : bv 32),
    fpk (ac_L F) RNG0 RNGe -> fpA F RNGe -> ac_sp F = ac_s1 F + A_TRF_SIZE -> actx_okA F ->
    MemInvAc LIB hp AI glob_shzA F RNGe de se me ce ->
    rw_cells psegs me (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn stw h2 fsv) -> afkA F me ->
    presFA AI F (winArmA F) m00 me -> dinv de -> mf n d00 de -> 239 * n <= ARM_OUT_MAX -> frm0 fc ->
    A_tr_closeA.arm_endRA LIB hp AI glob_shzA F RNG0 d00 m00 T X hv sn stw h2 fsv de se RNGe me fc.
  Proof.
    intros until fc. intros FPK FPe ESP AOK MC FRC AFK PR DI MF NB FC.
    pose proof FPe as (FSTK & _ & _ & _ & _ & FV & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    apply A_tr_closeA.arm_endR_introA;
      [ exact FPK | exact FV
      | eapply rng_sub; [exact FSTK| unfold A_TRF_SIZE, ARM_STACK_A in *; lia| unfold A_TRF_SIZE, ARM_STACK_A in *; lia]
      | unfold MemInvA; exists ce; exact MC | exact FRC | exact AFK | exact PR | exact DI
      | exact (mf_arm_frame n _ _ MF NB) | exact FC ].
  Qed.

  (** THE CORE: the P form of the contract's arm statement at k = 4 (       's params_AP): arm_stmtAx's premises word
      for word, then [BudDef.bud_pre d] LAST (want_def's block site takes it); the post unchanged *)
  Theorem params_AP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmBudA.arm_stmtAxP RESV zstepD zkill_def zkill_inf
                        zser_def zser_inf LIB hp AI glob_shzA exit_kitA 4%N.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmBudA.arm_stmtAxP.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM EKm SMFc2 BPRE.
    (* ==== the split: the walk to the clamp entry, then       's close (r2: no s10) ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 4%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)).
    2: { intros a d' s' RNG' ms' HQ.
         exact (A_tr_closeA.arm_clampQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                  F RNG 4%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
                  a d' s' RNG' ms' HQ). }
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    destruct VFK as (cf & INF & VSZ).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    (* ---- where target_run's fake frame, its locals and their shadow lie (r2: the image's end by name) ---- *)
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (AMB : amem_rng (ac_fr F) 512) by (apply (amem_of_ablk4 _ _ FKF); lia).
    assert (SHE : shadow_of (ac_fr F) = ac_fr F / 8 + 2147450880) by (rewrite shadow_of_div; reflexivity).
    assert (FWIN : (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= 2147446784)
                   \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1128 <= ATOP)).
    { clear - FKF FS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF. lia. }
    img_num_in FWIN.
    assert (FBL : AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) by (clear - FWIN AL; img_num; lia).
    img_num_in FBL.
    assert (SHV : shadow_of (ac_fr F) + 64 <= ac_fr F \/ ac_fr F + 1128 <= shadow_of (ac_fr F))
      by (rewrite SHE; clear - FWIN AH; Z.div_mod_to_equations; lia).
    assert (SHR : (ShadowA.shadow_of AddrA.img_hi) <= shadow_of (ac_fr F) /\ shadow_of (ac_fr F) + 64 <= 17594333495296
                  /\ shadow_of (ac_fr F) + 64 <= ac_lo F)
      by (rewrite SHE; let v := eval vm_compute in (ShadowA.shadow_of AddrA.img_hi) in
          change (ShadowA.shadow_of AddrA.img_hi) with v; clear - FBL AL AH ALO; Z.div_mod_to_equations; lia).
    let v := eval vm_compute in (ShadowA.shadow_of AddrA.img_hi) in change (ShadowA.shadow_of AddrA.img_hi) with v in SHR.
    assert (S1R : ac_lo F + (ARM_STACK_A - A_TRF_SIZE) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
      by (unfold ARM_STACK_A, A_TRF_SIZE in *; clear - ALO ALS AAB AB47 ESPn AL; lia).
    unfold ARM_STACK_A, A_TRF_SIZE in S1R.
    assert (VLO : V_A F + VSIZE <= ac_lo F) by (unfold V_A, A_V_OFF, VSIZE; clear - FBL S1R; lia).
    assert (LO1 : ac_lo F <= ac_s1 F) by (clear - S1R; lia).
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 4%N d) with (zstepD 4%N d).
    rewrite Z4. unfold ZArmsGen.op_def_params_r2.
    (* ---- target_run's frame, split at the out slot (the form want_def's site takes) ---- *)
    pose proof AF as AF0. unfold aframeA, aframe_cells in AF0.
    set (flo := aflo_cells (ac_fr F) T X) in *.
    set (fhi := afhi_cells sn st h2 fsv) in *.
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T X w sn st h2 fsv).
      rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    assert (EFL : Z.of_nat (cells_size flo) = 568) by reflexivity.
    (* ---- the arms' locals, split at pend and bits and their shadow bytes ---- *)
    destruct (A_inllwA.afk_split2A F m 96 4 12 112 4 14 (-8) (-8) ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia)
                eq_refl eq_refl AK) as (REST0 & (j128 & PD0) & (j144 & BT0) & SH16_0 & SH18_0).
    replace (ac_fr F + A_FK_LOC + Z.of_nat 96) with (ac_fr F + 128) in PD0 by (unfold A_FK_LOC; lia).
    replace (ac_fr F + A_FK_LOC + Z.of_nat 112) with (ac_fr F + 144) in BT0 by (unfold A_FK_LOC; lia).
    replace (shadow_of (ac_fr F) + 4 + Z.of_nat 12) with (shadow_of (ac_fr F) + 16) in SH16_0 by lia.
    replace (shadow_of (ac_fr F) + 4 + Z.of_nat 14) with (shadow_of (ac_fr F) + 18) in SH18_0 by lia.
    (* ==== a4A_s1: the out slot := 0 ; a0 = V ; a1 = the out slot's address ; jal want_def ==== *)
    pose proof (proj1 (rw_app psegs m (ac_s1 F) flo (C8 hv :: fhi)) AF0) as [FLO0 FHI0].
    rewrite EFL in FHI0.
    pose proof (proj1 (rw_app psegs m (ac_s1 F + 568) [C8 hv] fhi) FHI0) as [C568 _].
    apply im_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 4%N) with A_A04_walk.A4_ENTRY.
    eapply (A_A04_walk.a4A_s1 FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m hv);
      [ clear - S1R; lia | clear - S1R; lia | exact MI | exact C568
      | eapply rng_sub; [exact FSTK| clear - S1R; lia| clear - S1R TOP ESPn; lia] | ].
    intros m1 MU01 WM01 MI1 C568'.
    (* ---- the invariant at m1 (one word of target_run's frame was written) ---- *)
    assert (FRC1 : rw_cells psegs m1 (ac_s1 F) (flo ++ C8 (wz 0) :: fhi)).
    { apply (AFrameWA.rw_cells_set_cellS m m1 (ac_s1 F) flo fhi (C8 hv) (C8 (wz 0)) AF0 eq_refl); [| exact WM01|].
      - rewrite EFL. change (Z.of_nat (csize (C8 hv))) with 8. replace (ac_s1 F + 568 + 8) with (ac_s1 F + 576) by lia.
        exact MU01.
      - rewrite EFL. exact C568'. }
    assert (AF1 : aframeA F T X (wz 0) sn st h2 fsv m1) by exact FRC1.
    assert (STK1 : stk psegs m1 (ac_lo F) (ac_sp F)).
    { apply (AFrameWA.stk_frame_wA F T X (wz 0) sn st h2 fsv [(ac_s1 F + 568, ac_s1 F + 576)] m m1 FSV ESP LO1 STK MU01
               WM01); [| exact AF1].
      cbn [disjoint_from]. split; [left; lia| exact I]. }
    assert (V1 : VAT psegs m1 (V_A F) c).
    { unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU01| exact WM01|]. rewrite vcells_size.
      cbn [disjoint_from]. split; [left; clear - VLO S1R; lia| exact I]. }
    destruct (A4_ubA.minvc_vw4u AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG d d s m m1 [(ac_s1 F + 568, ac_s1 F + 576)] c c
                LA LBL errv MO0 AOKs MU01 WM01) as (MC1 & P01).
    { apply warmA_cons_stk; [clear - S1R; lia| clear - ESPn; lia| apply warmA_nil]. }
    { constructor; [right; cbn [fst snd]; clear - S1R ESPn; lia| constructor]. }
    { exact MI1. }
    { exact STK1. }
    { exact V1. }
    { exact REL. }
    { exact WF. }
    { exact (dkeepA_refl d). }
    { reflexivity. }
    { reflexivity. }
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m1 c) MC1) as (LA1 & LBL1 & errv1 & MO1).
    (* ==== w <- want_def (WSITE, hn's address = the out slot) ==== *)
    apply evt_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { (* the site in the block form: its post gains [dblk (snd r) /\ WK (fst r)], from bud_pre's third conjunct *)
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.BlkSiteA.want_def_site_blk_preA _ _ _ _ RNG d s _ _ BPRE).
      eapply (WSITE F RNG d s m1 c LA1 LBL1 errv1 (ac_s1 F + 568) (ac_s1 F) flo fhi (wz 0)).
      - exact AOKs.
      - exact FP.
      - exact MO1.
      - exact DI.
      - exact SMF0.
      - exact SMF3.
      - apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity].
      - unfold A_d2wStmt.D2W_FREE_RAS.
        repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]]|]). apply Forall_nil.
      - exact PLP.
      - exact ROOM.
      - exact ARS.
      - exact FRC1.
      - rewrite (FSZw (wz 0)). lia.
      - clear - EFL ESPn. lia.
      - clear - A32 ESPn. Z.div_mod_to_equations. lia.
      - unfold ARM_STACK_A, A_wdsiteS.WD_STACK_A, KILL_STACK_A. lia.
      - right. rewrite EFL. reflexivity.
      - unfold A_A04_walk.A4_RET_WD. rewrite unsigned_lit by (cbn; lia). reflexivity.
      - exact FRM. }
    cbv beta. intros [w d1] s1' RNG1 ms1 ((FPLE1 & PO1) & (BKD1 & BWK1)). cbn [fst snd] in BKD1, BWK1.
    cbv beta iota delta [A_wdsiteS.wdA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR13 & DI1 & MF1 & WV13 & WR).
    cbn [fst snd]. cbv beta iota.
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    pose proof FP1 as (FSTK1 & FSTKS1 & FIMG1 & FIMGS1 & FAKR1 & FV1 & FVS1 & FFR1 & FFRS1).
    assert (PVR : 0 <= pv < 2^64)
      by (destruct w as [[[[slot hnv] z] ds]|]; [destruct WR as (X0 & _); lia| destruct WR as [-> _]; lia]).
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA3 & LBL3 & errv3 & MO3).
    (* ==== lv <- dsl_choice 11 ;; stc <- dsl_choice 5 (two inlined byte reads) ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_choice 11) (A_hsiteA.choiceDA 11));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (ECH : A_hsiteA.choiceDA 11 d1 = ((Z.to_N (fst (A_hsiteS.u8DA d1)) mod 11)%N, snd (A_hsiteS.u8DA d1)))
      by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d1); reflexivity).
    rewrite ECH. cbn [fst snd].
    pose proof MO3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3
                       & SPC3 & MI3 & STK3 & _).
    pose proof (mfa_prog _ _ _ MF1) as EPG1.
    assert (PLP1 : 0 < zlength (d_prog d1)) by (rewrite EPG1; exact PLP).
    pose proof (A_hsiteA.u8_simA hp (ac_pay F) (ac_cfg F) d1 c1 REL3 WF3) as (UB1 & REL4 & WF4 & K14).
    pose proof (u8D_prstep d1) as PS1.
    pose proof (vw_cur _ WF3) as (_ & PCFE1 & _).
    pose proof (prstep_dinv d1 _ PS1 PCFE1 DI1) as DI2.
    pose proof (mfA_prstep4 d1 _ PS1 PCFE1) as MF12.
    set (P := to_bytes (d_prog d1)) in *.
    set (d2 := snd (A_hsiteS.u8DA d1)) in *.
    set (c2 := set_pc c1 (u8_pc c1)) in *.
    pose proof K14 as (KP1 & KC1 & KF1 & KH1 & _).
    assert (LVB : Z.of_N (Z.to_N (fst (A_hsiteS.u8DA d1)) mod 11) = u8_val c1 P mod 11).
    { pose proof (u8_val_range c1 P) as BR8. rewrite UB1. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. }
    apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_choice 5) (A_hsiteA.choiceDA 5));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (ECH2 : A_hsiteA.choiceDA 5 d2 = ((Z.to_N (fst (A_hsiteS.u8DA d2)) mod 5)%N, snd (A_hsiteS.u8DA d2)))
      by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d2); reflexivity).
    rewrite ECH2. cbn [fst snd].
    pose proof (A_hsiteA.u8_simA hp (ac_pay F) (ac_cfg F) d2 c2 REL4 WF4) as (UB2 & REL5 & WF5 & K25).
    assert (EP2' : to_bytes (d_prog d2) = P) by (unfold P; rewrite KP1; reflexivity).
    rewrite EP2' in UB2.
    pose proof (u8D_prstep d2) as PS2.
    pose proof (vw_cur _ WF4) as (_ & PCFE2 & _).
    pose proof (prstep_dinv d2 _ PS2 PCFE2 DI2) as DI3.
    pose proof (mfA_prstep4 d2 _ PS2 PCFE2) as MF23.
    set (d3 := snd (A_hsiteS.u8DA d2)) in *.
    set (c3 := set_pc c2 (u8_pc c2)) in *.
    pose proof K25 as (KP2 & _ & _ & KH2 & _).
    assert (STB : Z.of_N (Z.to_N (fst (A_hsiteS.u8DA d2)) mod 5) = u8_val c2 P mod 5).
    { pose proof (u8_val_range c2 P) as BR8. rewrite UB2. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. }
    apply (A_hsiteA.implMDA_run_bind RNG1 _ (fun d0 => (d_t d0, d0))); [intros s0'; reflexivity|].
    cbn [fst snd].
    (* ==== the machine: a4A_r1 (back from want_def: s2 = s ; the level byte) ==== *)
    apply im_prefix.
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1 LA3 LBL3 errv3 AOKs FP1 MO3 PLP1)
      as (V3' & PB3 & _ & PRE3 & PL3 & SZP3 & RV3 & RP3 & FV3 & FP3 & FPS3 & _).
    fold P in PB3, PRE3.
    eapply (A_A04_walk.a4A_r1 FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m3 (wz pv) c1 P);
      [ exact V3' | exact PB3 | exact MI3 | exact PRE3 | exact PL3 | exact SZP3 | exact RV3 | exact RP3 | exact FV3
      | exact FP3 | exact FPS3 | ].
    intros m4 z10 z12 z13 V4 PB4 MI4 SZP4 MU34 WM34.
    assert (DV16 : forall A0 n0, A0 + n0 <= V_A F + 16 \/ V_A F + 24 <= A0 -> disjoint_from [(V_A F + 16, V_A F + 24)] A0 n0)
      by (intros A0 n0 H; cbn [disjoint_from]; split; [exact H| exact I]).
    assert (FRC4 : rw_cells psegs m4 (ac_s1 F) (flo ++ C8 hv' :: fhi)).
    { eapply rw_cells_transport; [exact FRC3| exact MU34| exact WM34|]. rewrite FSZw. apply DV16. right.
      unfold VSIZE in VLO. clear - VLO S1R. lia. }
    assert (STK4 : stk psegs m4 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK3| exact MU34| exact WM34|]. apply DV16. right.
      unfold VSIZE in VLO. clear - VLO. lia. }
    destruct (A4_ubA.minvc_vw4u AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 d1 d2 s1' m3 m4 [(V_A F + 16, V_A F + 24)] c1 c2
                LA3 LBL3 errv3 MO3 AOKs MU34 WM34) as (MC4 & P34).
    { apply warmA_cons_V; [lia| unfold A_V_SIZE; lia| apply warmA_nil]. }
    { constructor; [left; cbn [fst snd]; lia| constructor]. }
    { exact MI4. }
    { exact STK4. }
    { exact V4. }
    { exact REL4. }
    { exact WF4. }
    { exact K14. }
    { reflexivity. }
    { reflexivity. }
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d2 s1' m4 c2) MC4) as (LA4 & LBL4 & errv4 & MO4).
    assert (PLP2 : 0 < zlength (d_prog d2)) by (rewrite KP1; exact PLP1).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG1 d2 s1' m4 c2 LA4 LBL4 errv4 AOKs FP1 MO4 PLP2)
      as (V4' & PB4' & _ & PRE4 & PL4 & SZP4' & RV4 & RP4 & FV4 & FP4 & FPS4 & _).
    rewrite EP2' in PB4', PRE4.
    (* ==== the machine: a4A_r2 (the strategy byte) ==== *)
    change (wz (mv_frame_end c1)) with (wz (mv_frame_end c2)).
    eapply (A_A04_walk.a4A_r2 FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m4 c2 P);
      [ exact V4' | exact PB4' | exact MI4 | exact PRE4 | exact PL4 | exact SZP4' | exact RV4 | exact RP4 | exact FV4
      | exact FP4 | exact FPS4 | ].
    intros m5 w10 w12 w13 V5 PB5 MI5 SZP5 MU45 WM45.
    assert (FRC5 : rw_cells psegs m5 (ac_s1 F) (flo ++ C8 hv' :: fhi)).
    { eapply rw_cells_transport; [exact FRC4| exact MU45| exact WM45|]. rewrite FSZw. apply DV16. right.
      unfold VSIZE in VLO. clear - VLO S1R. lia. }
    assert (STK5 : stk psegs m5 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK4| exact MU45| exact WM45|]. apply DV16. right.
      unfold VSIZE in VLO. clear - VLO. lia. }
    destruct (A4_ubA.minvc_vw4u AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 d2 d3 s1' m4 m5 [(V_A F + 16, V_A F + 24)] c2 c3
                LA4 LBL4 errv4 MO4 AOKs MU45 WM45) as (MC5 & P45).
    { apply warmA_cons_V; [lia| unfold A_V_SIZE; lia| apply warmA_nil]. }
    { constructor; [left; cbn [fst snd]; lia| constructor]. }
    { exact MI5. }
    { exact STK5. }
    { exact V5. }
    { exact REL5. }
    { exact WF5. }
    { exact K25. }
    { reflexivity. }
    { reflexivity. }
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d3 s1' m5 c3) MC5) as (LA5 & LBL5 & errv5 & MO5).
    assert (MF13 : mfA 6 d d3).
    { replace 6 with (6 + 0 + 0) by reflexivity.
      eapply mfA_trans4; [eapply mfA_trans4; [exact MF1| exact MF12| lia| lia]| exact MF23| lia| lia]. }
    pose proof (mfa_pc _ _ _ MF13) as PC13. pose proof (mfa_fe _ _ _ MF13) as FE13.
    assert (PC3 : d_pc d3 <= d_fe d3) by (clear - PC13 FE13 RM1; lia).
    (* ---- the locals at m5: every byte of them and of their shadow is as at m (the frame store, want_def's site,
            two stores into V's cursor cell) ---- *)
    assert (KX05 : forall a, (ac_fr F + A_FK_LOC <= a < V_A F
                              \/ shadow_of (ac_fr F) + A_FK_LSH_LO <= a < shadow_of (ac_fr F) + A_FK_LSH_HI) ->
                    m5 (Mem.wa a) = m (Mem.wa a)).
    { intros a Ha.
      assert (AR : 0 <= a < 2^64 /\ (a < V_A F + 16 \/ V_A F + 24 <= a) /\ (a < ac_s1 F))
        by (unfold A_FK_LOC, V_A, A_V_OFF, A_FK_LSH_LO, A_FK_LSH_HI in *; clear - Ha FBL SHR SHV AH S1R; lia).
      rewrite (MU45 (Mem.wa a))
        by (rewrite Mem.wa_unsigned by exact (proj1 AR); cbn [outside]; split; [clear - AR; lia| exact I]).
      rewrite (MU34 (Mem.wa a))
        by (rewrite Mem.wa_unsigned by exact (proj1 AR); cbn [outside]; split; [clear - AR; lia| exact I]).
      rewrite (A_inllwA.loc_keepVA AI F m1 m3 a AOKs PR13 Ha).
      apply MU01. rewrite Mem.wa_unsigned by exact (proj1 AR). cbn [outside]. split; [clear - AR; lia| exact I]. }
    assert (PD5 : rw_cells psegs m5 (ac_fr F + 128) [CB 4 j128]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact PD0|]. intros a Ha. apply KX05. left. cbn in Ha.
      unfold A_FK_LOC, V_A, A_V_OFF. lia. }
    assert (BT5 : rw_cells psegs m5 (ac_fr F + 144) [CB 4 j144]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact BT0|]. intros a Ha. apply KX05. left. cbn in Ha.
      unfold A_FK_LOC, V_A, A_V_OFF. lia. }
    assert (S165 : rw_cells psegs m5 (shadow_of (ac_fr F) + 16) [C1 (Z_to_bv 8 (-8))]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SH16_0|]. intros a Ha. apply KX05. right. cbn in Ha.
      unfold A_FK_LSH_LO, A_FK_LSH_HI. lia. }
    assert (S185 : rw_cells psegs m5 (shadow_of (ac_fr F) + 18) [C1 (Z_to_bv 8 (-8))]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SH18_0|]. intros a Ha. apply KX05. right. cbn in Ha.
      unfold A_FK_LSH_LO, A_FK_LSH_HI. lia. }
    assert (REST5 : A_inllwA.loc_rest2A (ac_fr F) 96 4 12 112 4 14 m5).
    { apply (A_inllwA.loc_rest2_agreeA (ac_fr F) 96 4 12 112 4 14 m m5 ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia)
               ltac:(lia) ltac:(lia) REST0).
      intros a Ha. apply KX05. unfold A_FK_LOC, A_FK_LOCSZ, V_A, A_V_OFF, A_FK_LSH_LO, A_FK_LSH_HI in *. lia. }
    (* ---- sc_out (scratch_okA at m5; r2: a rw_cells fact), the frame words a4A_l reads ---- *)
    pose proof MO5 as (_ & _ & _ & _ & SCR5 & HP5 & _).
    fold (LBa F LA5 LBL5) in HP5.
    pose proof SCR5 as (T15 & T25 & T35 & T45 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                        & SI5 & SO5 & SD5 & SW5 & J15 & J25 & J35).
    pose proof (blkA_range AI _ _ _ F LA5 LBL5 m5 (p2, A2, 16400) HP5
                  ltac:(apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto))
      as (BKo & _ & BTo).
    unfold ab3_addr, ab3_size in BKo, BTo. cbn [fst snd] in BKo, BTo.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKo.
    img_num_in BKo.
    assert (DOR : 0 <= A2 /\ A2 + 16400 <= ATOP) by (clear - BKo BTo AL; lia).
    pose proof (proj1 (rw_app psegs m5 (ac_s1 F) flo (C8 hv' :: fhi)) FRC5) as [FLO5 FHI5].
    rewrite EFL in FHI5.
    pose proof (proj1 (rw_app psegs m5 (ac_s1 F + 568) [C8 hv'] fhi) FHI5) as [C568_5 _].
    assert (AF5 : aframeA F T X hv' sn st h2 fsv m5) by exact FRC5.
    assert (C192_5 : rw_cells psegs m5 (ac_s1 F + 192) [C8 (wz (V_A F + 208))])
      by exact (AFrameWA.aframe_wordA F T X hv' sn st h2 fsv m5 24 ltac:(lia) AF5).
    assert (C224_5 : rw_cells psegs m5 (ac_s1 F + 224) [C8 (wz (ac_fr F + 144))])
      by exact (AFrameWA.aframe_wordA F T X hv' sn st h2 fsv m5 28 ltac:(lia) AF5).
    assert (C232_5 : rw_cells psegs m5 (ac_s1 F + 232) [C8 (wz (ac_fr F + 128))])
      by exact (AFrameWA.aframe_wordA F T X hv' sn st h2 fsv m5 29 ltac:(lia) AF5).
    assert (C472_5 : rw_cells psegs m5 (ac_s1 F + 472) [C8 (wz A_A04_walk.A4_P51C)])
      by exact (AFrameWA.aframe_wordA F T X hv' sn st h2 fsv m5 59 ltac:(lia) AF5).
    assert (C568b : rw_cells psegs m5 (ac_s1 F + 568) [C8 (wz (bv_unsigned hv'))])
      by (rewrite Z_to_bv_bv_unsigned; exact C568_5).
    (* a4A_l's write set as local-write pieces *)
    set (W56 := [(Z.shiftr (ac_fr F) 3 + SHB + 16, Z.shiftr (ac_fr F) 3 + SHB + 17); (ac_fr F + 128, ac_fr F + 132);
                 (Z.shiftr (ac_fr F) 3 + SHB + 18, Z.shiftr (ac_fr F) 3 + SHB + 19); (ac_fr F + 144, ac_fr F + 148)]).
    assert (LP56 : A_inllwA.lw_piecesA F W56).
    { subst W56. change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)).
      unfold A_inllwA.lw_piecesA, A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, V_A, A_V_OFF.
      repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
    assert (FW56 : Forall (fun iv : Z * Z =>
                (ac_fr F + A_FK_LOC + Z.of_nat 96 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (96 + 4))
                \/ (ac_fr F + A_FK_LOC + Z.of_nat 112 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (112 + 4))
                \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 12 <= fst iv
                    /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 12))
                \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 14 <= fst iv
                    /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 14))
                \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)) W56).
    { subst W56. change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)). unfold A_FK_LOC.
      repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
    (* ==== a4A_l: pend / bits unpoisoned and zeroed ; the two NULL tests ; the scan's entry ==== *)
    eapply (A_A04_walk.a4A_l FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m5 pv (A2 + 16) (bv_unsigned hv')
              (Z_to_bv 8 (-8)) (Z_to_bv 8 (-8)) j128 j144);
      [ exact AMB | clear - FBL; img_num; lia
      | change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)); clear - SHR; img_num; lia
      | left; clear - FBL S1R; lia
      | left; change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)); clear - SHR S1R; lia
      | clear - S1R; lia | clear - S1R; lia | exact PVR | clear - DOR AH; lia | apply bv_unsigned_in_range
      | exact MI5 | exact S165 | exact S185 | exact PD5 | exact BT5 | exact C192_5 | exact C224_5 | exact C232_5
      | exact C472_5 | exact SO5 | exact C568b
      | change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)); eapply rng_sub; [exact FFRS1| lia| lia]
      | eapply rng_sub; [exact FFR1| lia| lia] | exact FIMG1
      | eapply rng_sub; [exact FSTK1| clear - S1R; lia| clear - S1R TOP ESPn; lia]
      | eapply rng_sub; [exact FSTK1| clear - S1R; lia| clear - S1R TOP ESPn; lia]
      | eapply rng_sub; [exact FSTK1| clear - S1R; lia| clear - S1R TOP ESPn; lia]
      | eapply rng_sub; [exact FSTK1| clear - S1R; lia| clear - S1R TOP ESPn; lia] | | ].
    - (* ===== want_def gave NULL (sc_out is never NULL here): SKIP ===== *)
      intros m6 MU56 WM56 MI6 C166 C186 C1286 C1446 PZ q10 q12.
      destruct PZ as [P0|D0]; [| exfalso; clear - D0 DOR; lia].
      eapply (A_A04_walk.a4A_p0 FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m6 (Z_to_bv 8 4) (Z_to_bv 8 4));
        [ exact AMB | exact MI6 | exact C166 | exact C186
        | change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)); eapply rng_sub; [exact FFRS1| lia| lia] | ].
      intros m7 MU67 WM67 MI7 C167 C187.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WR as (X0 & _); exfalso; clear - X0 P0; lia|].
      assert (MU57 : munch W56 m5 m7).
      { eapply munch_trans; [exact MU56|]. intros x Hx. apply MU67. subst W56. clear - Hx. cbn [outside] in Hx |- *. tauto. }
      pose proof (wmono_trans psegs _ _ _ WM56 WM67) as WM57.
      destruct (A_inllwA.minvc_lwA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNG1 d3 s1' m5 m7 c3
                  LA5 LBL5 errv5 W56 AOKs MO5 MU57 WM57 MI7 LP56) as [MC7 PR57].
      assert (FRC7 : rw_cells psegs m7 (ac_s1 F) (flo ++ C8 hv' :: fhi)).
      { eapply rw_cells_transport; [exact FRC5| exact MU57| exact WM57|]. rewrite FSZw.
        apply (A_inllwA.lw_pieces_disjoint F W56 _ _ LP56); right;
          unfold V_A, A_V_OFF, A_FK_LSH_HI; clear - FBL SHR S1R; lia. }
      assert (REST7 : A_inllwA.loc_rest2A (ac_fr F) 96 4 12 112 4 14 m7)
        by exact (A_inllwA.loc_rest2_lwA F 96 4 12 112 4 14 m5 m7 W56 AOKs ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia)
                    ltac:(lia) ltac:(lia) MU57 FW56 REST5).
      change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)) in MU67, C167, C187.
      assert (PD7 : rw_cells psegs m7 (ac_fr F + 128) [C4 (wz 0)]).
      { eapply rw_cells_transport; [exact C1286| exact MU67| exact WM67|]. cbn [disjoint_from cells_size csize].
        clear - SHV. repeat split; try exact I; lia. }
      assert (BT7 : rw_cells psegs m7 (ac_fr F + 144) [C4 (wz 0)]).
      { eapply rw_cells_transport; [exact C1446| exact MU67| exact WM67|]. cbn [disjoint_from cells_size csize].
        clear - SHV. repeat split; try exact I; lia. }
      apply evt_done. cbv beta iota.
      apply A_hsiteA.implMDA_retD'.
      apply evt_done.
      pose proof (ATopKitA.mf_of_mfA _ _ _ MF13) as MF13'.
      eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG1 4%N DSL_SKIP d d3 s1' T X hv' sn st h2 fsv m m7);
        [unfold DSL_SKIP; lia|].
      eapply (endR4 F RNG RNG1 d d3 s1' m m7 c3 T X hv' sn st h2 fsv 6);
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC7 | exact FRC7
        | exact (afk_join4 F m7 _ _ REST7 PD7 BT7 C167 C187)
        | eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact P01| exact WVA]|];
          eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR13| exact WVA]|];
          eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact P34| exact WVA]|];
          eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact P45| exact WVA]|
                                               exact PR57]
        | exact DI3 | exact MF13' | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ].
    - (* ===== a stream and sc_out: the model's hstore (n | DEF_USED) and the inlined dsl_hset ===== *)
      intros m6 MU56 WM56 MI6 C166 C186 C1286 C1446 PNZ DNZ.
      destruct w as [[[[slot hnv] z] ds]|]; [| destruct WR as [PV0 _]; exfalso; clear - PV0 PNZ; lia].
      destruct WR as (PVP & SLT & HNR & NTH & PWSL & HVE).
      assert (HV' : hv' = wz hnv)
        by (rewrite HVE; destruct (Z.eqb_spec (ac_s1 F + 568) 0) as [E0|E0]; [exfalso; clear - E0 S1R; lia| reflexivity]).
      clear HVE. subst hv'.
      apply evt_done. cbv beta iota.
      replace (bv_unsigned (wz hnv)) with hnv
        by (rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 64) with (2 ^ 64); symmetry;
            apply Z.mod_small; clear - HNR; lia).
      (* the model: sc_out is there (scratch_okA) ; the slot's n := n | DEF_USED *)
      rewrite T25. cbn [negb].
      unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
      change (sd_h d3 (set_nthN slot (d_h d3) {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hnv DEF_USED |}))
        with (A_refileS.refile_dA d3 slot z ds (Z.lor hnv 256)).
      apply im_prefix.
      (* ---- the invariant at m6: the two locals and their shadow bytes (A_inllwA) ---- *)
      destruct (A_inllwA.minvc_lwA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNG1 d3 s1' m5 m6 c3
                  LA5 LBL5 errv5 W56 AOKs MO5 MU56 WM56 MI6 LP56) as [MC6 PR56].
      assert (FRC6 : rw_cells psegs m6 (ac_s1 F) (flo ++ C8 (wz hnv) :: fhi)).
      { eapply rw_cells_transport; [exact FRC5| exact MU56| exact WM56|]. rewrite FSZw.
        apply (A_inllwA.lw_pieces_disjoint F W56 _ _ LP56); right;
          unfold V_A, A_V_OFF, A_FK_LSH_HI; clear - FBL SHR S1R; lia. }
      assert (REST6 : A_inllwA.loc_rest2A (ac_fr F) 96 4 12 112 4 14 m6)
        by exact (A_inllwA.loc_rest2_lwA F 96 4 12 112 4 14 m5 m6 W56 AOKs ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia)
                    ltac:(lia) ltac:(lia) MU56 FW56 REST5).
      change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)) in C166, C186.
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d3 s1' m6 c3) MC6) as (LA6 & LBL6 & errv6 & MO6).
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
        by (rewrite KH2, KH1; exact NTH).
      assert (PLP3 : 0 < zlength (d_prog d3)) by (rewrite KP2, KP1; exact PLP1).
      (* ==== the inlined dsl_hset, the invariant closed at n | DEF_USED (A_A04_hset) ==== *)
      eapply (A_A04_hset.hset4_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF REFILE F FR1 fc1 (ac_s1 F) (ac_fr F)
                RNG1 d3 s1' m6 c3 LA6 LBL6 errv6 slot z ds hnv pv);
        [ exact AOKs | exact MO6 | exact DI3 | exact PLP3 | exact VLO | exact FV3 | exact SLT | exact NTH3
        | exact PWSL | exact HNR | exact PVR | ].
      intros m7 c7 MC7 DI7 PWS7 MU67 WM67 MI7 PR67 h13 h14 h15 h16.
      set (d7 := A_refileS.refile_dA d3 slot z ds (Z.lor hnv 256)) in *.
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d7 s1' m7 c7) MC7) as (LA7 & LBL7 & errv7 & MO7).
      assert (HL3 : length (d_h d3) = 16%nat) by exact (vw_h_len _ WF5).
      assert (NTH7 : nthN slot (d_h d7) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hnv 256 |}).
      { subst d7. unfold A_refileS.refile_dA. rewrite A_hsiteA.d_h_sd_hA. apply A_hsiteA.nthN_set_nthN_sameA. rewrite HL3.
        clear - SLT. lia. }
      assert (PWS7' : nthN slot (pws c7) 0 = pv) by (rewrite PWS7; exact PWSL).
      (* the stream's block: below ATOP (for the frame's and the locals' rides) *)
      destruct (A_A04_cur.slot_blk4A AI glob_shzA F RNG1 d7 s1' m7 c7 LA7 LBL7 errv7 slot z ds (Z.lor hnv 256) pv MO7 SLT
                  NTH7 PWS7') as (_ & psb & Asb & ksb & _ & _ & _ & EPVb & BSZb & ABRb & _).
      pose proof ABRb as (_ & _ & BTb & _).
      assert (PVT : 0 < pv /\ pv + 112 <= ATOP) by (clear - EPVb BSZb BTb PVP; lia).
      (* ==== NF: the stream's cursors, the invariant closed (A_A04_cur) ==== *)
      eapply (A_A04_cur.nf4_closeA AI glob_shzA REFILE F FR1 fc1 (ac_fr F) RNG1 d7 s1' m7 c7 LA7 LBL7 errv7 slot z ds
                (Z.lor hnv 256) pv (A2 + 16));
        [ exact AOKs | exact ESP | exact MO7 | exact DI7 | exact SLT | exact NTH7 | exact PWS7' | clear - DOR AH; lia | ].
      intros m8 MC8 MU78 WM78 MI8 PR78 CU08 CU248 y10 y13.
      (* ---- target_run's frame at m8 (hset wrote V's slot cell, NF the stream's cursors) ---- *)
      assert (FRC8 : rw_cells psegs m8 (ac_s1 F) (flo ++ C8 (wz hnv) :: fhi)).
      { eapply rw_cells_transport; [| exact MU78| exact WM78|].
        - eapply rw_cells_transport; [exact FRC6| exact MU67| exact WM67|]. rewrite FSZw. cbn [disjoint_from].
          split; [| exact I]. right. unfold VSIZE in VLO. clear - VLO SLT S1R. lia.
        - rewrite FSZw. cbn [disjoint_from]. clear - PVT S1R. repeat split; try exact I; lia. }
      assert (AF8 : aframeA F T X (wz hnv) sn st h2 fsv m8) by exact FRC8.
      (* ==== oc <- dsl_bounded Lz SC_OUT: the model ; the two inlined byte reads and a4A_b, closed (A_A04_ub) ==== *)
      apply evt_done. cbv beta.
      apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_bounded Lz SC_OUT) (ArmKitM1A.boundedDA SC_OUT));
        [intros st0; apply ArmKitM1A.dsl_bounded_runA|].
      apply im_prefix.
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d7 s1' m8 c7) MC8) as (LA8 & LBL8 & errv8 & MO8).
      assert (PLP7 : 0 < zlength (d_prog d7)) by exact PLP3.
      pose proof MO8 as (_ & REL8 & WF8 & _).
      (* a1 still holds the frame's end as the second choice read left it: it is V's at c7 too (the model's d_fe) *)
      assert (EFE : mv_frame_end c2 = mv_frame_end c7).
      { pose proof REL8 as (_ & _ & _ & _ & E58 & _). pose proof REL5 as (_ & _ & _ & _ & E55 & _).
        rewrite E58. exact E55. }
      rewrite EFE.
      set (lvz := u8_val c1 P mod 11 - 1) in *.
      set (stz := u8_val c2 P mod 5) in *.
      eapply (A_A04_ub.ub4_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF REFILE F FR1 fc1 (ac_fr F) RNG1 d7 s1' m8 c7 LA8 LBL8
                errv8 slot z ds (Z.lor hnv 256) pv (A2 + 16) (Z.of_N 4) lvz stz T X (wz hnv) sn st h2 fsv);
        [ exact AOKs | exact ESP | exact FP1 | exact MO8 | exact DI7 | exact PLP7 | exact SLT | exact NTH7 | exact PWS7'
        | exact FSV | exact AF8 | exact CU08 | exact CU248 | ].
      intros m9 MC9 DI9 MI9 PR89 IK89 AF9 CU09 CU249 CU329 OCR9 g13.
      set (d9 := snd (ArmKitM1A.boundedDA SC_OUT d7)) in *.
      set (oc := Z.of_N (fst (ArmKitM1A.boundedDA SC_OUT d7))) in *.
      set (c9 := set_pc c7 (u16_pc c7 (to_bytes (d_prog d7)))) in *.
      set (X9 := A_A04_ub.ascr_b4 X pv (Z.of_N 4) lvz stz) in *.
      (* ---- the slot at d9 / c9 ; sc_out's pointer cell at m9 (every store since m5 lies above the image) ---- *)
      pose proof (ArmKitM1A.bounded_sim hp (ac_pay F) (ac_cfg F) SC_OUT d7 c7 REL8 WF8) as (_ & _ & _ & K79).
      pose proof K79 as (_ & _ & _ & KH79 & _).
      assert (NTH9 : nthN slot (d_h d9) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hnv 256 |})
        by (rewrite KH79; exact NTH7).
      assert (PWS9 : nthN slot (pws c9) 0 = pv) by exact PWS7'.
      assert (SO9 : rw_cells psegs m9 AddrA.d_sc_out [C8 (wz (A2 + 16))]).
      { apply IK89; [clear; lia| cbn; clear; lia|].
        eapply rw_cells_transport; [| exact MU78| exact WM78|].
        - eapply rw_cells_transport; [| exact MU67| exact WM67|].
          + eapply rw_cells_transport; [exact SO5| exact MU56| exact WM56|]. cbn [cells_size csize].
            apply (A_inllwA.lw_pieces_disjoint F W56 _ _ LP56); left;
              unfold A_FK_LOC, A_FK_LSH_LO; clear - FBL SHR; lia.
          + cbn [disjoint_from cells_size csize]. clear - VIM SLT. repeat split; try exact I; lia.
        - cbn [disjoint_from cells_size csize]. clear - PVT EPVb BSZb ABRb.
          destruct ABRb as (BKb & _).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKb.
          repeat split; try exact I; lia. }
      (* ==== the model (r2: no refusal tests) ; the guard facts par4A takes, at the slot's stream ==== *)
      apply evt_done. cbv beta.
      rewrite LVB, STB.
      replace (-1 + u8_val c1 P mod 11) with lvz by (unfold lvz; ring).
      assert (LV9 : -1 <= lvz <= 9)
        by (unfold lvz; pose proof (Z.mod_pos_bound (u8_val c1 P) 11 eq_refl) as X0; clear - X0; lia).
      assert (ST9 : 0 <= stz <= 4)
        by (unfold stz; pose proof (Z.mod_pos_bound (u8_val c2 P) 5 eq_refl) as X0; clear - X0; lia).
      assert (LVR9 : -2^31 <= lvz < 2^31) by (clear - LV9; lia).
      assert (STR9 : -2^31 <= stz < 2^31) by (clear - ST9; lia).
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d9 s1' m9 c9) MC9) as (LA9 & LBL9 & errv9 & MO9).
      destruct (A_A04_cur.slot_blk4A AI glob_shzA F RNG1 d9 s1' m9 c9 LA9 LBL9 errv9 slot z ds (Z.lor hnv 256) pv MO9 SLT
                  NTH9 PWS9) as (HA9 & _ & _ & _ & _ & SREP9 & _).
      (* flush / deflate_bad: the representation's own conjunct (      's projection) *)
      pose proof (ATopKitA.srep_defA_rdiA _ _ _ _ _ _ SREP9) as RDI9.
      (* d2 / c1: the slot's stream is want_def's answer, which has dsk_blk (BWK1) *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.BlkSiteA.wk_someA _ _ _ _ BWK1) as BLK9.
      assert (ED2 : ZArmsD.dslp_params_d2 ds lvz stz = false)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd.ZdRdiBlkDefU.lf2_d2_false ds lvz stz (proj1 BLK9)).
      assert (EC1 : ZArmsD.dslp_params_c1 ds lvz stz = false)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd.ZdRdiBlkDefU.symlo_c1_false ds lvz stz (proj2 BLK9)).
      apply (A_hsiteA.implMDA_run_bind RNG1 _ (fun d0 => (hd_lookup (zt_heads (d_t d0)) (ds_gzhead ds), d0)));
        [intros s0'; reflexivity|].
      cbv beta. cbn [fst snd].
      assert (ECND : ZArmsD.dslp_params_flush ds lvz stz
                     && ZArmsD.dslp_deflate_bad (hd_lookup (zt_heads (d_t d9)) (ds_gzhead ds)) ds 0 oc Z_BLOCK = false)
        by (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd.ZdNoGuardU.rdi_deflate_bad_false
                       (hd_lookup (zt_heads (d_t d9)) (ds_gzhead ds)) ds z 0 oc Z_BLOCK RDI9); apply andb_false_r).
      destruct (DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d9)) (ds_gzhead ds)) ds
                  {| zc_input := []; zc_avail_out := oc; zc_strm := z |} lvz stz) as [ds' zr] eqn:ESPM.
      cbv beta iota zeta.
      destruct (deflatePending14_m ds') as [[prc pend] pbits] eqn:EPD.
      cbv beta iota zeta.
      apply A_hsiteA.implMDA_modify_bind. cbv beta.
      apply im_prefix.
      (* ==== deflateParams and the re-file (A_A04_par) ==== *)
      pose proof AF9 as FR9. unfold aframeA in FR9.
      set (fr9 := aframe_cells (ac_fr F) T X9 (wz hnv) sn st h2 fsv) in *.
      assert (FSZ9 : Z.of_nat (cells_size fr9) = 704) by exact (AFrameWA.aframe_sizeA _ _ _ _ _ _ _ _ FSV).
      eapply (A_A04_par.par4A AI glob_shzA PARAMS REFILEO FHB FGEO GS_TT GS_CK F FR1 fc1 RNG1 d9 s1' m9 c9 slot z ds
                (Z.lor hnv 256) pv lvz stz (A2 + 16) oc fr9);
        [ exact AOKs | exact ESP | exact FP1 | exact MC9 | exact DI9 | exact FRM1 | exact SLT | exact NTH9 | exact PWS9
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd.ZdHdrpApiU.used_set hnv) | exact LVR9 | exact STR9 | exact OCR9
        | clear - DOR AH; lia | exact FR9 | exact CU09 | exact CU249 | exact CU329 | exact SO9
        | exact (proj1 (andb_false_iff _ _) ECND) | exact ED2 | exact EC1 | reflexivity | ].
      intros mQ fcQ ds2 zr2 n5 n6 n7 n11 n12 n13 n14 n15 n16 n17 n28 n29 n30 n31 ESPQ MCQ DIQ FCQ MIQ PRQ IKQ FRQ RCRQ CU0Q
             CU24Q OBAQ OLENQ OBYQ.
      rewrite ESPM in ESPQ. injection ESPQ as E1 E2. subst ds2 zr2.
      (* ---- the re-filed D-state d10 and the slot ---- *)
      set (d10 := A_refileS.refile_dA d9 slot (zr_strm zr) ds' (Z.lor hnv 256)) in *.
      change (sd_h d9 (set_nthN slot (d_h d9) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds');
                                                 h_n := Z.lor hnv DEF_USED |})) with d10.
      pose proof (vw_h_len _ (di_wf _ DI9)) as HL9.
      assert (NTH10 : nthN slot (d_h d10) h_empty
                      = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv 256 |}).
      { subst d10. unfold A_refileS.refile_dA. rewrite A_hsiteA.d_h_sd_hA. apply A_hsiteA.nthN_set_nthN_sameA.
        rewrite HL9. clear - SLT. lia. }
      (* ---- the meter to d10: MF13, the two hputs and bounded's prstep ---- *)
      assert (MF10 : mfA 6 d d10).
      { assert (MF37 : mfA 0 d3 d7) by (subst d7; unfold A_refileS.refile_dA; apply mfA_hput4; exact PC3).
        pose proof (mfa_pc _ _ _ MF37) as X3. pose proof (mfa_fe _ _ _ MF37) as X4.
        assert (MF79 : mfA 0 d7 d9)
          by (apply mfA_prstep4; [apply ArmKitM1A.boundedD_prstep| clear - PC3 X3 X4; lia]).
        pose proof (mfa_pc _ _ _ MF79) as X5. pose proof (mfa_fe _ _ _ MF79) as X6.
        assert (MF910 : mfA 0 d9 d10)
          by (subst d10; unfold A_refileS.refile_dA; apply mfA_hput4; clear - PC3 X3 X4 X5 X6; lia).
        replace 6 with (6 + 0 + 0 + 0) by reflexivity.
        eapply mfA_trans4; [eapply mfA_trans4; [eapply mfA_trans4; [exact MF13| exact MF37| lia| lia]| exact MF79| lia| lia]
                          | exact MF910| lia| lia]. }
      pose proof (mfa_pc _ _ _ MF10) as PC10. pose proof (mfa_fe _ _ _ MF10) as FE10.
      pose proof (mfa_out_bytes _ _ _ MF10) as OB10.
      assert (SOQ : rw_cells psegs mQ AddrA.d_sc_out [C8 (wz (A2 + 16))])
        by exact (IKQ AddrA.d_sc_out [C8 (wz (A2 + 16))] ltac:(lia) ltac:(cbn; lia) SO9).
      (* ---- the locals at mQ: hset, NF, the bounded read and deflateParams keep the callers' frames ---- *)
      assert (PR6Q : presFA AI F (winVA F) m6 mQ).
      { eapply (A_hsiteA.presFA_transA AI F); [exact PR67|].
        eapply (A_hsiteA.presFA_transA AI F); [exact PR78|].
        eapply (A_hsiteA.presFA_transA AI F); [exact PR89| exact PRQ]. }
      assert (RESTQ : A_inllwA.loc_rest2A (ac_fr F) 96 4 12 112 4 14 mQ)
        by exact (A_inllwA.loc_rest2_keepVA AI F 96 4 12 112 4 14 m6 mQ AOKs ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia)
                    ltac:(lia) ltac:(lia) PR6Q REST6).
      assert (C128Q : rw_cells psegs mQ (ac_fr F + 128) [C4 (wz 0)]).
      { apply (A_inllwA.lw_keepVA AI F m6 mQ _ _ AOKs PR6Q C1286). left. cbn [cells_size csize].
        unfold A_FK_LOC, V_A, A_V_OFF. lia. }
      assert (C144Q : rw_cells psegs mQ (ac_fr F + 144) [C4 (wz 0)]).
      { apply (A_inllwA.lw_keepVA AI F m6 mQ _ _ AOKs PR6Q C1446). left. cbn [cells_size csize].
        unfold A_FK_LOC, V_A, A_V_OFF. lia. }
      assert (S16Q : rw_cells psegs mQ (shadow_of (ac_fr F) + 16) [C1 (Z_to_bv 8 4)]).
      { apply (A_inllwA.lw_keepVA AI F m6 mQ _ _ AOKs PR6Q C166). right. cbn [cells_size csize].
        unfold A_FK_LSH_LO, A_FK_LSH_HI. lia. }
      assert (S18Q : rw_cells psegs mQ (shadow_of (ac_fr F) + 18) [C1 (Z_to_bv 8 4)]).
      { apply (A_inllwA.lw_keepVA AI F m6 mQ _ _ AOKs PR6Q C186). right. cbn [cells_size csize].
        unfold A_FK_LSH_LO, A_FK_LSH_HI. lia. }
      assert (SHI : AddrA.img_hi <= shadow_of (ac_fr F) + 4) by (clear - SHR; img_num; lia).
      pose proof (shmap4 (ac_fr F) mQ _ _ SHI RESTQ S16Q S18Q) as MAPQ.
      assert (AFQ : aframeA F T X9 (wz hnv) sn st h2 fsv mQ) by exact FRQ.
      (* ==== deflatePending (A_A04_tl.pend4A) ==== *)
      eapply (A_A04_tl.pend4A AI glob_shzA GS_ACI ACI_FILE ACI_BUF PEND F FR1 fcQ RNG1 d10 s1' mQ c9 slot (zr_strm zr) ds' (Z.lor hnv 256) pv (zr_rc zr) lvz stz (A2 + 16)
                T X9 (wz hnv) sn st h2 fsv
                (wz (A2 + 16 + Z.of_nat (length (zr_output zr)))) (wz (oc - Z.of_nat (length (zr_output zr))))
                (to_bytes (zr_output zr)));
        [ exact AOKs | exact ESP | exact FP1 | exact MCQ | exact FCQ | exact SLT | exact NTH10 | exact PWS9 | exact RCRQ
        | exact FSV | exact AFQ | reflexivity | reflexivity | exact C128Q | exact C144Q | exact S16Q | exact S18Q
        | exact MAPQ | exact CU0Q | exact CU24Q | exact SOQ | clear - DOR AH; lia | exact OBAQ
        | unfold to_bytes; rewrite length_map; clear - OLENQ OCR9; lia | ].
      intros prc' pend' pbits' mN0 fcN0 tz5 tz6 tz7 tz17 tz28 tz29 tz30 tz31 EPD' PDR PBR MCN0 FCN0 MIN0 PRN0 MUN0 WMN0 PCN0
             BCN0 FRN0 C0N0 C24N0 SON0 OBAN0.
      rewrite EPD in EPD'. injection EPD' as E1 E2 E3. subst prc' pend' pbits'.
      (* ---- the locals at mN0: deflatePending wrote the two cells, the free stack and word 248 ---- *)
      assert (KXQN : forall a, (ac_fr F + A_FK_LOC <= a < V_A F
                                \/ shadow_of (ac_fr F) + A_FK_LSH_LO <= a < shadow_of (ac_fr F) + A_FK_LSH_HI) ->
                      ~ (ac_fr F + 128 <= a < ac_fr F + 132) -> ~ (ac_fr F + 144 <= a < ac_fr F + 148) ->
                      mN0 (Mem.wa a) = mQ (Mem.wa a)).
      { intros a Ha N1 N2. apply MUN0.
        assert (AR : 0 <= a < 2^64 /\ a < ac_lo F)
          by (unfold A_FK_LOC, V_A, A_V_OFF, A_FK_LSH_LO, A_FK_LSH_HI in Ha; clear - Ha FBL SHR AH S1R; lia).
        rewrite Mem.wa_unsigned by exact (proj1 AR). cbn [outside]. clear - N1 N2 AR LO1. repeat split; try exact I; lia. }
      assert (RESTN : A_inllwA.loc_rest2A (ac_fr F) 96 4 12 112 4 14 mN0).
      { apply (A_inllwA.loc_rest2_agreeA (ac_fr F) 96 4 12 112 4 14 mQ mN0 ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia)
                 ltac:(lia) ltac:(lia) RESTQ).
        intros a Ha. apply KXQN; unfold A_FK_LOC, A_FK_LOCSZ, V_A, A_V_OFF, A_FK_LSH_LO, A_FK_LSH_HI in *;
          clear - Ha SHV; lia. }
      assert (S16N0 : rw_cells psegs mN0 (shadow_of (ac_fr F) + 16) [C1 (Z_to_bv 8 4)]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact S16Q|]. intros a Ha. cbn in Ha.
        apply KXQN; [right; unfold A_FK_LSH_LO, A_FK_LSH_HI; lia| clear - Ha SHV; lia| clear - Ha SHV; lia]. }
      assert (S18N0 : rw_cells psegs mN0 (shadow_of (ac_fr F) + 18) [C1 (Z_to_bv 8 4)]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact S18Q|]. intros a Ha. cbn in Ha.
        apply KXQN; [right; unfold A_FK_LSH_LO, A_FK_LSH_HI; lia| clear - Ha SHV; lia| clear - Ha SHV; lia]. }
      set (XN := AFrameWA.ascr_set248 X9 (zr_rc zr)) in *.
      (* ==== the note, the report or none, note_msg, the cursors cleared, the poison (A_A04_tl.fin4A) ==== *)
      eapply (A_A04_tl.fin4A AI glob_shzA GS_ACI ACI_FILE ACI_BUF NSITE REFILE REPORT NMSG FHB ZERRA F FR1 fcN0 RNG1 d10 s1' mN0 c9 slot (zr_strm zr) ds' (Z.lor hnv 256) pv (zr_rc zr) lvz stz pend pbits
                (A2 + 16) oc (zr_output zr) T XN (wz hnv) sn st h2 fsv);
        [ exact AOK | exact ESP | exact FP1 | exact MCN0 | exact DIQ | exact FCN0 | clear - PC10 FE10 RM1; lia
        | unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; clear - OB10 RM3; lia
        | exact SLT | exact NTH10 | exact PWS9 | exact LVR9 | exact STR9 | exact RCRQ | exact PDR | exact PBR
        | exact FSV | exact FRN0 | reflexivity | reflexivity | reflexivity | reflexivity | exact S16N0 | exact S18N0
        | exact C0N0 | exact C24N0 | exact SON0 | clear - DOR AH; lia | exact OBAN0 | exact OBYQ | exact OLENQ
        | exact OCR9 | ].
      (* ==== the clamp entry: the locals joined back, the walk's post ==== *)
      intros RNGX dX sX mX cX FRX fcX ey1 ey5 ey6 ey7 ey11 ey12 ey13 ey14 ey15 ey16 ey17 ey28 ey29 ey30 ey31 FPLX MCX
             DIX MFX FCX PRX AFX KXLX S16X S18X.
      cbv beta.
      apply evt_done.
      assert (RESTX : A_inllwA.loc_rest2A (ac_fr F) 96 4 12 112 4 14 mX).
      { apply (A_inllwA.loc_rest2_agreeA (ac_fr F) 96 4 12 112 4 14 mN0 mX ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia)
                 ltac:(lia) ltac:(lia) RESTN).
        intros a Ha. apply KXLX; unfold A_FK_LOC, A_FK_LOCSZ, V_A, A_V_OFF, A_FK_LSH_LO, A_FK_LSH_HI in *;
          clear - Ha SHV; lia. }
      assert (PDX : rw_cells psegs mX (ac_fr F + 128) [C4 (wz pend)]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact PCN0|]. intros a Ha. cbn in Ha.
        apply KXLX; [left; unfold A_FK_LOC, V_A, A_V_OFF; lia| clear - Ha SHV; lia| clear - Ha SHV; lia]. }
      assert (BTX : rw_cells psegs mX (ac_fr F + 144) [C4 (wz pbits)]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact BCN0|]. intros a Ha. cbn in Ha.
        apply KXLX; [left; unfold A_FK_LOC, V_A, A_V_OFF; lia| clear - Ha SHV; lia| clear - Ha SHV; lia]. }
      assert (FPLEX : fpk (ac_L F) RNG RNGX)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE1| exact FPLX]).
      assert (FPX : fpA F RNGX)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG1 RNGX RNG _ _ m AOKs HP FPLX FP1).
      assert (MFDX : mf 9 d dX).
      { replace 9 with (6 + 3) by reflexivity.
        eapply mf_trans; [exact (ATopKitA.mf_of_mfA _ _ _ MF10)| exact MFX| lia| lia]. }
      assert (RCX : 0 <= rc_okZ (zr_rc zr) < 2^64)
        by (unfold rc_okZ, DSL_OK, DSL_LIBERR; destruct (zr_rc zr =? Z_OK); lia).
      eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNGX 4%N (rc_okZ (zr_rc zr)) d dX sX T XN (wz hnv)
                sn st h2 fsv m mX); [exact RCX|].
      eapply (endR4 F RNG RNGX d dX sX m mX cX T XN (wz hnv) sn st h2 fsv 9);
        [ exact FPLEX | exact FPX | exact ESP | exact AOK | exact MCX | exact AFX
        | exact (afk_join4 F mX _ _ RESTX PDX BTX S16X S18X)
        | eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact P01| exact WVA]|];
          eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR13| exact WVA]|];
          eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact P34| exact WVA]|];
          eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact P45| exact WVA]|];
          eapply (ASpPres.presFA_trans AI F); [exact PR56|];
          eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR6Q| exact WVA]|];
          eapply (ASpPres.presFA_trans AI F); [exact PRN0| exact PRX]
        | exact DIX | exact MFDX | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FCX ].
  Qed.
End Arm4A.

(** ===== THE ROW:                 edition 2 (RA-1 instance), RA-2's LAWS bundle; the P-form lift (                 ) ===== *)
Section A04Inst.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPi := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation LIBi := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

  (** the op's equation (   ) *)
  Hypothesis Z4 : zstepD 4%N = ZArmsGen.op_def_params_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  (** RA-2: the ASan law bundle, at the instance *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the site statements (the core's, at the instance) *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIBi LibRepA.hpA AI glob_shzA.
  Hypothesis NSITE : A_nsiteS.note_siteA_stmt LIBi LibRepA.hpA AI glob_shzA.
  Hypothesis REPORT : A_rsiteS.report_siteA_stmt LIBi LibRepA.hpA AI glob_shzA.
  Hypothesis NMSG : A_notemsgS.note_msg_siteAo_stmt LIBi LibRepA.hpA AI glob_shzA.
  (** the library calls and the re-files *)
  Hypothesis PEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePending_stmtA.
  Hypothesis REFILE : A_refileS.refile_defA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI glob_shzA.
  Hypothesis PARAMS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdParamsStmtA.deflateParams_stmtA AI.
  Hypothesis REFILEO : A_refileOS.refile_def_outA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI glob_shzA.
  (** the allocator's laws and the image tables' shadow (not in LAWS; the composition closes them: A_A20 / A_A06's forms) *)
  Hypothesis FGEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_geo_a AI.
  Hypothesis GS_TT : forall L RNG st LB m, AHEAPi L RNG st LB m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.TreesApiF6a.trees_tab_shz m.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_hb_a AI.
  Hypothesis ZERRA : forall (m : mem) err p, mem_inv psegs m -> glob_shzA m -> -6 <= err <= 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs (fun _ => None)
      (AddrA.d_z_errmsg + 8 * (2 - err)) 8 p ->
    0 < p mod 2^64 /\ A_notemsgS.msg_strA m (p mod 2^64) (ZApiMisc.zmsg (MSG_ERR err)).
  (** the budget lift's two pure model facts for op 4 (   ,    ), at BudKeepC.PSd (the placed instance lemmas
      BudConcA.bud_keep_paramsA / BlkConcA.blk_keep_paramsA are at PSd) *)
  Hypothesis BK4 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 4%N.
  Hypothesis BKK4 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 4%N.

  (**                 edition 2's A_A04_stmt, its body word for word: the P form lifted to the B form at PSd with
      ZdBudLiftA.MPS_A (ArmBudA2.arm_stmtAxB_ofP, as ZdBudLiftA.LIFT_A13), then to the TSB form *)
  Theorem A_A04_body :
    ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBi LibRepA.hpA AI glob_shzA exit_kitA 4%N.
  Proof.
    destruct LAWS as [LSF LFF LGS LFILE LBUF LRSEG LBUFH LDSLC LERRNO LGOT LSTDC LAUXV LSSP].
    apply ArmBudAS.arm_stmtAxTSB_ofB.
    eapply ArmBudA2.arm_stmtAxB_ofP with (PS := BudKeepC.PSd);
      [ intros; eapply ZdBudLiftA.MPS_A; eassumption | eapply params_AP; eassumption | exact BK4 | exact BKK4 ].
  Qed.

                                           
  Theorem A_A04_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A04.A_A04_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A04.A_A04_stmt. exact A_A04_body. Qed.
End A04Inst.
