(*                      (row A_A08, the ASan twin of arm 8 on r2): THE r2 PORT of relabel e12's                           
   (        A8_headA r1,       ; replay count 0) onto my r2 walk (      D17b/DUA/Tr2/Sp/A8_segA .. A8_segD).
   r2 CHANGES (                         ): the entry's register file is r2's ArmStmtA.arm_regsA (op 8 in s4; s6 = SHB,
   s7 = shadow_of fr, s8 = fr + 160, s9 = V + 576, s10 = V, s11 = V + 192); a8A_s2 sets s8 := 2 and every refusal
   before A8_Z (want_def gave no stream; deflateReset failed) jumps STRAIGHT to the clamp target_run+0x5660
   (A8_segA.A8_X = A_tr_tailA.A_T_CLAMP) with s8 = 2 = DSL_SKIP, s4 = 8 and s6 = SHB intact: [skip8A] closes there by
   arm_clampQ_introA (11-15's end block + 0x55dc and its a8A_x are gone); a8A_s3 re-reads &V.h[0].n from the frame's
   word 192 (11-15: 176); A8_Z is target_run+0x491c; [KZ]'s register file is r2's at A8_Z (a3 = rewound, s3 = the
   stream, s8 = 2, s2 / s5 as at the entry); r2's arm_clampQA has no s10 argument.
   SECTION HYPOTHESIS [MINVG]: the statement of A_hputLA.minv_closeG at hp AI glob_shzA GS_ACI ACI_FILE ACI_BUF, word
   for word          's A_hputLA b010f6fa (placed by       l0bn): the row proof A_A08_proof discharges it by that
   lemma (11-15 cited it directly; it was unpublished when this port was written). A4_ubA.minvc_vw4u: edition 2,
   placed (      l0bm).
   THE 11-15 HEADER FOLLOWS.
   r1 = r0          OVER THE CONTRACT SET r4 (          ): NO STATEMENT CHANGED; the want_def site's out-slot
   bullet `clear - EFL ESPn; lia` right after the frame's equation.
   r0 (      ,                 ,           ; G2 piece 3, the ASan ORIGINAL image; arm 8 [def_header], MINE). UNREAD.
   ARM 8's HEAD: from the arm's entry in target_run (the contract's register file, s5 = 8) to target_run + 0x4ba0
   (A8_segA.A8_Z: a deflate stream in hand, the inlined dsl_zalloc of the gz_header next), with THE REST OF THE ARM
   AS ONE CONTINUATION PREMISE [KZ] (the model's A8_modelA.a8A_bodyM, to       's walk post A_tr_closeA.arm_clampQA).
   The two exits before A8_Z are closed here (want_def gave no stream; deflateReset failed): both reach the arm's end
   block + 0x55dc with s6 = 2 (DSL_SKIP) and go to the clamp entry (lemma [skip8A], which the later stages cite for
   their own refusals).
   A LEMMA WITH A PREMISE, NOT THE CONTRACT's STATEMENT. Concrete library representation (LibRepA.librepA at the four
   concrete predicates): the re-file after deflateReset is concrete (A8_tailA.refile_defA_zok).
   THE PATH (the patched DUA/Sp/A8A.v's arm8_A, l.240-743, restated over the original's code: no dsl_step entry, no
   fake frame of dsl_step; the frame is target_run's, the out slot is its word 568):
   a8A_s1 (the out slot := 0) ; the invariant closed over that stack word (A4_ubA.minvc_vw4u) ; want_def (WSITE) ;
   a8A_s2 (NULL -> the end block | no reset -> A8_Z, rewound 0 | deflateReset) ; the whole call (RESET) from
   A8_tailA.a8A_callpreA ; the slot re-filed (A8_tailA.refile_defA_zok, at both n) ; a8A_s3 (rc != 0 -> the end
   block) ; the inlined dsl_hset: hset_loop8S, a8A_found, A_hputLA.minv_closeG ; a8A_nf -> A8_Z, rewound 1.
   VERBATIM from the patched A8A.v (l.61-77): [land240A], [wb_gzipA] (dsl.c's gzip test against the model's; no
   code, no address).
   CITED: A4_hsetA.hset_find4A_none / ZN_nat4h (my arm 4 text; the same two facts the patched A8A states locally),
   ASegKitA.hset_findA_some / wz_modS,                            / mf_of_mfA, AFrameWA.aframe_wordA /
   aframe_slots38A / rw_cells_set_cellS / stk_frame_wA, A38_kitA.layout38A / frame_rngs38A / endR38.
   WHAT CAME FROM "THE REFUSAL ENDED THE RUN": nothing in this text (no ASan report path is walked here: the scan
   and the store of the inlined dsl_hset have no shadow check).
   No watched word. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader ZApiMisc DeflateGz Api14 DeflInvBk.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA ZtLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdStmtA ZdStmt2A ZdDeflRepA A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a FrameA FrameOccA Callee6a Segs6a DeflPremA GlobRelroA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsDef2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A_refileA A_refileS A_copyTA A8_tailA A8_axA A_wdsiteS A_ksiteA ShadowKitA ASegKitA ArmKitM1A ArmKitM2A ArmReadA A_tr_tailA A_tr_closeA AFrameWA ASpPres ASpKitS AFpZoneA ATopKitA A38_kitA A4_ubA A4_hsetA A8_segA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation rw_app := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Local Notation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF.
Local Notation im_prefix := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
Local Notation im_mono := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
Local Notation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.

(* VERBATIM: the patched A8A.v l.61-77 (module paths with an Orig twin gain `Orig.`) *)
(** dsl.c's gzip test [(n & 0xf0) >= 80] is the model's [WB_OF n > 15] (U's A8.land240 / wb_gzip) *)
Lemma land240A : forall hn, Z.land hn 240 = (hn mod 256) / 16 * 16.
Proof.
  intros hn. change 240 with (Z.ldiff (Z.ones 8) (Z.ones 4)).
  replace (Z.land hn (Z.ldiff (Z.ones 8) (Z.ones 4))) with (Z.ldiff (Z.land hn (Z.ones 8)) (Z.ones 4)).
  2:{ apply Z.bits_inj'. intros n Hn. rewrite ?Z.ldiff_spec, ?Z.land_spec, ?Z.ldiff_spec.
      destruct (Z.testbit hn n), (Z.testbit (Z.ones 8) n), (Z.testbit (Z.ones 4) n); reflexivity. }
  rewrite Z.land_ones by lia. rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma wb_gzipA : forall hn, (15 <? WB_OF hn) = negb (Z.land hn 240 <? 80).
Proof.
  intros hn. unfold WB_OF, WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite land240A.
  change (2^8) with 256. pose proof (Z.mod_pos_bound hn 256 ltac:(lia)) as R.
  set (r := hn mod 256) in *.
  assert (D : r / 16 * 16 <= r < r / 16 * 16 + 16) by (pose proof (Z.mod_pos_bound r 16 ltac:(lia)); pose proof (Z.div_mod r 16 ltac:(lia)); lia).
  destruct (Z.ltb_spec 15 (r - 64)) as [L|L]; destruct (Z.ltb_spec (r / 16 * 16) 80) as [M|M]; cbn; try reflexivity; exfalso; lia.
Qed.

Section Arm8HeadA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation SD := ZdRepA.srep_defA.
  #[local] Abbreviation SI := ZiRepA.srep_infA.
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBX := (LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  (** the arm family has op_def_header at index 8: THE SAME MODEL as the patched arm's *)
  Hypothesis Z8 : zstepD 8%N = ZArmsGen.op_def_header (amallocD RESV) afreeD psa_so set_so_psa.
  (** the image ranges the closes read (the original image's literals in the last three) *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  (** the want_def site; deflateReset's whole call *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis RESET : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflateReset_stmtA.
  (** = A_hputLA.minv_closeG hp AI glob_shzA GS_ACI ACI_FILE ACI_BUF (         's statement, word for word): the row
      proof discharges it by that lemma *)
  Hypothesis MINVG : forall (L1 L2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop),
    (forall m m' d ps LA LBL, L2 m d ps LA LBL ->
       (forall a, 0 <= a < 2^64 ->
          (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
           \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
          m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
       arena_blocks_ofA d LA -> L2 m' d ps LA LBL) ->
    forall F RNG (d d' : DS) s m m' W (c c' : vmc) LA LBL errv,
    MemInvAo L1 hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W [] ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    L2 m d' (pws c') LA LBL ->
    mv_arena c' = mv_arena c -> d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAc L2 hp AI glob_shzA F RNG d' s m' c'.

  (** r2: EVERY REFUSING PATH OF THE ARM jumps to the clamp target_run+0x5660 itself, with s8 = 2 (DSL_SKIP), s4 = 8
      and s6 .. s11 as the entry had them (no end block): the walk post, r = DSL_SKIP, by arm_clampQ_introA *)
  Lemma skip8A : forall (F : actxA) (RNG0 RNGe : footprint) (d00 de : DS) (se : PStateA) (m00 me : mem) (ce : vmc)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (n : Z) (FR : bvmap 5 word) (fc : bv 32)
      (s0 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y28 y29 y30 y31 : word),
    fpk (ac_L F) RNG0 RNGe -> fpA F RNGe -> ac_sp F = ac_s1 F + A_TRF_SIZE -> actx_okA F ->
    MemInvAc LIB hp AI glob_shzA F RNGe de se me ce ->
    cells_size fsv = 104%nat ->
    rw_cells psegs me (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) -> afkA F me ->
    presFA AI F (winVA F) m00 me -> dinv de -> mf n d00 de -> 239 * n <= ARM_OUT_MAX -> frm0 fc ->
    evtF psegs RNGe
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG0 8%N d00 m00 T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
         (DSL_SKIP, de) se RNGe)
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 (wz (Z.of_N 8%N)) y21 (wz SHB) (wz (shadow_of (ac_fr F))) (wz 2) (wz (V_A F + 576)) (wz (V_A F))
               (wz (V_A F + 192)) y28 y29 y30 y31)
          FR (wz A8_segA.A8_X) fc None me (seg_rom psegs)).
  Proof.
    intros until y31. intros FPK FPe ESP AOK MC FSV FRC AFK PR DI MF NB FC.
    apply evt_done.
    assert (EX : A8_segA.A8_X = A_tr_tailA.A_T_CLAMP) by (unfold A8_segA.A8_X, A_tr_tailA.A_T_CLAMP; reflexivity).
    rewrite EX.
    change (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 (wz (Z.of_N 8%N)) y21 (wz SHB) (wz (shadow_of (ac_fr F))) (wz 2) (wz (V_A F + 576)) (wz (V_A F))
               (wz (V_A F + 192)) y28 y29 y30 y31)
      with (A_tr_closeA.arm_regs8A F y1 (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 y10 y11 y12 y13 y14 y15 y16 y17
              y18 y19 (wz (Z.of_N 8%N)) y21 (wz DSL_SKIP) y28 y29 y30 y31).
    eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG0 RNGe 8%N DSL_SKIP d00 de se T X hv sn st h2 fsv m00 me);
      [unfold DSL_SKIP; lia|].
    eapply (A38_kitA.endR38 AI glob_shzA F RNG0 RNGe d00 de se m00 me ce T X hv sn st h2 fsv n);
      [ exact FPK | exact FPe | exact ESP | exact AOK | exact MC | exact FRC | exact AFK
      | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR|];
        intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia
      | exact DI | exact MF | exact NB | exact FC ].
  Qed.

  (** THE HEAD: the arm's entry to A8_Z; [KZ] = the rest of the arm with a deflate stream in hand: the slot's entry
      (z1, ds1, hn1) as the model files it at A8_Z, [hn] the n want_def read (the frame's out slot still holds it),
      [rewound] = 1 when the stream was reset *)
  Lemma arm8_headA : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (m : mem),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> MemInvA LIB hp AI glob_shzA F RNG d s m ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    dinv d -> arm_roomA d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> frm0 fc ->
    (forall (RNG1 : footprint) (d1 : DS) (s1 : PStateA) (mZ : mem) (c1 : vmc) (LA LBL : list ablk3) (errv : word)
            (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound pv : Z)
            (FR1 : bvmap 5 word) (fc1 : bv 32)
            (y1 y5 y6 y7 y10 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       fpk (ac_L F) RNG RNG1 -> fpA F RNG1 -> presFA AI F (winVA F) m mZ -> mfA 6 d d1 -> dinv d1 ->
       MemInvAo LIB hp AI glob_shzA F RNG1 d1 s1 mZ c1 LA LBL errv ->
       rw_cells psegs mZ (ac_s1 F) (aframe_cells (ac_fr F) T X (wz hn) sn st h2 fsv) -> afkA F mZ ->
       (slot < 16)%N ->
       nthN slot (d_h d1) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} ->
       nthN slot (pws c1) 0 = pv -> 0 < pv < 2^64 -> 0 <= hn < 2^64 ->
       (Z.land hn1 DslZlib.DEF_USED = 0 \/ DslZlib.WB_OF hn1 <= 15) -> (rewound = 0 \/ rewound = 1) -> frm0 fc1 ->
       implMDA RNG1 (a8A_bodyM RESV slot hn ds1 z1 hn1 rewound d1) s1
         (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 8%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
         (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F))
                  y10 y11 y12 (wz rewound) y14 y15 y16 y17 s2 (wz pv) (wz (Z.of_N 8%N)) s5 (wz SHB)
                  (wz (shadow_of (ac_fr F))) (wz 2) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) y28 y29 y30 y31)
             FR1 (wz A8_segA.A8_Z) fc1 None mZ (seg_rom psegs))) ->
    implMDA RNG (zstepD 8%N d) s
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 8%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (Z.of_N 8%N)) s5
                     t3 t4 t5 t6)
          FR (wz (A_ARM_ENTRY 8%N)) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] ARS FRM KZ.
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
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    destruct VFK as (cf & INF & VSZ).
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    unfold ARM_STACK_A in S1R.   (* r2: layout38A states the floor with ARM_STACK_A (11-15: a literal) *)
    assert (LO1 : ac_lo F <= ac_s1 F) by (clear - S1R; lia).
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    rewrite Z8, (op_def_headerA_split RESV).
    (* ---- target_run's frame, split at the out slot (the form want_def's site takes) ---- *)
    pose proof AF as AF0. unfold aframeA, aframe_cells in AF0.
    set (flo := aflo_cells (ac_fr F) T X) in *.
    set (fhi := afhi_cells sn st h2 fsv) in *.
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T X w sn st h2 fsv).
      rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    assert (EFL : Z.of_nat (cells_size flo) = 568) by reflexivity.
    (* ==== a8A_s1: the out slot := 0 ; a1 = its address ; a0 = V ; jal want_def ==== *)
    pose proof (proj1 (rw_app psegs m (ac_s1 F) flo (C8 hv :: fhi)) AF0) as [FLO0 FHI0].
    rewrite EFL in FHI0.
    pose proof (proj1 (rw_app psegs m (ac_s1 F + 568) [C8 hv] fhi) FHI0) as [C568 _].
    apply im_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 8%N) with A8_segA.A8_ENTRY.
    eapply (A8_segA.a8A_s1 FR fc (ac_s1 F) (V_A F) _ RNG m hv);
      [ clear - S1R; lia | clear - S1R; lia | exact MI | exact C568 | apply RSo; lia | ].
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
    assert (AK1 : afkA F m1) by exact (ASpKitS.afk_keepVA AI F m m1 AOK P01 AK).
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m1 c) MC1) as (LA1 & LBL1 & errv1 & MO1).
    (* ==== w <- want_def (WSITE, hn's address = the out slot) ==== *)
    apply evt_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { (* r2 speed (    ): one sentence per premise; the two whole-context lia's get clear - *)
      eapply (WSITE F RNG d s m1 c LA1 LBL1 errv1 (ac_s1 F + 568) (ac_s1 F) flo fhi (wz 0)).
      1: exact AOKs. 1: exact FP. 1: exact MO1. 1: exact DI. 1: exact SMF0. 1: exact SMF3.
      1: apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity].
      (* D2W_FREE_RAS = deflateEnd + 0x14c .. + 0x270: ATRACES_A's entries 2 .. 6 (by position; tauto was 1.87 s) *)
      1: unfold A_d2wStmt.D2W_FREE_RAS; apply Forall_cons.
      1: apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; do 2 right; left; reflexivity].
      1: apply Forall_cons.
      1: apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; do 3 right; left; reflexivity].
      1: apply Forall_cons.
      1: apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; do 4 right; left; reflexivity].
      1: apply Forall_cons.
      1: apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; do 5 right; left; reflexivity].
      1: apply Forall_cons.
      1: apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; do 6 right; left; reflexivity].
      1: apply Forall_nil.
      1: exact PLP. 1: exact ROOM. 1: exact ARS. 1: exact FRC1.
      1: rewrite (FSZw (wz 0)); clear - ESPn; lia.
      1: clear - EFL ESPn; lia.
      1: clear - A32 ESPn; Z.div_mod_to_equations; lia.
      1: unfold ARM_STACK_A, A_wdsiteS.WD_STACK_A, KILL_STACK_A; clear - ESPn; lia.
      1: right; rewrite EFL; reflexivity.
      1: unfold A8_segA.A8_RET_WD; rewrite unsigned_lit by (cbn; lia); reflexivity.
      exact FRM. }
    cbv beta. intros [w d1] s1' RNG1 ms1 (FPLE1 & PO1).
    cbv beta iota delta [A_wdsiteS.wdA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR13 & DI1 & MF1 & WV13 & WR).
    cbn [fst snd]. cbv beta iota.
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    pose proof FP1 as (FSTK1 & FSTKS1 & FIMG1 & FIMGS1 & FAKR1 & FV1 & FVS1 & FFR1 & FFRS1).
    destruct (A38_kitA.frame_rngs38A F RNG1 AOK ESP FP1) as (RSo1 & RIMG1).
    assert (PVR : 0 <= pv < 2^64)
      by (destruct w as [[[[slot hnv] z] ds]|]; [destruct WR as (X0 & _); lia| destruct WR as [-> _]; lia]).
    assert (PR03 : presFA AI F (winVA F) m m3) by (eapply (ASpPres.presFA_trans AI F); [exact P01| exact PR13]).
    assert (AK3 : afkA F m3) by exact (ASpKitS.afk_keepVA AI F m1 m3 AOK PR13 AK1).
    pose proof (proj1 (rw_app psegs m3 (ac_s1 F) flo (C8 hv' :: fhi)) FRC3) as [_ FR3h].
    rewrite EFL in FR3h.
    pose proof (proj1 (rw_app psegs m3 (ac_s1 F + 568) [C8 hv'] fhi) FR3h) as [C568h _].
    pose proof (bv_unsigned_in_range 64 hv') as HVR. unfold bv_modulus in HVR. change (2 ^ Z.of_N 64) with (2^64) in HVR.
    assert (NC3 : rw_cells psegs m3 (ac_s1 F + 568) [C8 (wz (bv_unsigned hv'))])
      by (rewrite Z_to_bv_bv_unsigned; exact C568h).
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA3 & LBL3 & errv3 & MO3).
    (* ==== a8A_s2: s6 = 2 ; NULL -> the end block | DEF_USED and gzip -> deflateReset | Z ==== *)
    apply im_prefix.
    eapply (A8_segA.a8A_s2 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m3 pv (bv_unsigned hv'));
      [ clear - S1R; lia | clear - S1R; lia | exact PVR | exact HVR | exact NC3 | apply RSo1; lia | | | ].
    - (* ===== want_def gave NULL: SKIP ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WR as (X0 & _); exfalso; clear - X0 PV0; lia|].
      apply evt_done. cbv beta iota.
      apply A_hsiteA.implMDA_retD'.
      eapply (skip8A F RNG RNG1 d d1 s1' m m3 c1 T X hv' sn st h2 fsv 6);
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC3 | exact FSV | exact FRC3 | exact AK3 | exact PR03
        | exact DI1 | exact (ATopKitA.mf_of_mfA _ _ _ MF1) | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ].
    - (* ===== no reset (DEF_USED clear, or not gzip): Z with rewound = 0 ===== *)
      intros PNZ LOW z10 z11.
      destruct w as [[[[slot hnv] z] ds]|]; [| destruct WR as [PV0 _]; exfalso; clear - PV0 PNZ; lia].
      destruct WR as (PVP & SLT & HNR & NTH & PWSL & HVE).
      assert (HV' : hv' = wz hnv)
        by (rewrite HVE; destruct (Z.eqb_spec (ac_s1 F + 568) 0) as [E0|N0]; [exfalso; clear - E0 S1R; lia| reflexivity]).
      clear HVE. subst hv'.
      rewrite unsigned_lit in LOW by lia.
      assert (CF : (negb (Z.land hnv DEF_USED =? 0) && (15 <? WB_OF hnv))%bool = false).
      { rewrite wb_gzipA. unfold DEF_USED.
        destruct LOW as [L|L]; [rewrite L; reflexivity| rewrite (proj2 (Z.ltb_lt _ _) L); apply andb_false_r]. }
      apply evt_done. cbv beta iota zeta.
      apply A_hsiteA.implMDA_bindD_cps. unfold a8A_preM. rewrite CF.
      apply A_hsiteA.implMDA_retD'. apply evt_done. cbn [fst snd]. cbv beta iota.
      eapply (KZ RNG1 d1 s1' m3 c1 LA3 LBL3 errv3 slot hnv ds z hnv 0 pv FR1 fc1);
        [ exact FPLE1 | exact FP1 | exact PR03 | exact MF1 | exact DI1 | exact MO3 | exact FRC3 | exact AK3
        | exact SLT | exact NTH | exact PWSL | exact PVP | exact HNR
        | destruct LOW as [L|L]; [left; exact L|];
          right; pose proof (wb_gzipA hnv) as G; rewrite (proj2 (Z.ltb_lt _ _) L) in G; cbn [negb] in G;
          apply Z.ltb_ge in G; exact G
        | left; reflexivity | exact FRM1 ].
    - (* ===== DEF_USED and gzip: deflateReset ===== *)
      intros PNZ U1 LW1.
      destruct w as [[[[slot hnv] z] ds]|]; [| destruct WR as [PV0 _]; exfalso; clear - PV0 PNZ; lia].
      destruct WR as (PVP & SLT & HNR & NTH & PWSL & HVE).
      assert (HV' : hv' = wz hnv)
        by (rewrite HVE; destruct (Z.eqb_spec (ac_s1 F + 568) 0) as [E0|N0]; [exfalso; clear - E0 S1R; lia| reflexivity]).
      clear HVE. subst hv'.
      rewrite unsigned_lit in U1, LW1 by lia.
      assert (CT : (negb (Z.land hnv DEF_USED =? 0) && (15 <? WB_OF hnv))%bool = true).
      { rewrite wb_gzipA. unfold DEF_USED. rewrite (proj2 (Z.eqb_neq _ _) U1). rewrite (proj2 (Z.ltb_ge _ _) LW1).
        reflexivity. }
      (* zlib 1.4: the arm and the call's statement are on Api14.deflateReset14_m *)
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:ER.
      (* ---- the opened invariant at the call, the stream's z_stream block ---- *)
      pose proof MO3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3
                         & SPC3 & MI3 & STK3 & AUX3 & RT3 & SZS3 & SW3 & SZV3 & GS3 & VH3 & PEN3).
      fold (LBa F LA3 LBL3) in HP3.
      destruct LR3 as (HA3 & LX3).
      pose proof LX3 as (_ & (_ & SLOTS3) & _ & _ & _ & _ & HL3 & _ & SWA3 & ZTI3 & _).
      pose proof (SLOTS3 (N.to_nat slot) ltac:(lia)) as SR3. rewrite <- !nthN_nth, NTH, PWSL in SR3.
      unfold LibRepA.slot_repA in SR3. cbn [h_kind h_p h_n LibRepA.kind_ofA] in SR3.
      destruct SR3 as (_ & HPV3 & (bi & Hbi & Epv & Hni) & _).
      assert (HbiL : In bi (ac_lb F ++ LA3 ++ LBL3))
        by (apply in_or_app; right; apply in_or_app; left; apply A_refileA.pay_arena_InA; exact Hbi).
      pose proof (blkA_range AI _ _ _ F LA3 LBL3 m3 bi HP3 HbiL) as (BR1 & BR2 & BR3).
      assert (BRI : AddrA.img_hi <= ab3_addr bi).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BR1. lia. }
      pose proof (vw_cur _ WF3) as (_ & PC1 & _).
      (* ==== deflateReset(s) (RESET) ==== *)
      pose proof (A8_tailA.a8A_callpreA AI glob_shzA F RNG1 d1 s1' m3 c1 LA3 LBL3 errv3 HA3 slot z ds hnv pv
                    (ac_s1 F) ZdStmt2A.RESET_STACK_A (wz A8_segA.A8_RET_RESET) fc1 AOKs FP1 MO3 LX3 SLT NTH PWSL
                    ltac:(unfold ZdStmt2A.RESET_STACK_A, ZdStmt2A.RESETKEEP_STACK_A; lia)
                    ltac:(unfold ARM_STACK_A, ZdStmt2A.RESET_STACK_A, ZdStmt2A.RESETKEEP_STACK_A; clear - ESPn; lia)
                    ltac:(clear - ESPn; lia)
                    ltac:(clear - A32 ESPn; Z.div_mod_to_equations; lia) ltac:(vm_compute; reflexivity) FRM1)
        as (SR1 & ZP1 & SA1 & ZF1).
      assert (DCFG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.DeflPremA.dcfg_okA m3).
      { split.
        - intros i Hi. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ m3 HP3 i Hi).
        - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobRelroA.cfg_shz_artA m3
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ m3 HP3)). }
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
      { eapply (RESET RNG1 (LibRepA.bmapA (d_blocks d1) LBL3) HA3 m3 FR1 fc1) with (lo := ac_lo F) (pv := pv) (z := z)
          (ds := ds);
          [ exact SR1 | exact ZP1 | exact SA1 | exact ZF1 | exact DCFG ]. }
      cbv beta. intros ms6 PO6. rewrite ER in PO6.
      destruct PO6 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc6 & m6 & -> & FRM6
                       & RCR & MU36 & WM36 & MI6 & RT6 & ST6 & SZ6 & SREP6).
      rewrite !unsigned_lit in MU36, ST6, SZ6 by (clear - S1R; lia).
      set (L1 := LibRepA.bmapA (d_blocks d1) LBL3) in *.
      (* ---- the call's write set: the stream's z_stream and blocks, the stack below sp ---- *)
      assert (FW1 : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> A_refileS.strm_XA L1 pv ds a)
                      (ZdStmtA.strm_ivlsA L1 pv ds)).
      { constructor.
        - intros a Ha. left. unfold LibRepA.fp_strmA. cbn [fst snd] in Ha. lia.
        - apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E a Ha. right. exists b, blk. cbn [fst snd] in Ha.
          split; [exact Hb|]. split; [exact E| exact Ha]. }
      assert (BLK1 : forall b blk, In b (LibRepA.def_blksA ds) -> L1 b = Some blk -> In blk LBL3)
        by (intros b blk _ E; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E)).
      assert (FWB : Forall (fun iv : Z * Z => exists b, In b (LA3 ++ LBL3) /\ ab3_addr b <= fst iv
                                               /\ snd iv <= ab3_addr b + ab3_size b) (ZdStmtA.strm_ivlsA L1 pv ds)).
      { constructor.
        - exists bi. split; [apply in_or_app; left; apply A_refileA.pay_arena_InA; exact Hbi| cbn [fst snd]; lia].
        - apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. exists blk.
          split; [apply in_or_app; right; exact (BLK1 b blk Hb E)| cbn [fst snd]; lia]. }
      assert (FWL : Forall (fun iv : Z * Z => snd iv <= ATOP /\ AddrA.img_hi <= fst iv) (ZdStmtA.strm_ivlsA L1 pv ds)).
      { constructor.
        - cbn [fst snd]. lia.
        - apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. cbn [fst snd].
          pose proof (blkA_range AI _ _ _ F LA3 LBL3 m3 blk HP3
                        ltac:(apply in_or_app; right; apply in_or_app; right; exact (BLK1 b blk Hb E))) as (X1 & _ & X2).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in X1. lia. }
      pose proof (A8_tailA.call_frame_okA AI F RNG1 s1' LA3 LBL3 m3 m6 _ _ (ac_s1 F) AOKs HP3 MU36 WM36 FW1
                    ltac:(clear - ESPn; lia)) as ZPC.
      pose proof (A8_tailA.call_heapA AI F RNG1 s1' LA3 LBL3 m3 m6 _ (ac_s1 F) AOKs HP3 MU36 WM36 FWB
                    ltac:(clear - S1R ESPn; lia)) as HP6.
      assert (AEF6 : aef_cells psegs PAEF_BLOCK PAEF_EXT m6 d1).
      { eapply (ATopKitA.aef_cells_munchNA _ m3 m6 d1 AEF3 MU36 WM36).
        apply Forall_app. split; [eapply Forall_impl; [| exact FWL]; intros iv X0; exact (proj2 X0)|].
        constructor; [cbn [fst snd]; lia| constructor]. }
      (* ---- the slot re-filed, at any n the table invariant allows (A8_tailA.refile_defA_zok) ---- *)
      assert (IN3 : In (nth (N.to_nat slot) (d_h d1) h_empty) (d_h d1)) by (apply nth_In; rewrite HL3; lia).
      assert (EP3 : h_p (nth (N.to_nat slot) (d_h d1) h_empty) = Some (ZO_def z ds)) by (rewrite <- nthN_nth, NTH; reflexivity).
      assert (EBLK : LibRepA.def_blksA dsr = LibRepA.def_blksA ds).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsDef2.reset_bk true ds (mkZCall [] 0 z) dsr zr ER) as B.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflInvBk.bk in B. injection B as E1 E2 E3 E4 E5 _ _ _.
        unfold LibRepA.def_blksA. rewrite E1, E2, E3, E4, E5. reflexivity. }
      assert (RF : forall hnL, (ZtInvU.def_hdr_ok (d_t d1) hnv ds -> ZtInvU.def_hdr_ok (d_t d1) hnL dsr) ->
                MemInvAo (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hnL) ps0 LA0 LBL0)
                  hp AI glob_shzA F RNG1 (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hnv) s1' m6 c1 LA3 LBL3 errv3
                /\ presFA AI F (winVA F) m3 m6 /\ dinv (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hnv)
                /\ LIBX m6 (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hnL) (pws c1) LA3 LBL3 HA3).
      { intros hnL DSH.
        apply (A8_tailA.refile_defA_zok AI glob_shzA GS_ACI ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
                 ACI_SSP ACI_BUFH ACI_RSEG F RNG1 d1 s1' m3 m6 c1 LA3 LBL3 errv3 HA3 slot z (zr_strm zr) ds dsr hnv hnL pv
                 (ac_s1 F) AOKs MO3 LX3 DI1 SLT NTH PWSL
                 ltac:(clear - S1R; lia) ltac:(clear - ESPn; lia)
                 ZPC HP6 AEF6 MI6 RT6 ST6 SREP6 EBLK).
        apply (A_refileA.zt_slot_ok_refileA0 d1 _ z ds (zr_strm zr) dsr hnL ZTI3 IN3 EP3).
        - (* zlib 1.4: the reset keeps or clears the gzhead *)
          pose proof (A_deffU.reset_m_gzhead ds (mkZCall [] 0 z)) as G. rewrite ER in G. exact G.
        - rewrite <- nthN_nth, NTH. cbn [h_n]. exact DSH. }
      assert (DSH0 : ZtInvU.def_hdr_ok (d_t d1) hnv ds -> ZtInvU.def_hdr_ok (d_t d1) hnv dsr).
      { intros D0. pose proof (A_deffU.dho_reset_m _ _ ds (mkZCall [] 0 z) D0) as Y0. rewrite ER in Y0. exact Y0. }
      destruct (RF hnv DSH0) as (MO6 & PR6 & DI6 & LX6).
      assert (MC6 : MemInvAc LIB hp AI glob_shzA F RNG1 (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hnv) s1' m6 c1).
      { apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 _ s1' m6 c1)). exists LA3, LBL3, errv3. exact MO6. }
      (* ---- what the call kept: target_run's frame, the locals ---- *)
      assert (FRC6 : rw_cells psegs m6 (ac_s1 F) (flo ++ C8 (wz hnv) :: fhi)).
      { eapply rw_cells_transport; [exact FRC3| exact MU36| exact WM36|]. rewrite FSZw.
        apply A8_axA.disjoint_from_ForallA. apply Forall_app. split.
        - eapply Forall_impl; [| exact FWL]. intros iv (X1 & X2). right. clear - X1 S1R. lia.
        - constructor; [cbn [fst snd]; right; lia| constructor]. }
      assert (AF6 : aframeA F T X (wz hnv) sn st h2 fsv m6) by exact FRC6.
      assert (C568r : rw_cells psegs m6 (ac_s1 F + 568) [C8 (wz hnv)]).
      { pose proof (proj1 (rw_app psegs m6 (ac_s1 F) flo (C8 (wz hnv) :: fhi)) FRC6) as [_ FR6h].
        rewrite EFL in FR6h.
        exact (proj1 (proj1 (rw_app psegs m6 (ac_s1 F + 568) [C8 (wz hnv)] fhi) FR6h)). }
      (* r2: &V.h[0].n is the frame's word 192 (11-15: 176) *)
      assert (C192r : rw_cells psegs m6 (ac_s1 F + 192) [C8 (wz (V_A F + 208))])
        by exact (AFrameWA.aframe_wordA F T X (wz hnv) sn st h2 fsv m6 24%nat ltac:(lia) AF6).
      assert (PR06 : presFA AI F (winVA F) m m6) by (eapply (ASpPres.presFA_trans AI F); [exact PR03| exact PR6]).
      assert (AK6 : afkA F m6) by exact (ASpKitS.afk_keepVA AI F m3 m6 AOK PR6 AK3).
      (* ==== a8A_s3: rc != 0 -> the end block | the inlined dsl_hset ==== *)
      rewrite <- (ASegKitA.wz_modS (zr_rc zr)).
      assert (RCR6 : 0 <= zr_rc zr mod 2^64 < 2^64) by (apply Z.mod_pos_bound; lia).
      eapply (A8_segA.a8A_s3 FR1 fc6 (ac_s1 F) (V_A F) _ RNG1 m6 pv (zr_rc zr mod 2^64) hnv);
        [ clear - S1R; lia | clear - S1R; lia | exact RCR6 | exact HNR | exact C568r | exact C192r
        | apply RSo1; lia | apply RSo1; lia | | ].
      + (* ===== rc != 0: the model files the reset stream at the old n ; SKIP ===== *)
        intros RC1.
        assert (RCN : (zr_rc zr =? Z_OK) = false).
        { apply Z.eqb_neq. unfold Z_OK. intros E0. rewrite E0, Z.mod_0_l in RC1 by lia. clear - RC1. lia. }
        assert (MF6 : mfA 6 d (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hnv)).
        { replace 6 with (6 + 0) by reflexivity.
          eapply A8_axA.mfA_trans; [exact MF1| apply A8_tailA.mfA_hputA; exact PC1| lia| lia]. }
        apply evt_done. cbv beta iota zeta.
        apply A_hsiteA.implMDA_bindD_cps. unfold a8A_preM. rewrite CT. cbv beta iota zeta. rewrite ER. cbv beta iota zeta.
        rewrite RCN. cbv beta iota zeta.
        unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
        apply A_hsiteA.implMDA_retD'. apply evt_done. cbn [fst snd]. cbv beta iota.
        apply A_hsiteA.implMDA_retD'.
        eapply (skip8A F RNG RNG1 d (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hnv) s1' m m6 c1 T X (wz hnv) sn st h2
                  fsv 6);
          [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC6 | exact FSV | exact FRC6 | exact AK6 | exact PR06
          | exact DI6 | exact (ATopKitA.mf_of_mfA _ _ _ MF6) | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM6 ].
      + (* ===== rc == 0: the slot's n := n & ~DEF_USED in V (hset_loop8S, a8A_found), then Z with rewound = 1 ===== *)
        intros RC0.
        assert (RCZ : zr_rc zr = 0) by (clear - RC0 RCR; Z.div_mod_to_equations; lia).
        assert (RCB : (zr_rc zr =? Z_OK) = true) by (rewrite RCZ; reflexivity).
        assert (NR : 0 <= Z.land hnv (-257) < 2^64)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsDef2.land_lnot_u64 hnv 256 HNR ltac:(lia)).
        assert (DSH1 : ZtInvU.def_hdr_ok (d_t d1) hnv ds -> ZtInvU.def_hdr_ok (d_t d1) (Z.land hnv (-257)) dsr).
        { intros D0. apply (A_deffU.dho_set_n _ hnv); [exact (DSH0 D0)| change (-257) with (Z.lnot DslZlib.DEF_USED);
                                                        exact (A_deffU.wb_clear_used hnv)|].
          pose proof (A_deffU.reset_m_init ds (mkZCall [] 0 z)) as Y0. rewrite ER in Y0. exact (Y0 RCZ). }
        destruct (RF (Z.land hnv (-257)) DSH1) as (MO6n & _ & _ & LX6n).
        pose proof MO6 as (V6 & REL6 & WF6 & CH6 & SCR6 & HP6' & LR6 & AEF6' & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6
                           & SPC6 & MI6' & STK6 & AUX6 & RT6' & SZS6 & SW6 & SZV6 & GS6 & VH6 & PEN6).
        pose proof MO6n as (_ & _ & _ & _ & _ & _ & LR6n & _).
        assert (PLP6 : 0 < zlength (d_prog (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hnv))).
        { change (d_prog (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hnv)) with (d_prog d1).
          rewrite (mfa_prog _ _ _ MF1). exact PLP. }
        destruct (ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG1 _ s1' m6 c1 AOKs MC6 PLP6)
          as (WFC6 & _ & _ & _ & SZV6' & _).
        (* the slot's VM record: (K_DEF, pv, hn) *)
        pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                            & _ & HSR3 & _ & _).
        assert (LC1 : length (mv_h c1) = 16%nat) by (rewrite <- (hs_rel_length _ _ _ HSR3); exact (vw_h_len _ WF3)).
        assert (NE1 : nth_error (mv_h c1) (N.to_nat slot) = Some (3, pv, hnv)).
        { assert (HR0 : h_rel hp (nth (N.to_nat slot) (d_h d1) h_empty) (nth (N.to_nat slot) (mv_h c1) hzero))
            by (apply hs_rel_nth; [exact HSR3| lia]).
          rewrite <- nthN_nth, NTH in HR0.
          destruct (nth (N.to_nat slot) (mv_h c1) hzero) as [[k p] n] eqn:EC.
          assert (EC' : nth_error (mv_h c1) (N.to_nat slot) = Some (k, p, n))
            by (rewrite (nth_error_nth' _ hzero) by lia; rewrite EC; reflexivity).
          cbn in HR0. destruct HR0 as (Ek & _ & _ & En).
          assert (EN : nth_error (pws c1) (N.to_nat slot) = Some p) by (unfold pws; rewrite nth_error_map, EC'; reflexivity).
          assert (EP : p = pv) by (rewrite <- PWSL, nthN_nth; symmetry; apply nth_error_nth; exact EN).
          rewrite EC'. subst p n k. reflexivity. }
        (* ---- the scan ---- *)
        eapply (A8_segA.hset_loop8S FR1 fc6 (ac_s1 F) (V_A F) 16%nat _ RNG1 0 pv (Z.land hnv (-257)) c1 m6);
          [ exact V6 | exact WFC6 | exact RV | exact FV1 | lia | reflexivity | lia | clear - PVP; lia | | ].
        { intros HN. exfalso.
          exact (A4_hsetA.hset_find4A_none _ 16 0 pv (Z.of_N slot) hnv HN ltac:(lia) ltac:(lia)
                   ltac:(rewrite A4_hsetA.ZN_nat4h; exact NE1)). }
        intros slot' z12 z13 z14 HS.
        destruct (ASegKitA.hset_findA_some _ _ _ _ _ HS) as (SL0 & SL16 & n' & NE').
        assert (ES : slot' = Z.of_N slot).
        { destruct (Z.eq_dec slot' (Z.of_N slot)) as [E0|NEQ]; [exact E0| exfalso].
          pose proof (A_hsiteA.hs_rel_nth_errorA hp _ _ _ _ _ _ HSR3 NE') as (EK' & HP' & _ & _).
          apply (SWA3 (Z.to_nat slot') (N.to_nat slot) ltac:(lia) ltac:(lia) ltac:(lia)).
          - intros E0. pose proof (SLOTS3 (Z.to_nat slot') ltac:(lia)) as SRj. unfold LibRepA.slot_repA in SRj.
            destruct SRj as (KJ & _). rewrite E0 in KJ. cbn [LibRepA.kind_ofA] in KJ. lia.
          - rewrite <- nthN_nth, NTH. discriminate.
          - assert (E1 : nth_error (pws c1) (Z.to_nat slot') = Some pv) by (unfold pws; rewrite nth_error_map, NE'; reflexivity).
            assert (E2 : nth_error (pws c1) (N.to_nat slot) = Some pv) by (unfold pws; rewrite nth_error_map, NE1; reflexivity).
            rewrite (nth_error_nth _ _ _ E1), (nth_error_nth _ _ _ E2).
            reflexivity. }
        subst slot'.
        (* ---- the slot found: its n := n & ~DEF_USED ---- *)
        eapply (A8_segA.a8A_found FR1 fc6 (ac_s1 F) (V_A F) _ RNG1 m6 (Z.of_N slot) pv hnv (Z.land hnv (-257)) c1);
          [ exact V6 | exact WFC6 | exact RV | exact MI6 | exact FV1 | lia
          | rewrite A4_hsetA.ZN_nat4h; exact NE1 | exact NR | ].
        intros m7 MU67 WM67 MI7 V7.
        rewrite A4_hsetA.ZN_nat4h in V7.
        set (c7 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h c1
                     (set_nth (N.to_nat slot) (mv_h c1) (3, pv, Z.land hnv (-257)))) in *.
        set (d7 := A_refileS.refile_dA d1 slot (zr_strm zr) dsr (Z.land hnv (-257))) in *.
        set (W7 := [(V_A F + 24 * Z.of_N slot + 208, V_A F + 24 * Z.of_N slot + 216)]) in MU67.
        assert (WA7 : warmA F W7 []).
        { subst W7. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_nil. }
        assert (DW7 : forall A0 n0, A0 + n0 <= V_A F + 24 * Z.of_N slot + 208 \/ V_A F + 24 * Z.of_N slot + 216 <= A0 ->
                                    disjoint_from W7 A0 n0)
          by (intros A0 n0 H; subst W7; cbn [disjoint_from]; split; [lia| exact I]).
        assert (VBLK : forall b, In b (ac_lb F ++ LA3 ++ LBL3) ->
                         ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b).
        { intros b Hb.
          assert (IB : In (to_ablock b) (LBa F LA3 LBL3)) by (apply In_LBa_l; exact Hb).
          assert (IV : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F LA3 LBL3))
            by (apply In_LBa_fk; exact INF).
          assert (NEb : to_ablock b <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf))
            by (destruct b as [[p0 A0] k0]; discriminate).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP6 IB IV NEb)
            as D0.
          destruct b as [[p0 A0] k0].
          cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]
            in D0.
          unfold ab3_addr, ab3_size, V_A in *. cbn [fst snd] in *. unfold A_V_OFF, A_V_SIZE in *. clear - D0 VSZ. lia. }
        assert (STK7 : stk psegs m7 (ac_lo F) (ac_sp F)).
        { eapply stk_transport_disjoint; [exact STK6| exact MU67| exact WM67|]. apply DW7. right. clear - VLO SLT.
          unfold VSIZE in *. lia. }
        assert (SO7 : stdout_file m7 (psa_so s1')).
        { eapply (A_hsiteA.stdout_file_munchA W7 m6 m7); [exact SO6| exact MU67| exact WM67| |]; apply DW7; left;
            clear - VIM; lia. }
        assert (SZ7 : stk_shz0 psegs m7 (ac_sp F) ARM_STACK_A).
        { unfold stk_shz0, shz0, u8ro in SZS6 |- *.
          eapply bytes_at_transport; [exact SZS6| exact MU67|].
          rewrite repeat_length, nshz_val by (unfold ARM_STACK_A in *; lia).
          apply DW7. rewrite shadow_of_div. unfold amem_rng, SHB, HIGHMEM_LO, ARM_STACK_A, A_V_SIZE, VSIZE in *.
          clear - AL AH ALO ALS AAB AB47 RV VIM SLT VLO. Z.div_mod_to_equations. lia. }
        assert (DI7 : dinv d7).
        { subst d7. unfold A_refileS.refile_dA.
          apply ArmKitM2A.hstore_dinv; [exact DI1| reflexivity| unfold K_DEF; lia| exact NR]. }
        assert (SCR7 : scratch_okA m7 d7 LA3).
        { eapply (A_hsiteA.scratch_okA_munchA W7 m6 m7 _ d7 LA3); [exact SCR6| reflexivity| exact MU67| exact WM67| | | | |].
          1-4: apply DW7; left; clear - VIM; lia.
          intros bq Hbq. pose proof (VBLK bq ltac:(apply in_or_app; right; apply in_or_app; left; exact Hbq)) as VB.
          apply DW7. unfold A_V_SIZE in VB. clear - VB SLT. lia. }
        assert (REL7 : vm_rel hp (ac_pay F) (ac_cfg F) d7 c7).
        { pose proof REL3 as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18
                              & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
          subst d7 c7. unfold A_refileS.refile_dA. unfold vm_rel. cbn -[zlength set_nthN set_nth].
          repeat (split; [assumption|]). split; [| split; assumption].
          rewrite set_nthN_set_nth.
          apply A_hsiteA.hs_rel_putA; [exact HSR| first [rewrite LC1; lia| rewrite <- (hs_rel_length _ _ _ HSR); lia]|].
          cbn. split; [reflexivity|]. split; [first [exact HPV3| lia]|]. split; [lia| reflexivity]. }
        assert (PWS7 : pws c7 = pws c1).
        { subst c7. rewrite A_hsiteA.pws_set_hA, A_hsiteA.map_set_nthA. cbn [fst snd].
          apply A_hsiteA.set_nth_nth_errorA. rewrite nth_error_map, NE1. reflexivity. }
        assert (MC7 : MemInvAc LIB hp AI glob_shzA F RNG1 d7 s1' m7 c7).
        { apply (MINVG _ LIB LR_FRAMEc
                   F RNG1 _ d7 s1' m6 m7 W7 c1 c7 LA3 LBL3 errv3 MO6n AOKs MU67 WM67 WA7 MI7 STK7 SO7 SZ7 SCR7 V7 REL7
                   (di_wf _ DI7));
            [ rewrite PWS7; exact LR6n | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity ]. }
        destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d7 s1' m7 c7) MC7) as (LA7 & LBL7 & errv7 & MO7).
        (* ---- what the store kept ---- *)
        pose proof (A_minvA.presF_armA AI F RNG1 s1' LA3 LBL3 m6 m7 W7 [] HP6 AOKs MU67 WM67 WA7 (fun iv H => match H with end))
          as P67.
        assert (PR07 : presFA AI F (winVA F) m m7) by (eapply (ASpPres.presFA_trans AI F); [exact PR06| exact P67]).
        assert (AK7 : afkA F m7) by exact (ASpKitS.afk_keepVA AI F m6 m7 AOK P67 AK6).
        assert (FRC7 : rw_cells psegs m7 (ac_s1 F) (flo ++ C8 (wz hnv) :: fhi)).
        { eapply rw_cells_transport; [exact FRC6| exact MU67| exact WM67|]. rewrite FSZw. apply DW7. right.
          clear - VLO S1R SLT. unfold VSIZE in *. lia. }
        assert (MF7 : mfA 6 d d7).
        { replace 6 with (6 + 0) by reflexivity.
          eapply A8_axA.mfA_trans; [exact MF1| subst d7; apply A8_tailA.mfA_hputA; exact PC1| lia| lia]. }
        assert (NTH7 : nthN slot (d_h d7) h_empty
                       = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := Z.land hnv (-257) |}).
        { subst d7. unfold A_refileS.refile_dA. rewrite A_hsiteA.d_h_sd_hA. apply A_hsiteA.nthN_set_nthN_sameA. rewrite HL3. lia. }
        (* ---- a8A_nf: s9 := 1 ; A8_Z ---- *)
        eapply (A8_segA.a8A_nf FR1 fc6 (ac_s1 F) (V_A F) _ RNG1 m7).
        (* ---- the model: deflateReset returned Z_OK ; hstore with n & ~DEF_USED ---- *)
        apply evt_done. cbv beta iota zeta.
        apply A_hsiteA.implMDA_bindD_cps. unfold a8A_preM. rewrite CT. cbv beta iota zeta. rewrite ER. cbv beta iota zeta.
        rewrite RCB. cbv beta iota zeta.
        replace (Z.lnot DEF_USED) with (-257) by reflexivity.
        unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
        apply A_hsiteA.implMDA_retD'. apply evt_done. cbn [fst snd]. cbv beta iota.
        eapply (KZ RNG1 d7 s1' m7 c7 LA7 LBL7 errv7 slot hnv dsr (zr_strm zr) (Z.land hnv (-257)) 1 pv FR1 fc6);
          [ exact FPLE1 | exact FP1 | exact PR07 | exact MF7 | exact DI7 | exact MO7 | exact FRC7 | exact AK7
          | exact SLT | exact NTH7 | rewrite PWS7; exact PWSL | exact PVP | exact HNR
          | left; unfold DslZlib.DEF_USED; rewrite <- Z.land_assoc; change (Z.land (-257) 256) with 0; apply Z.land_0_r
          | right; reflexivity | exact FRM6 ].
  Qed.
End Arm8HeadA.
