(*                      (api r2         , ASan pin         , lps         ; row A_A01): THE CORE OF ARM 1 [compress] on
   the r2 ASan target_run,                 11-15                         (      ; no edition covers it: relabelled
   by           's               +              through my                    , md5         ). The statement
   [arm1_stmtAW] is r2's ArmStmtAS.arm_stmtAxTS at k = 1 with ONE more premise, LAST, the one r2's
   ArmBudAS.arm_stmtAxTSB already carries for arm 1: wr_at psegs m (shadow_of (ac_fr F)) 4 (ArmBudAS r1).
   r2 changes: no s6 / s10 arguments, the op index in s4 (the arm saves it in s5 at + 0x4214 and restores it at
   + 0x42f8), A_tr_closeA.arm_clampQA / arm_postA without s10, the frame words 208 / 488 / 472 (aflo 26 / 61 / 59),
   the relabel's misses named (AddrA.img_hi; stdin's buffer + 0x20; seg1_lo + 0x1000). The 11-15 header follows. *)
(*        (                ),            (G2, the ASan ORIGINAL image; arm 1 [compress]): Orig/DUA/Sp/A1A.v,
   DRAFT r0, A        NOT THE ROW OWNER's EDITION; UNREAD (the owner tool names            for this rel; arm 1 on the
   original is       's by             's split, its word of                  ). Nothing here is called proved: a
   build in my trial tree F/trial/tp4/tree.

   THE TOP OF ARM 1 [compress] OF THE ORIGINAL ASan IMAGE (dsl.c OP_COMPRESS, INLINED in target_run), for the model
   ZArmsGen.op_compress. THE STATEMENT [arm1_stmtAW] IS THE CONTRACT's arm_stmtAx AT k = 1 (Orig/DslSpec/ArmStmtA r4:
   arm 1 takes the free class-2 slot, so it is stated in the Ax form) WITH ONE MORE PREMISE, LAST:
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wr_at psegs m (shadow_of (ac_fr F)) 4
   (the four shadow bytes of target_run's fake-frame header are mapped: compress's length cell is the first local,
   at the frame's + 32, and the 64-byte window of its slice starts at the frame's base; my note -2313, ruled by
                 the spine holds the four bytes and hands the premise). [arm1_stmt_is_Ax_plus_one] type-checks that
   the statement is arm_stmtAx 1 with premises added and nothing else changed. RULING-PENDING: the restated
   statement (the patched top's is DUA/Sp/A1A.arm1_A : arm_stmtAx .. 1 over dsl_step's own frame).

   THE PATH: the split of arm_actA (      's A_tr_closeA.implMDA_bindDA) with the walk's post
   A_tr_closeA.arm_clampQA; the model's zget and scratch test; the arms' locals split at destLen and its shadow byte
   (the kit's A_inllwA.afk_splitA at (0, 8, 0)); the phase invariant A_inlrdS.axLA entered with no new block;
   A1_headA: a1A_h_stage, a1A_h_flag1, a1A_h_clamp or a1A_h_u16; then [a1A_atDLA]: a1A_h_dl, a1A_h_lv_f2,
   A1_callA.a1A_callwalkA, A1_tailA.a1A_tailA; then       's close A_tr_closeA.arm_clampQ_closeA.
   No instruction is stepped here: the machine pieces are A1_segA's. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameA FrameOccA Callee6a CalleeF6a Segs6a TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen DslRunD DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_hsiteS A_hsiteA A_zallocA A_sitesA A_nsiteS A_nsiteSo A_rsiteS A_rsiteSo A_ksiteS A_ksiteA A_stageSo ArmKitM1A RelroLawsA ASpPres AFpZoneA A_tr_closeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_inlrdV A_inlrdS.   (* the kit: the phase invariant *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inllwA A_libfullA AFrameWA A_leavesA.   (* the kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A1_segA A1_headA A1_callA A1_tailA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A1_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS.   (* r2: the TS form the statement extends *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
#[local] Abbreviation cbound := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m.
#[local] Abbreviation u8_pc := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_pc.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation HBa p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).
(* the two zlength definitions in scope (Prelim's, the model's ZIface's), both unfolded for lia *)
Ltac zl1a := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.

Section Arm1A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable INF_IMG : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

  (** the arm-family equation, at the ASan allocator and stdout *)
  Hypothesis Z1 : zstepD 1%N = ZArmsGen.op_compress (amallocD RESV) afreeD psa_so set_so_psa.
  (** the image ranges and laws the kit's closes, A1_callA and       's close read (their words) *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  (** the call (A1_callA's Section hypotheses, its words): the hook's image ranges, compress.c's version string, the
      library's tables, unit-d's compress2 / compress contracts *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Hypothesis VERSC : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m ZcStmtA.ZC_VER_C [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of ZcStmtA.ZC_VER_C) [Z_to_bv 8 vk] /\ addr_ok ZcStmtA.ZC_VER_C vk /\ 0 <= vk < 256.
  Hypothesis GS_TT : forall L RNG st LB m, AHEAPa L RNG st LB m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.TreesApiF6a.trees_tab_shz m.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  Hypothesis ZCL : ZcStmtA.zc_libDA AI RESV INF_IMG.
  (** the sites: stage_bytes (the head), the note and the report (the opened forms), keep (the tail) *)
  Hypothesis STAGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_stageSo.stage_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis NOTE : A_nsiteSo.note_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis REPORT : A_rsiteSo.report_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis KEEP : A_ksiteS.keep_siteA_stmt RESV LIB LibRepA.hpA AI glob_shzA.
  (** arm 7's allocator law (A1_tailA's Section hypothesis, its words) *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPa L RNG st LB m ->
    In (HBa p A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ <= A.

  (* ===================================================================== *)
  (** the arm's standing cells                                              *)
  (* ===================================================================== *)
  (** the locals' shadow against the whole of target_run's fake frame up to V's end *)
  Lemma a1_geom2A : forall F, actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    ac_fr F + 1128 <= shadow_of (ac_fr F) + 4 \/ shadow_of (ac_fr F) + 60 <= ac_fr F + 32.
  Proof.
    intros F AOK ESP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (SHE : shadow_of (ac_fr F) = ac_fr F / 8 + 2147450880) by (rewrite shadow_of_div; reflexivity).
    assert (FWIN : (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= 2147446784)
                   \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1128 <= ATOP)).
    { clear - FKF FS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF. lia. }
    rewrite SHE. clear - FWIN AH. Z.div_mod_to_equations. lia.
  Qed.

  (** a range apart from V is apart from a write set that lies in V *)
  Lemma v_pieces_apartA : forall (F : actxA) (W : list (Z * Z)) a n,
    Forall (fun iv : Z * Z => V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE) W ->
    (a + n <= V_A F \/ V_A F + A_V_SIZE <= a) -> disjoint_from W a n.
  Proof.
    intros F W a n LP H. induction LP as [|[lo hi] W' Hiv LP' IH]; cbn [disjoint_from]; [exact I|].
    split; [cbn [fst snd] in Hiv; lia| exact IH].
  Qed.

  (** the arm's standing cells across a step that writes inside V only (an inlined reader): the locals but destLen,
      destLen's eight bytes, its shadow byte, the staged input in sc_in's block *)
  Lemma a1_rideVA : forall (F : actxA) (W : list (Z * Z)) (m m' : mem) (cs : list cell) (b : byte) (A1 : Z) (inb : list Z),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    Forall (fun iv : Z * Z => V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE) W ->
    munch W m m' -> wmono psegs m m' ->
    (A1 + 8208 <= ac_fr F \/ ac_fr F + 1128 <= A1) -> zlength inb <= 8192 ->
    A_inllwA.loc_restA (ac_fr F) 0 8 0 m -> rw_cells psegs m (ac_fr F + 32) cs -> cells_size cs = 8%nat ->
    rw_cells psegs m (shadow_of (ac_fr F) + 4) [C1 b] -> bytes_at psegs m (A1 + 16) (to_bytes inb) ->
    A_inllwA.loc_restA (ac_fr F) 0 8 0 m' /\ rw_cells psegs m' (ac_fr F + 32) cs
    /\ rw_cells psegs m' (shadow_of (ac_fr F) + 4) [C1 b] /\ bytes_at psegs m' (A1 + 16) (to_bytes inb).
  Proof.
    intros F W m m' cs b A1 inb AOK ESP LP MU WM D1F INL REST DL CS8 SH BY.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (a1_geom2A F AOK ESP) as FSH2.
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    assert (VS : A_V_SIZE = 648) by reflexivity.
    split; [| split; [| split]].
    - refine (A_inllwA.loc_rest_lwA F 0 8 0 m m' W AOKs ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) MU _ REST).
      eapply Forall_impl; [| exact LP]. intros iv H. right. right. exact H.
    - eapply rw_cells_transport; [exact DL| exact MU| exact WM|]. rewrite CS8.
      apply (v_pieces_apartA F W _ _ LP). left. rewrite VE. lia.
    - eapply rw_cells_transport; [exact SH| exact MU| exact WM|].
      apply (v_pieces_apartA F W _ _ LP). change (Z.of_nat (cells_size [C1 b])) with 1. rewrite VE, VS. clear - FSH2. lia.
    - eapply bytes_at_transport; [exact BY| exact MU|]. unfold to_bytes; rewrite length_map.
      apply (v_pieces_apartA F W _ _ LP). rewrite VE, VS. zl1a. clear - D1F INL. lia.
  Qed.

  (** the four shadow bytes of the fake frame's header stay mapped across the arm: they are the shadow of a callers'
      frame outside the contract's window (the frame's first 32 bytes) *)
  Lemma a1_hdr_wrA : forall (F : actxA) (ma mb : mem), actx_siteA F -> presFA AI F (winArmA F) ma mb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wr_at psegs ma (shadow_of (ac_fr F)) 4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wr_at psegs mb (shadow_of (ac_fr F)) 4.
  Proof.
    intros F ma mb AOK PR HWa. destruct HWa as (W0 & W1 & W).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    assert (SHF0 : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply shadow_of_div.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    split; [exact W0|]. split; [exact W1|]. intros i Hi.
    refine (proj2 (PR (shadow_of (ac_fr F) + i) _ _) (W i Hi)).
    - rewrite SHF0 in *. unfold SHB in *. clear - Hi FKF AH VSZ. Z.div_mod_to_equations. lia.
    - right. right. right. right.
      exists (ac_fr F + 8 * i).
      assert (EQS : shadow_of (ac_fr F + 8 * i) = shadow_of (ac_fr F) + i).
      { rewrite (shadow_of_div (ac_fr F + 8 * i)), SHF0. clear - Hi FR32. Z.div_mod_to_equations. lia. }
      split; [right; eexists; split; [exact INF|]|].
      + cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
        clear - Hi VSZ. lia.
      + split; [unfold winArmA, A_FK_LOC; clear - Hi; lia| symmetry; exact EQS].
  Qed.

  (** the shadow bytes of destLen's window after the header's four are mapped: destLen's own byte and the locals'
      shadow cells after it (      's A7_getdictA.gd_shmap7 at (0, 8, 0)) *)
  Lemma a1_map8A : forall FB (m : mem) (b : byte), AddrA.img_hi <= shadow_of FB + 4 ->
    A_inllwA.loc_restA FB 0 8 0 m -> rw_cells psegs m (shadow_of FB + 4) [C1 b] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (shadow_of FB + 4) 8.
  Proof.
    intros FB m b HI (_ & _ & _ & SB) S4 x Hx.
    pose proof (A_zallocA.cells_mapped m _ _ S4 HI) as M2.
    pose proof (A_zallocA.cells_mapped m _ _ SB ltac:(lia)) as M3.
    change (Z.of_nat (cells_size [C1 b])) with 1 in M2.
    change (Z.of_nat (cells_size (skipn 1 fkloc_shcells))) with 55 in M3.
    destruct (Z.eq_dec (bv_unsigned x) (shadow_of FB + 4)) as [E|NE]; [apply M2; lia| apply M3; lia].
  Qed.

  (* ===================================================================== *)
  (** from the destLen store to the clamp entry                             *)
  (* ===================================================================== *)
  (** FROM + 0x4440 (dlen in a0, the reservoir's count in a1) TO THE WALK's POST: A1_headA.a1A_h_dl (the store into
      the destLen local), A1_headA.a1A_h_lv_f2 (the level and flag 2), A1_callA.a1A_callwalkA (the call),
      A1_tailA.a1A_tailA (the tail). The phase invariant is the one entered at the arm's entry memory [m00] and
      D-state [d00], with no new block and K = 0 *)
  Lemma a1A_atDLA : forall (F : actxA) (RNG0 RNG : footprint) (m00 m : mem) (d00 d : DS) (s : PStateA) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (dlen : Z) (inb : list Z) (j8 : list byte)
      (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z) (ps : list Z)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (FR : bvmap 5 word) (fc : bv 32)
      (y1 s0 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x21 x24 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> fpk (ac_L F) RNG0 RNG ->
    axLA LIB LibRepA.hpA AI glob_shzA F RNG m00 d00 d00 LA LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv)
      0 d s m c [] errv ->
    cells_size fsv = 104%nat ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
    A_inllwA.loc_restA (ac_fr F) 0 8 0 m ->
    rw_cells psegs m (ac_fr F + 32) [CB 8 j8] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wr_at psegs m00 (shadow_of (ac_fr F)) 4 ->
    bytes_at psegs m (A1 + 16) (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
    0 <= dlen <= 16384 -> arm_room d00 -> 0 < zlength (d_prog d00) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
    frm0 fc ->
    implMDA RNG (bindD (DslPrimD.dsl_choice 11)
                   (fun lv => bindD DslPrimD.dsl_flag (fun f2 => A1_modelA.a1A_callM RESV f2 lv dlen inb)) d) s
      (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG0 1%N d00 m00 T sn st fsv (wz (ac_gp F)) (wz RATP_A)
         s0)
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) (wz dlen) (wz (mv_nbits c))
               x12 x13 x14 x15 x16 x17
               (wz (zlength inb)) x19 (wz (Z.of_N 1)) x21 (wz SHB) (wz (Z.shiftr (ac_fr F) 3 + SHB)) x24 (wz (V_A F + 576))
               (wz (V_A F)) (wz (V_A F + 192)) x28 x29 x30 x31)
          FR (wz A1_segA.A_A1_DL) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 m d00 d s c LA LBL errv dlen inb j8 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ps T X hv sn st h2 fsv FR fc
           y1 s0 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x21 x24 x28 x29 x30 x31
           AOK ESP FP FPLE AX FSV ELA REST DL SH HW0 BY INR INL DLR ROOM PLP0 ARS SM2 FRM.
    pose proof A_libfullA.lr_frame_full as LR_FRAMEc. pose proof A_libfullA.lr_vm_full as LR_VM.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct VFK as (cf & INF & VSZ).
    destruct (A1_tailA.a1_geomA F AOK ESP) as (AMB & FSH & SHR & FBL & S1R).
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    set (frame := aframe_cells (ac_fr F) T X hv sn st h2 fsv) in *.
    assert (FSZ : Z.of_nat (cells_size frame) = 704)
      by (subst frame; rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
    pose proof AX as (MO & FRC & _ & _ & PRA & _ & _ & _ & _ & MF & DI & _).
    cbn [app] in MO.
    pose proof MO as (_ & _ & _ & _ & SCR & HP & _).
    fold (LBa F LA LBL) in HP.
    assert (PLP : 0 < zlength (d_prog d)) by (rewrite (A_ksiteS.mfa_prog _ _ _ MF); exact PLP0).
    (* ---- sc_in's and sc_out's blocks ---- *)
    assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right. cbn; tauto. }
    assert (IN2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p1, A1, 8208) HP IN1) as (B1K & _ & _).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP IN2L) as (B2K & _ & _).
    unfold ab3_addr, ab3_size in B1K, B2K. cbn [fst snd] in B1K, B2K.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B1K, B2K.
    assert (B1L : AddrA.img_hi <= A1 /\ A1 + 8208 <= ATOP) by (clear - B1K AL; lia).
    assert (B2L : AddrA.img_hi <= A2 /\ A2 + 16400 <= ATOP) by (clear - B2K AL; lia).
    pose proof (In_LBa_l F LA LBL (p1, A1, 8208) IN1) as IN1B. unfold to_ablock in IN1B. cbn [fst snd] in IN1B.
    pose proof (In_LBa_fk F LA LBL _ INF) as INVF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1B INVF
                  ltac:(discriminate)) as D1V.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size fst snd] in D1V.
    assert (D1F : A1 + 8208 <= ac_fr F \/ ac_fr F + 1128 <= A1) by (clear - D1V FS; lia).
    (* ---- the frame's words the segments read ---- *)
    assert (C208 : rw_cells psegs m (ac_s1 F + 208) [C8 (wz (ac_fr F + 32))])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 26%nat ltac:(lia) FRC).
    assert (FSL : forall m', rw_cells psegs m' (ac_s1 F) frame ->
              rw_cells psegs m' (ac_s1 F + 488) [C8 (wz AddrA.p_target_run__514)]
              /\ rw_cells psegs m' (ac_s1 F + 472) [C8 (wz AddrA.p_target_run__51c)]).
    { intros m' H. split.
      - exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m' 61%nat ltac:(lia) H).
      - exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m' 59%nat ltac:(lia) H). }
    (* ==== a1A_h_dl: dlen := a0 ==== *)
    eapply (A1_headA.a1A_h_dl LIB LibRepA.hpA AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
              F RNG m00 d00 d00 LA LBL ps frame 0 d s m c errv (wz dlen) j8);
      [ exact AX | exact AOKs | exact ESP | exact FP | exact C208 | exact DL | ].
    intros m5 AX5 MU5 WM5 DL5.
    assert (LWD : Forall (fun iv : Z * Z =>
                (ac_fr F + A_FK_LOC + Z.of_nat 0 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (0 + 8))
                \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 0 <= fst iv
                    /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 0))
                \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE))
              [(ac_fr F + 32, ac_fr F + 32 + 8)]).
    { unfold A_FK_LOC. repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
    assert (REST5 : A_inllwA.loc_restA (ac_fr F) 0 8 0 m5)
      by exact (A_inllwA.loc_rest_lwA F 0 8 0 m m5 _ AOKs ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) MU5 LWD REST).
    assert (SH5 : rw_cells psegs m5 (shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)]).
    { eapply rw_cells_transport; [exact SH| exact MU5| exact WM5|]. cbn [disjoint_from cells_size csize].
      clear - FSH. split; [lia| exact I]. }
    assert (BY5 : bytes_at psegs m5 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [exact BY| exact MU5|]. unfold to_bytes; rewrite length_map. cbn [disjoint_from].
      zl1a. clear - D1F INL. split; [lia| exact I]. }
    pose proof AX5 as (MO5 & FRC5 & _).
    cbn [app] in MO5.
    pose proof MO5 as (_ & _ & _ & _ & SCR5 & _).
    destruct (A1_callA.scr_outA m5 d LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 SCR5 ELA) as (COUT5 & CIN5 & jo & JO).
    (* ==== a1A_h_lv_f2: the level, flag 2, the scratch pointers ==== *)
    eapply (A1_headA.a1A_h_lv_f2 LIB LibRepA.hpA AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
              F RNG m00 d00 d00 LA LBL ps frame 0 d s m5 c errv (A1 + 16) (A2 + 16));
      [ exact AX5 | exact AOKs | exact ESP | exact FP | exact PLP | lia | exact FSL | exact CIN5 | exact COUT5
      | clear - B1L AH; lia | clear - B2L AH; lia | ].
    intros m7 c7 y11 y13 y14 AX7 MU7 WM7.
    set (lv := (Z.to_N (fst (A_hsiteS.u8DA d)) mod 11)%N) in *.
    set (f2 := fst (ArmKit25A.flagD (snd (A_hsiteS.u8DA d)))) in *.
    set (d7 := snd (ArmKit25A.flagD (snd (A_hsiteS.u8DA d)))) in *.
    assert (LV11 : (lv < 11)%N) by (unfold lv; apply N.mod_lt; discriminate).
    clearbody lv f2 d7.
    replace (Z.of_N lv + -1) with (-1 + Z.of_N lv) by lia.
    pose proof AX7 as (MO7 & FRC7 & _ & _ & PRA7 & _ & _ & _ & _ & MF7 & DI7 & _).
    cbn [app] in MO7.
    assert (PC7 : d_pc d7 <= d_fe d7)
      by (pose proof (A_ksiteS.mfa_pc _ _ _ MF7) as X1; pose proof (A_ksiteS.mfa_fe _ _ _ MF7) as X2; clear - X1 X2; lia).
    assert (LWV2 : Forall (fun iv : Z * Z => V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)
                     [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)])
      by (unfold A_V_SIZE; repeat (apply Forall_cons; [cbn [fst snd]; lia|]); apply Forall_nil).
    destruct (a1_rideVA F _ m5 m7 [C8 (wz dlen)] (Z_to_bv 8 0) A1 inb AOK ESP LWV2 MU7 WM7 D1F INL REST5 DL5 eq_refl SH5 BY5)
      as (REST7 & DL7 & SH7 & BY7).
    assert (HW7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wr_at psegs m7 (shadow_of (ac_fr F)) 4)
      by exact (a1_hdr_wrA F m00 m7 AOKs PRA7 HW0).
    assert (MAP7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m7 (shadow_of (ac_fr F) + 4) 8)
      by exact (a1_map8A (ac_fr F) m7 _
                  ltac:(clear - SHR; pose proof (shadow_of_div AddrA.img_hi) as SIH; unfold SHB in *;
                        Z.div_mod_to_equations; lia) REST7 SH7).
    assert (C208_7 : rw_cells psegs m7 (ac_s1 F + 208) [C8 (wz (ac_fr F + 32))])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m7 26%nat ltac:(lia) FRC7).
    (* ==== the call (A1_callA.a1A_callwalkA) ==== *)
    eapply (A1_callA.a1A_callwalkA RESV AI glob_shzA INF_IMG HCI VERSC ACI_DSLC GS_ACI ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE
              ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG GS_TT GS_CK ZCL
              F RNG m00 m7 d00 d7 s c7 LA LBL errv f2 lv dlen 0 inb LA0 p1 p2 p3 p4 A1 A2 A3 A4 frame);
      [ exact AOK | exact ESP | exact FP | exact MO7 | exact ELA | exact FRC7 | exact FSZ | exact C208_7 | exact PRA7
      | exact BY7 | exact INR | exact INL | exact DLR | exact LV11 | exact DL7 | exact SH7 | exact HW7 | exact MAP7
      | exact DI7 | exact ROOM | exact (A_libfullA.mf_of_mfA8 _ _ _ MF7) | lia | exact PC7 | exact ARS | exact SM2
      | exact FRM | ].
    intros rcv out d' s' RNG' m1 errv1 FR1 fc1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31
           FRM1 FPK1 MO1 FRC1 PR1 KF KFS DLC1 SCO1 OUT1 OL OB RCR DI1 MF1 OB1 Ep1 Epc1 Efe1.
    (* ---- the locals but destLen, and destLen's shadow byte, across the call (its keeps of the callers' frames) ---- *)
    assert (KX71 : forall a, ac_fr F + 40 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                     m1 (Mem.wa a) = m7 (Mem.wa a)).
    { intros a [Ha|Ha].
      - exact (proj1 (KF cf (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf) a INF
                        ltac:(clear - Ha FS; lia) ltac:(clear - Ha; lia))).
      - assert (EQS : shadow_of (ac_fr F + 8 * (a - shadow_of (ac_fr F))) = a).
        { rewrite (shadow_of_div (ac_fr F + 8 * (a - shadow_of (ac_fr F)))).
          pose proof (shadow_of_div (ac_fr F)) as SHF0. clear - Ha FR32 SHF0. Z.div_mod_to_equations. lia. }
        rewrite <- EQS.
        exact (proj1 (KFS cf (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
                        (ac_fr F + 8 * (a - shadow_of (ac_fr F))) INF ltac:(clear - Ha FS; lia))). }
    assert (REST1 : A_inllwA.loc_restA (ac_fr F) 0 8 0 m1).
    { apply (A_inllwA.loc_rest_agreeA (ac_fr F) 0 8 0 m7 m1 ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) REST7).
      intros a Ha. apply KX71. unfold A_FK_LOC, A_FK_LOCSZ in Ha. lia. }
    assert (SH1 : rw_cells psegs m1 (shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SH7|]. intros a Ha. apply KX71. right. cbn in Ha. lia. }
    assert (FP' : fpA F RNG') by exact (AFpZoneA.fpA_fpk AI F RNG RNG' RNG _ _ m AOKs HP FPK1 FP).
    (* ==== the tail (A1_tailA.a1A_tailA) ==== *)
    eapply (A1_tailA.a1A_tailA RESV AI glob_shzA GS_ACI ACI_FILE ACI_BUF NOTE REPORT KEEP HEAPFK
              F RNG0 RNG' m00 m1 d00 d' s' c7 LA LBL errv1
              (if f2 then -1 + Z.of_N lv else Z_DEFAULT_COMPRESSION) (zlength inb) rcv (0 + 5) out p2 A2
              T X hv sn st h2 fsv);
      [ exact AOK | exact ESP | exact FP'
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE| exact FPK1]
      | exact MO1 | exact FSV | exact FRC1 | exact REST1 | exact DLC1 | exact SH1 | exact PR1 | exact IN2 | exact SCO1
      | exact OUT1 | exact OB | clear - OL DLR; lia | exact RCR
      | destruct f2; [clear - LV11; lia| unfold Z_DEFAULT_COMPRESSION; lia]
      | zl1a; clear - INL; lia
      | exact DI1 | exact MF1 | lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact OB1
      | rewrite Ep1, (A_ksiteS.mfa_prog _ _ _ MF7); exact PLP0
      | rewrite Epc1, Efe1; exact PC7
      | exact ARS | exact FRM1 ].
  Qed.

  (* ===================================================================== *)
  (** THE STATEMENT AND THE TOP                                             *)
  (* ===================================================================== *)
  (** r2 (         ): ArmStmtAS.arm_stmtAxTS at k = 1 (its premises, word for word, in its order), with ONE more
      premise, LAST: the four shadow bytes of target_run's fake-frame header are mapped (the premise r2's
      ArmBudAS.arm_stmtAxTSB carries for arm 1, after the bound on s0) *)
  Definition arm1_stmtAW : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
           (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
           (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> MemInvA LIB LibRepA.hpA AI glob_shzA F RNG d s m ->
      cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
      dinv d -> arm_roomA d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> d_nbits d = 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> s4 = wz (Z.of_N 1) -> frm0 fc -> exit_kitA m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
      trrec_okA (ac_L F) m (ac_s1 F) (bv_unsigned s0) ->
      ac_sp F <= bv_unsigned s0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wr_at psegs m (shadow_of (ac_fr F)) 4 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG
            (arm_actA RESV zstepD zkill_def zkill_inf zser_def zser_inf 1%N d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA LIB LibRepA.hpA AI glob_shzA F 1%N T sn st fsv d m gp tp s0 r s' RNG' ms')
            (MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY 1%N)) fc None m (seg_rom psegs)).

  (** the statement IS r2's TS form with one premise added: arm_stmtAxTS 1 gives it *)
  Lemma arm1_stmt_is_TS_plus_one :
    ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB LibRepA.hpA AI glob_shzA exit_kitA 1%N ->
    arm1_stmtAW.
  Proof. intros H. unfold arm1_stmtAW. intros. eapply H; eassumption. Qed.

  Theorem arm1_AW : arm1_stmtAW.
  Proof.
    unfold arm1_stmtAW.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM EXK SM2 TRR S0B HW.
    pose proof A_libfullA.lr_frame_full as LR_FRAMEc. pose proof A_libfullA.lr_vm_full as LR_VM.
    (* ==== the split: the walk to the clamp entry, then       's close ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG 1%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)).
    2: { intros a d' s' RNG' ms' HQ.
         eapply (A_tr_closeA.arm_clampQ_closeA LIB LibRepA.hpA AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF);
           [ exact AOK | exact ESP | reflexivity | exact BOK | exact BLE | exact BSK | exact HQ ]. }
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F LA LBL) in HP.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct VFK as (cf & INF & VSZ).
    destruct (A1_tailA.a1_geomA F AOK ESP) as (AMB & FSH & SHR & FBL & S1R).
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    (* ---- the model: zget, the scratch test (the scratch layer has sc_in and sc_out) ---- *)
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 1%N d) with (zstepD 1%N d).
    rewrite Z1, A1_modelA.op_compressA_split.
    pose proof SCR as (ZIN & ZOUT & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & CIN & COUT & _).
    cbv beta.
    apply (A_hsiteA.implMDA_run_bind RNG _ (fun d0 : DS => (d_t d0, d0))); [intros sx; reflexivity|].
    cbn [fst snd]. cbv beta. rewrite ZIN, ZOUT. cbn [andb negb].
    unfold A1_modelA.a1A_bodyM.
    (* ---- target_run's frame ---- *)
    unfold aframeA in AF.
    set (frame := aframe_cells (ac_fr F) T X hv sn st h2 fsv) in *.
    assert (FSZ : Z.of_nat (cells_size frame) = 704)
      by (subst frame; rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
    assert (C488 : rw_cells psegs m (ac_s1 F + 488) [C8 (wz AddrA.p_target_run__514)])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 61%nat ltac:(lia) AF).
    assert (C472 : rw_cells psegs m (ac_s1 F + 472) [C8 (wz AddrA.p_target_run__51c)])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 59%nat ltac:(lia) AF).
    (* ---- sc_in's and sc_out's blocks ---- *)
    assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right. cbn; tauto. }
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right. cbn; tauto. }
    pose proof (blkA_range AI _ _ _ F LA LBL m (p1, A1, 8208) HP IN1) as (B1K & _ & _).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP IN2L) as (B2K & _ & _).
    unfold ab3_addr, ab3_size in B1K, B2K. cbn [fst snd] in B1K, B2K.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B1K, B2K.
    assert (B1L : AddrA.img_hi <= A1 /\ A1 + 8208 <= ATOP) by (clear - B1K AL; lia).
    assert (B2L : AddrA.img_hi <= A2 /\ A2 + 16400 <= ATOP) by (clear - B2K AL; lia).
    pose proof (In_LBa_l F LA LBL (p1, A1, 8208) IN1) as IN1B. unfold to_ablock in IN1B. cbn [fst snd] in IN1B.
    pose proof (In_LBa_fk F LA LBL _ INF) as INVF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1B INVF
                  ltac:(discriminate)) as D1V.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size fst snd] in D1V.
    assert (D1F : A1 + 8208 <= ac_fr F \/ ac_fr F + 1128 <= A1) by (clear - D1V FS; lia).
    assert (SIN : scr_ivsA LA [(A1 + 16, A1 + 16 + 8192)]).
    { intros iv [<-|[]]. exists (p1, A1, 8208). split; [| unfold ab3_addr, ab3_size; cbn [fst snd]; clear; lia].
      unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia.
      cbn. right; right; left; reflexivity. }
    (* ---- the arms' locals, split at destLen and its shadow byte ---- *)
    destruct (A_inllwA.afk_splitA F m 0 8 0 (-8) ltac:(unfold A_FK_LOCSZ; lia) eq_refl AK)
      as (REST0 & (j8 & DL0) & SH0).
    replace (ac_fr F + A_FK_LOC + Z.of_nat 0) with (ac_fr F + 32) in DL0 by (unfold A_FK_LOC; lia).
    replace (shadow_of (ac_fr F) + 4 + Z.of_nat 0) with (shadow_of (ac_fr F) + 4) in SH0 by lia.
    (* ---- the phase invariant at the entry, no new block (A_inlrdS.axLA, pre = []) ---- *)
    assert (AX0 : axLA LIB LibRepA.hpA AI glob_shzA F RNG m d d LA LBL (pws c) (ac_s1 F) frame 0 d s m c [] errv).
    { unfold axLA, axWA.
      split; [cbn [app]; exact MO|]. split; [exact AF|]. split; [rewrite FSZ; clear - ESPn; lia|].
      split; [clear - S1R; lia|].
      split; [intros a Ha HC; split; [reflexivity| auto]|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [constructor; try reflexivity; try lia; exists []; reflexivity|].
      split; [exact DI|]. split; [reflexivity|]. split; [exact LR|].
      exact (arena_chain_blocks_ofA _ _ _ _ CH). }
    assert (LWV2 : Forall (fun iv : Z * Z => V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)
                     [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)])
      by (unfold A_V_SIZE; repeat (apply Forall_cons; [cbn [fst snd]; lia|]); apply Forall_nil).
    assert (LWV1 : Forall (fun iv : Z * Z => V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE) [(V_A F + 16, V_A F + 24)])
      by (unfold A_V_SIZE; repeat (apply Forall_cons; [cbn [fst snd]; lia|]); apply Forall_nil).
    (* ==== a1A_h_stage: the entry, stage_bytes(V, sc_in, 8192, K_RAW), compressBound ==== *)
    unfold arm_regsA. change (A_ARM_ENTRY 1%N) with A1_segA.A_A1_ENTRY.
    eapply (A1_headA.a1A_h_stage LIB LibRepA.hpA AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF STAGE
              F RNG m d d LA LBL (pws c) frame 0 d s m c errv (A1 + 16) (A2 + 16) (Z_to_bv 8 (-8)));
      [ exact AX0 | exact AOKs | exact ESP | exact FP | exact PLP | lia | exact FRM | exact C488 | exact C472
      | exact CIN | exact COUT | clear - B1L; lia | clear - B1L; lia | clear - B2L AH; lia | exact SIN | exact SH0 | ].
    intros inb d3 RNG3 m3 c3 FR3 fc3 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31
           FPLE3 AX3 MVH MVA DK INL INR BY3 FC3 SH3 LK3 KX3.
    cbv beta zeta.
    assert (FP3 : fpA F RNG3) by exact (AFpZoneA.fpA_fpk AI F RNG RNG3 RNG _ _ m AOKs HP FPLE3 FP).
    pose proof AX3 as (MO3 & FRC3 & _ & _ & PRA3 & _ & _ & _ & _ & MF3 & DI3 & _).
    assert (PLP3 : 0 < zlength (d_prog d3)) by (rewrite (A_ksiteS.mfa_prog _ _ _ MF3); exact PLP).
    assert (REST3 : A_inllwA.loc_restA (ac_fr F) 0 8 0 m3).
    { apply (A_inllwA.loc_rest_agreeA (ac_fr F) 0 8 0 m m3 ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) REST0).
      intros a Ha. apply KX3. unfold A_FK_LOC, A_FK_LOCSZ in Ha. lia. }
    assert (DL3 : rw_cells psegs m3 (ac_fr F + 32) [CB 8 j8]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact DL0|]. intros a Ha. apply KX3. left. cbn in Ha. lia. }
    pose proof (A_leavesA.compressBound_smallA (zlength inb) ltac:(zl1a; clear - INL; lia)) as (_ & CBR).
    set (cb := cbound (zlength inb)) in *.
    (* ==== a1A_h_flag1 ==== *)
    eapply (A1_headA.a1A_h_flag1 LIB LibRepA.hpA AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
              F RNG3 m d d LA LBL (pws c) frame 0 d3 s m3 c3 errv);
      [ exact AX3 | exact AOKs | exact FP3 | exact PLP3 | lia | ].
    intros m4 y12 y13 AX4 MU34 WM34.
    cbv beta.
    destruct (a1_rideVA F _ m3 m4 [CB 8 j8] (Z_to_bv 8 0) A1 inb AOK ESP LWV2 MU34 WM34 D1F INL REST3 DL3 eq_refl SH3 BY3)
      as (REST4 & DL4 & SH4 & BY4).
    set (d4 := snd (ArmKit25A.flagD d3)) in *.
    set (c4 := flag_take_vmc (flag_fill_vmc c3 (to_bytes (d_prog d3)))) in *.
    change (wz (mv_nbits (flag_fill_vmc c3 (to_bytes (d_prog d3))) - 1)) with (wz (mv_nbits c4)).
    destruct (fst (ArmKit25A.flagD d3)) eqn:EF1; cbv beta iota.
    - (* ======== flag 1 = 1: dlen := min(the bound, SC_OUT) ======== *)
      eapply (A1_headA.a1A_h_clamp RNG3 d4 s m4 cb (ac_s1 F) (V_A F) (ac_fr F)); [clear - CBR; lia|].
      intros y12'. cbv beta.
      eapply (a1A_atDLA F RNG RNG3 m m4 d d4 s c4 LA LBL errv (if Z.of_N SC_OUT <? cb then Z.of_N SC_OUT else cb)
                inb j8 LA0 p1 p2 p3 p4 A1 A2 A3 A4 (pws c) T X hv sn st h2 fsv);
        [ exact AOK | exact ESP | exact FP3 | exact FPLE3 | exact AX4 | exact FSV | exact ELA | exact REST4 | exact DL4
        | exact SH4 | exact HW | exact BY4 | exact INR | exact INL
        | change (Z.of_N SC_OUT) with 16384; destruct (Z.ltb_spec 16384 cb) as [HL|HL]; clear - CBR HL; lia
        | exact ROOM | exact PLP | exact ARS | exact SM2 | exact FC3 ].
    - (* ======== flag 1 = 0: dlen := dsl_bounded(SC_OUT), two program bytes ======== *)
      assert (PLP4 : 0 < zlength (d_prog d4)).
      { pose proof AX4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MF4 & _). rewrite (A_ksiteS.mfa_prog _ _ _ MF4). exact PLP. }
      eapply (A1_headA.a1A_h_u16 LIB LibRepA.hpA AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                F RNG3 m d d LA LBL (pws c) frame 0 d4 s m4 c4 errv);
        [ exact AX4 | exact AOKs | exact FP3 | exact PLP4 | lia | ].
      intros m5 y12' y13' y14' AX5 MU45 WM45.
      cbv beta.
      destruct (a1_rideVA F _ m4 m5 [CB 8 j8] (Z_to_bv 8 0) A1 inb AOK ESP LWV1 MU45 WM45 D1F INL REST4 DL4 eq_refl SH4 BY4)
        as (REST5 & DL5 & SH5 & BY5).
      assert (BE : ArmKitM1A.boundedDA SC_OUT d4
                   = ((Z.to_N (fst (A_hsiteS.u8DA d4) + 256 * fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d4)))) mod 16385)%N,
                      snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d4))))).
      { unfold ArmKitM1A.boundedDA, ArmKitM1A.u16DA.
        destruct (A_hsiteS.u8DA d4) as [a' d1']. cbn [fst snd]. destruct (A_hsiteS.u8DA d1') as [b' d3']. reflexivity. }
      assert (BR : 0 <= Z.of_N (fst (ArmKitM1A.boundedDA SC_OUT d4)) <= 16384).
      { rewrite BE. cbn [fst].
        generalize (N.mod_lt (Z.to_N (fst (A_hsiteS.u8DA d4) + 256 * fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d4))))) 16385
                      ltac:(discriminate)).
        generalize ((Z.to_N (fst (A_hsiteS.u8DA d4) + 256 * fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d4)))) mod 16385)%N).
        intros n0 Hn0. clear - Hn0. lia. }
      set (c5 := set_pc (set_pc c4 (u8_pc c4)) (u8_pc (set_pc c4 (u8_pc c4)))) in *.
      change (wz (mv_nbits c4)) with (wz (mv_nbits c5)).
      eapply (a1A_atDLA F RNG RNG3 m m5 d (snd (ArmKitM1A.boundedDA SC_OUT d4)) s c5 LA LBL errv
                (Z.of_N (fst (ArmKitM1A.boundedDA SC_OUT d4)))
                inb j8 LA0 p1 p2 p3 p4 A1 A2 A3 A4 (pws c) T X hv sn st h2 fsv);
        [ exact AOK | exact ESP | exact FP3 | exact FPLE3 | exact AX5 | exact FSV | exact ELA | exact REST5 | exact DL5
        | exact SH5 | exact HW | exact BY5 | exact INR | exact INL | exact BR
        | exact ROOM | exact PLP | exact ARS | exact SM2 | exact FC3 ].
  Qed.
End Arm1A.
