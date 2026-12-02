(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                2 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(* b6 (                ), seat of               the WALK part of the both twin of                   (template md5         ) under the split by name. It takes NO machine step of its own: it applies dsl_hput's two contracts (dsl_hput_segA, dsl_hput_tailA), which the split put into                         two names re-pointed (                   ); the Section declarations of A_hsiteA.v are given their Section arguments; A_HPUT_RET's literal is the both image's        ; the rest is the template's text with the both names; the non-walk part is A_hsiteA.v *)
(* reloc14 79d4d7838cb3041a8ff3445a4918d4c3 *)
(*           (ASan family (c), r1           , over ArmStmtA r11 / A_minvA r6 / A_hsiteS r1: the closes take actx_siteA
   and carry MemInvAc's new last conjunct penvA (A_minvA.penvA_m_frame_armA over the warmA window; the footprint half
   unchanged); r0           ): the proof of A_hsiteS.hput_siteA_stmt, the ASan twin of              's
   hput_siteA: an arm files a raw / zbuf block with dsl_hput, over HZ4 (DUA/Sp/A_hputA: the machine segment with its
   destructor exits, and the tail after a destructor), the destructors' kill_stmtA instances (Section hypotheses, U's
   AM_KILL_DEF / AM_KILL_INF), and the librep laws (Section hypotheses, U's text over the ASan blocks).
   The kit first: the D-monad's run steps over the ASan pointers (U's ArmD/A26D and DU/Sp/A_lib have U's pointers), the
   op-byte simulation, and the handle-list facts. Then the closes (the destructor's pre minvK_closeHA, the filed state
   minv_file_closeHA, both over a warmA window) and the site: the slot read, HZ4's segment with its three exits (no
   destructor: the slot store and the return; deflateEnd / inflateEnd: the kill statement, the route X fact that the
   destructor kept the arena list, HZ4's tail, then the file law at the destructor's end).
   A note for lia: it sees every arithmetic hypothesis and splits every visible disjunction, so each exit first clears
   the facts the machine step consumed, and the kind disjunction is folded (kind_okA). *)
(* r2 AU (         , claims             ,                    /       ): the proof of A_hsiteS.hput_siteA_stmt on the
   r2 asan-ubsan image, over the placed AU A_hputAW (dsl_hput_segA) and the placed non-walk half A_hsiteA. From the
   11-15 Both text by the Both route:            +                , then                +                ; the
   D17b.DU.Sp H_hput import re-pointed to D17b.DU.Tr2.Sp as in the placed A_hsiteA (                       ).
   RETARGET notes: the two REVIEW literals are A_hputA.A_HPUT_RET, written (addr! (AddrAU.f_dsl_hput + 0x50)), the same
   offset as the AU A_hputA (                       ). addr-audit: the SHW assert states the layout constants by name
   (ShadowA.SHB, LayoutA.HIGHMEM_LO) and unfolds them in SHW at once, the same term as before (                        ).
        hput_siteA_deflEnd and hput_siteA_inflEnd are PROOF-ONLY cuts of hput_siteA's Qed (its deflateEnd / inflateEnd
   exits; statement = the proof state at the exit, proof = the original tactics;                        +
                   ); not for use by other texts. hput_siteA's statement and closed type are unchanged. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import H_hput.   (* zbyte_at, u8_val / u8_pc / u8_pre, hput_list *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hputA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AFpZoneA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hputAW.   (* b6: the walk part of A_hputA under the split by name *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation MDA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
(* b6: the split by name (            's        of       ): the non-walk part of this text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hsiteA.


(* ===================================================================== *)
(** ** The site                                                          *)
(* ===================================================================== *)
Section HsiteA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation KILLDA := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.z_killD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA zkill_def zkill_inf).
  (** mmap-port's __asan_memset in the footprint form (HZ4) *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** A_minvA r5's frame laws (the client-wise forms) and its image client ranges *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI)
        \/ (exists a', (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a' \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a') /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv.
  (** U's A_sites laws over the ASan blocks (arm_machA's lr_clearA / lr_kindsA / lr_hp_noneA,           's text) *)
  Hypothesis LR_CLEAR : forall m d ps LA LBL i, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.lib_payload (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty)) = false ->
    librep m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.hclr i d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.set_nthN i ps 0) LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF <-> exists z ds, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds))
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF <-> exists z st, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z st))
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = None) /\ (exists pv, hp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e) pv /\ 0 <= pv < 2^64)
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW <-> exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs))
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF <-> exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs)).
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  (** a library stream's z_stream lies inside a library arena block (U's lr_zstrm) *)
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = Some o ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.lib_payload (Some o) = true -> exists p A t, In (p, A, t) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) /\ A + 16 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i ps 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i ps 0 + 112 <= A + t.
  (** filing a raw / zbuf block that lies in a payload arena block (U's ArmStmtU.lr_file_stmt, route X: the          of the
      library before the block's grant; the fresh payload apart from dsl.c's statics and the older library arena) *)
  Hypothesis LR_FILE : forall m d ps LA LBL i kind o bs pv, librep m d ps LA LBL -> (i < 16)%N ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty ->
    (kind = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW /\ o = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs) \/ (kind = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF /\ o = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs) -> 0 < pv < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes bs) ->
    (exists p A t, In (p, A, t) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA) /\ pv = A + 16 /\ 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs <= t) ->
    (forall j, (j < 16)%N -> j <> i -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN j (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) <> None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN j ps 0 <> pv) ->
    forall (m0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (d0 : DS) ps0 LA0 LBL0 blk, librep m0 d0 ps0 LA0 LBL0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d0 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d -> LA = blk :: LA0 ->
    (forall a, pv <= a < pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI) /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA0) a) ->
    librep m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.set_nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.hput_eA kind o (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.set_nthN i ps pv) LA LBL.
  (** the destructors (U's AM_KILL_DEF / AM_KILL_INF) *)
  Hypothesis AM_KILL_DEF : forall F d i z ds pv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.kill_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_DEFLATE_END (zkill_def z ds) pv F i d.
  Hypothesis AM_KILL_INF : forall F d i z st pv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z st) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.kill_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_INFLATE_END (zkill_inf z st) pv F i d.

  (* ------------------------------------------------------------------ *)
  (** *** the site                                                        *)
  (* ------------------------------------------------------------------ *)
  (**           (   , proof only): the deflEnd exit of hput_siteA, cut out of its proof after the
      exit's head clear; the statement is the proof state there (Show), the proof the original tactics *)
  Lemma hput_siteA_deflEnd :
      forall (F : actxA),
      forall (RNG : footprint),
      forall (d : DS),
      forall (s : PStateA),
      forall (m : mem),
      forall (c : vmc),
      forall (A : Z),
      forall (LA' LBL : list ablk3),
      forall (errv : word),
      forall (kind : Z),
      forall (o : zobj),
      forall (bs : list Z),
      forall (pb : aptrA),
      forall (tsz : Z),
      forall (ar : list (aptrA * Z)),
      forall (m0 : mem),
      forall (d0 : DS),
      forall (ps0 : list Z),
      forall (LBL0 : list ablk3),
      forall (sp : Z),
      forall (frame : list cell),
      forall (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (AOK : actx_siteA F),
      forall (FP : fpA F RNG),
      forall (V : VAT psegs m (V_A F) c),
      forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
      forall (WF : vm_wf d),
      forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) ((pb, A, tsz) :: LA')),
      forall (SCR : scratch_okA m d ((pb, A, tsz) :: LA')),
      forall (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F ((pb, A, tsz) :: LA') LBL) m),
      forall (LR : librep m d (pws c) ((pb, A, tsz) :: LA') LBL),
      forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
      forall (SO : stdout_file m (psa_so s)),
      forall (PAY : bytes_at psegs m (ac_pay F) (to_bytes (d_prog d))),
      forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
      forall (pbf : aptrA),
      forall (Abf nbf : Z),
      forall (EBF : ac_buf F = (pbf, Abf, nbf)),
      forall (MI : mem_inv psegs m),
      forall (STK : stk psegs m (ac_lo F) (ac_sp F)),
      forall (SZ0 : stk_shz0 psegs m (ac_sp F) 131072),
      forall (SW : stk_shw psegs m (ac_sp F) 131072),
      forall (SHZV : shz0 psegs m (V_A F) A_V_SIZE),
      forall (GLOB : glob_shzA m),
      forall (VHU : vhull_okA RNG m (V_A F)),
      forall (PENm : PenvA.penvA_m m),
      forall (PENr : PenvA.penvA_rng RNG),
      forall (DINV : dinv d),
      forall (PLP : 0 < zlength (d_prog d)),
      forall (FRM : rw_cells psegs m sp frame),
      forall (FSZ : sp + Z.of_nat (cells_size frame) = ac_sp F),
      forall (SP16 : sp mod 16 = 0),
      forall (SPLO : ac_sp F - 131072 + 32768 + 64 <= sp),
      forall (KO : kind_okA kind o bs),
      forall (FB : Forall (λ b : Z, 0 <= b < 256) bs),
      forall (DAR : d_arena d = (pb, tsz) :: ar),
      forall (TSZ : 16 + zlength bs <= tsz),
      forall (PBS : bytes_at psegs m (mv_arena c + 16) (to_bytes bs)),
      forall (HV : ∀ (j : N) (ob : zobj), (j < 16)%N → h_p (nthN j (d_h d) h_empty) = Some ob → lib_payload (Some ob) = true → ¬ mv_arena c <= nthN j (pws c) 0 < mv_arena c + tsz),
      forall (AR4 : (4 ≤ length ar)%nat),
      forall (HW : ∀ j : N, (j < 16)%N → h_p (nthN j (d_h d) h_empty) ≠ None → nthN j (pws c) 0 ≠ mv_arena c + 16),
      forall (LR0 : librep m0 d0 ps0 (tl ((pb, A, tsz) :: LA')) LBL0),
      forall (ET0 : d_t d0 = d_t d),
      forall (RA2 : bv_unsigned x1 mod 2 = 0),
      forall (FRM0 : frm0 fc),
      forall (MO0 : MemInvAo librep hp AI glob_shzA F RNG d s m c ((pb, A, tsz) :: LA') LBL errv),
      forall (A32 : ac_sp F mod 32 = 0),
      forall (ALO : ATOP + 4096 <= ac_lo F),
      forall (ALS : ac_lo F + 131072 <= ac_sp F),
      forall (AAB : ac_sp F + 536 <= ac_ab F),
      forall (AB47 : ac_ab F <= 2 ^ 47),
      forall (FR32 : ac_fr F mod 32 = 0),
      forall (INB : In (pbf, Abf, nbf) (ac_lb F)),
      forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
      forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
      forall (FKA : ∀ b : ABase.ablock, In b (ac_fk F) → ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
      forall (VFK : ∃ c : Z, In {| ABase.ab_kind := ABase.ABFake c; ABase.ab_addr := ac_fr F; ABase.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) ∧ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c),
      forall (UZ2 : In [ABase.AMALLOC_PC; (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U (ac_L F))),
      forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
      forall (RV : amem_rng (V_A F) A_V_SIZE),
      forall (VIM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= V_A F),
      forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
      forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
      forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
      forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
      forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
      forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
      forall (MC : MemInvAc librep hp AI glob_shzA F RNG d s m c),
      forall (WFC : vmc_wf c),
      forall (RVV : amem_rng (V_A F) VSIZE),
      forall (VIM' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= V_A F),
      forall (PLC : 0 < mv_prog_len c),
      forall (VT : V_A F + VSIZE <= ATOP),
      forall (E1 : mv_prog c = ac_pay F),
      forall (E2 : mv_prog_len c = zlength (d_prog d)),
      forall (EA : mv_arena c = A),
      forall (AP : 0 < A),
      forall (TR : 16 <= tsz <= 16 + 65536),
      forall (next : Z),
      forall (HC : rw_cells psegs m A [C8 (wz next); C8 (wz tsz)]),
      forall (CH' : arena_chain psegs m next ar LA'),
      forall (b : Z),
      forall (d1 : DS),
      forall (EU : u8DA d = (b, d1)),
      forall (UB : b = u8_val c (to_bytes (d_prog d))),
      forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (u8_pc c))),
      forall (WF1 : vm_wf d1),
      forall (K1 : AKitDefs.dkeepA d d1),
      forall (DINV1 : dinv d1),
      forall (BR : 0 <= b < 256),
      let slotZ : Z := b mod 16 in
      forall (SLR : 0 <= slotZ < 16),
      forall (KP : d_prog d1 = d_prog d),
      forall (KC : d_cfg d1 = d_cfg d),
      forall (KFE : d_fe d1 = d_fe d),
      forall (KH : d_h d1 = d_h d),
      forall (KT : d_t d1 = d_t d),
      forall (KA : d_arena d1 = d_arena d),
      forall (KB : d_blocks d1 = d_blocks d),
      forall (KS : d_sched32 d1 = d_sched32 d),
      forall (KN : d_alloc_n d1 = d_alloc_n d),
      forall (KOB : d_out_bytes d1 = d_out_bytes d),
      forall (KOW : d_out_written d1 = d_out_written d),
      forall (KDG : d_digest d1 = d_digest d),
      forall (KTE : d_terse d1 = d_terse d),
      forall (KL : d_live d1 = d_live d),
      forall (KB' : d_blocks d1 = d_blocks d),
      forall (kd p0 n0 : Z),
      forall (NTH : nth_error (mv_h c) (Z.to_nat slotZ) = Some (kd, p0, n0)),
      let e0 : handle zobj := nthN (Z.to_N slotZ) (d_h d) h_empty in
      forall (EKD : kd = h_kind e0),
      forall (HPP : hp (h_p e0) p0),
      forall (P0R : 0 <= p0 < 2 ^ 64),
      forall (EN0 : n0 = h_n e0),
      forall (KD : kd = K_DEF ↔ ∃ (z : zstrm) (ds : deflate_state), h_p e0 = Some (ZO_def z ds)),
      forall (KI : kd = K_INF ↔ ∃ (z : zstrm) (st : inflate_state), h_p e0 = Some (ZO_inf z st)),
      forall (K0 : kd = 0 → h_p e0 = None),
      forall (KDR : 0 <= kd <= 64),
      forall (EP0 : p0 = nthN (Z.to_N slotZ) (pws c) 0),
      forall (INHB : In {| ABase.ab_kind := ABase.ABHeap pb; ABase.ab_addr := A; ABase.ab_size := tsz |} (LBa F ((pb, A, tsz) :: LA') LBL)),
      forall (HB0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= A),
      forall (HB1 : 0 <= tsz),
      forall (HB2 : A + tsz <= ATOP),
      forall (ZL : 0 <= zlength bs),
      forall (HK' : 0 <= kind < 2 ^ 31),
      forall (Hp' : zu64 (mv_arena c + 16)),
      forall (Hn' : zu64 (zlength bs)),
      forall (LOA' : ATOP <= ac_lo F),
      forall (LO' : ac_lo F + 4192 <= sp),
      forall (FS0 : 0 <= Z.of_nat (cells_size frame)),
      forall (SP47' : sp <= 2 ^ 47),
      forall (VLOW' : V_A F + VSIZE <= ac_lo F),
      forall (SEPP' : mv_prog c + mv_prog_len c <= ac_lo F),
      forall (SZS' : stk_shz0 psegs m (sp - 64) 4128),
      forall (STlo : stk psegs m (ac_lo F) sp),
      forall (SThi : stk psegs m sp (ac_sp F)),
      forall (FSTK' : ExecF.rng RNG (ac_lo F) (sp - ac_lo F)),
      forall (HL16 : length (mv_h c) = 16%nat),
      forall (DHL : length (d_h d) = 16%nat),
      forall (SPW : ATOP + 4096 <= sp - 4192),
      forall (VL6 : V_A F + 648 <= ac_lo F),
      forall (SHW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= shadow_of (sp - 4192) ∧ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO),
      forall (DW : ∀ X n : Z, X + n <= V_A F + 16 ∨ V_A F + 648 <= X → X + n <= sp - 4192 ∨ sp <= X → X + n <= shadow_of (sp - 4192) ∨ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= X → disjoint_from (A_hputA.hput_ws (V_A F) slotZ sp) X n),
      forall (WA : warmA F (A_hputA.hput_ws (V_A F) slotZ sp) []),
      forall (LEN5 : (5 ≤ length ((pb, A, tsz) :: LA'))%nat),
      forall (INHD : In (pb, A, tsz) (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL)),
      forall (FRESH : ∀ a : Z, A + 16 <= a < A + 16 + zlength bs → ¬ A_DSLC_LO <= a < A_DSLC_HI ∧ ¬ in_ablk3 (lib_arenaA LA') a),
      kd = 3 → A_hputA.hput_kdtor RNG x1 (wz (ac_gp F)) (wz RATP_A) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) c (to_bytes (d_prog d)) kind (mv_arena c + 16) (zlength bs) (ac_lo F) m (λ ms' : machine_state, implMDA RNG ((if kd =? 0 then ret tt else modify (λ d2 : DS, sd_h d2 (set_nthN (Z.to_N slotZ) (d_h d2) h_empty));;; KILLDA kd (h_p e0) (h_n e0)) d1) s (λ (r : unit * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state), implMDA RNG' ((modify (λ d2 : DS, sd_h d2 (set_nthN (Z.to_N slotZ) (d_h d2) {| h_kind := kind; h_p := Some o; h_n := zlength bs |}));;; ret (Z.to_N slotZ)) r.2) s' (λ (r0 : N * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'1 : machine_state), AFpZone.fpk (ac_L F) RNG RNG'0 ∧ hputA_postA librep hp AI glob_shzA F d m ((pb, A, tsz) :: LA') sp frame kind o (zlength bs) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r0 s'0 RNG'0 ms'1) ms'0) ms') A_hclearA.A_DEFLATE_END p0.
  Proof.
    intros F RNG d s m c A LA' LBL errv kind o bs pb tsz ar m0 d0 ps0 LBL0 sp frame x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V REL WF CH SCR HP LR AEF SO PAY CFG pbf Abf nbf EBF MI STK SZ0 SW SHZV GLOB VHU PENm PENr DINV PLP FRM FSZ SP16 SPLO KO FB DAR TSZ PBS HV AR4 HW LR0 ET0 RA2 FRM0 MO0 A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK UZ2 UZ1 RV VIM VAB FSTK FV FVS FFR FFRS MC WFC RVV VIM' PLC VT E1 E2 EA AP TR next HC CH' b d1 EU UB REL1 WF1 K1 DINV1 BR slotZ SLR KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE KL KB' kd p0 n0 NTH e0 EKD HPP P0R EN0 KD KI K0 KDR EP0 INHB HB0 HB1 HB2 ZL HK' Hp' Hn' LOA' LO' FS0 SP47' VLOW' SEPP' SZS' STlo SThi FSTK' HL16 DHL SPW VL6 SHW DW WA LEN5 INHD FRESH.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in SHW.
      intros EK m' j8 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HD.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      destruct HD as (V' & MI' & ST' & FRh & PB' & RT' & SZV' & SZP' & SZS'' & MU & WM).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hv1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hslot
        in V', MU |- *.
      rewrite <- UB in V', MU |- *. fold slotZ in V', MU |- *.
      set (cK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat slotZ)))
        in *.
      (* the model: clear the slot, then the destructor *)
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(unfold K_DEF in EK; lia)). apply implMDA_modify_bind.
      destruct (proj1 KD EK) as (z & ds & EP).
      change (sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) h_empty)) with (hclr (Z.to_N slotZ) d1).
      unfold z_killD. rewrite EP.
      (* the destructor's pre at m' *)
      assert (FRM' : rw_cells psegs m' sp frame).
      { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. apply DW; [right; lia| right; lia| right; lia]. }
      assert (STF : stk psegs m' (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m' (ac_lo F) (sp + -64) _ ST' FRh ltac:(lia)) as X. cbn [cells_size csize Nat.add] in X.
        replace (sp + -64 + Z.of_nat 64) with sp in X by lia.
        apply (stk_merge psegs m' (ac_lo F) sp (ac_sp F)); [exact X| | lia].
        eapply stk_transport_disjoint; [exact SThi| exact MU| exact WM|]. apply DW; [right; lia| right; lia| right; lia]. }
      assert (SO' : stdout_file m' (psa_so s)).
      { eapply stdout_file_munchA; [exact SO| exact MU| exact WM| |]; apply DW; lia. }
      assert (SZ0' : stk_shz0 psegs m' (ac_sp F) 131072).
      { unfold stk_shz0, shz0, u8ro in SZ0, SZS'' |- *.
        eapply bytes_at_zero_patchA; [exact SZ0| exact SZS''| exact MU|].
        intros x Hx Hn. replace (sp - 64 - 4128) with (sp - 4192) in Hn by lia.
        rewrite (nshz_win4128 sp SP16 ltac:(lia)) in Hn.
        apply (hput_ws_outside_shA (V_A F) slotZ sp x SLR); [| lia| exact SP16| | exact Hn].
        - unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in RVV. lia.
        - apply (stk_shadow_bandA (ac_sp F) x); [lia| lia| exact Hx]. }
      assert (DB : forall bq, In bq ((pb, A, tsz) :: LA') ->
                   disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) (ab3_addr bq) (ab3_size bq)).
      { intros bq Hbq. eapply blk_hput_disjA; [exact HP| exact AOK| | exact SLR| lia| lia].
        apply in_or_app; right; apply in_or_app; left; exact Hbq. }
      assert (SCRK : scratch_okA m' d1 ((pb, A, tsz) :: LA')).
      { eapply scratch_okA_munchA; [exact SCR| exact KT| exact MU| exact WM| | | | | exact DB]; apply DW; lia. }
      assert (RELK : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slotZ) d1) cK).
      { subst cK. apply (vm_rel_hclrHA hp LR_HP_NONE F d1 (set_pc c (u8_pc c)) slotZ REL1 ltac:(lia)). vmcbn. rewrite HL16. lia. }
      assert (PWSK : set_nthN (Z.to_N slotZ) (pws cK) p0 = pws c).
      { subst cK. rewrite pws_set_hA. rewrite <- (pws_set_hA c). apply (pws_hclear_restoreA c slotZ kd p0 n0 NTH). lia. }
      assert (MKc : MemInvKcA librep hp AI glob_shzA F RNG (Z.to_N slotZ) p0 d1 s m' cK ((pb, A, tsz) :: LA') LBL).
      { eapply (minvK_closeHA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d d1 s m m' _ c cK _ LBL errv (Z.to_N slotZ) p0 MO0 AOK MU WM WA MI' STF SO' SZ0' SCRK V'
                  RELK WF1); first [subst cK; vmcbn; reflexivity| exact PWSK| assumption]. }
      (* the destructor *)
      pose proof (AM_KILL_DEF F d1 (Z.to_N slotZ) z ds p0 ltac:(rewrite KH; exact EP)) as KSt. unfold kill_stmtA in KSt.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (KSt RNG s); [exact AOK| exact FP| exact MKc| exact DINV1| | | reflexivity| reflexivity| | reflexivity| exact FRM0].
        - unfold ARM_STACK_A, KILL_STACK_A. rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by lia. clear - SP16. Z.div_mod_to_equations. lia.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.A_HPUT_RET. rewrite unsigned_lit by lia. reflexivity. }
      cbv beta. intros [[] dk] s2 RNG2 ms2 [FPLE PO]. unfold kill_postA in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & -> & FRM2 & MC2
                      & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
      rewrite unsigned_lit in STK2 by lia.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.A_HPUT_RET.
      rewrite (ret_pc_even (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_hput + 0x50))) by lia.   (* r2 AU: A_HPUT_RET = dsl_hput + 0x50 (retarget REVIEW: an address) *)
      fold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.A_HPUT_RET.
      (* after the destructor: the invariant opened at m2, the frames restored, the D-state's shape *)
      pose proof MC2 as MC2'. apply MemInvAc_iff in MC2' as (LA2 & LBL2 & errv2 & MO2).
      pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & SPC2
                         & MI2 & ST2 & AUX2 & RTC2 & SZ02 & SW2 & SHZV2 & GLOB2 & VHU2 & PEN2).
      fold (LBa F LA2 LBL2) in HP2.
      destruct (stk_split psegs m2 (ac_lo F) (sp + -64) (ac_sp F) ST2 ltac:(lia)) as [ST2lo ST2hi].
      assert (FRh2 : rw_cells psegs m2 (sp + -64) [CB 8 j8; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
      { eapply (rw_cells_restoreA m' m2); [exact FRh| intros a Ha; apply STK2; cbn [cells_size csize Nat.add] in Ha; lia|].
        cbn [cells_size csize Nat.add]. destruct (stk_split psegs m2 (sp + -64) (sp + -64 + Z.of_nat 64) (ac_sp F) ST2hi ltac:(lia))
          as [X _]. exact X. }
      assert (FRM2' : rw_cells psegs m2 sp frame).
      { eapply (rw_cells_restoreA m' m2); [exact FRM'| intros a Ha; apply STK2; lia| rewrite FSZ].
        destruct (stk_split psegs m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(lia)) as [_ X]. exact X. }
      pose proof (kf_eq _ _ KF2) as EDK.
      assert (DKH : d_h dk = set_nthN (Z.to_N slotZ) (d_h d1) h_empty) by (rewrite EDK; unfold hclr; destruct d1; reflexivity).
      assert (DKA : d_arena dk = d_arena d1 /\ d_t dk = d_t d1 /\ d_prog dk = d_prog d1 /\ d_cfg dk = d_cfg d1
                    /\ d_sched32 dk = d_sched32 d1 /\ d_alloc_n dk = d_alloc_n d1).
      { rewrite EDK. unfold hclr. destruct d1; cbn; repeat split; reflexivity. }
      destruct DKA as (DKA & DKT & DKP & DKC & DKS & DKN).
      assert (PLPK : 0 < zlength (d_prog dk)) by (rewrite DKP, KP; exact PLP).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG2 dk s2 m2 cK AOK MC2 PLPK)
        as (WFCK & PREK & _ & _ & SZVK & _ & RVK & _ & _ & _).
      (* the route X fact: the destructor kept the arena list (it writes only its victim's z_stream, inside a library
         arena block; the chain lives in the blocks' headers) *)
      destruct (LR_ZSTRM m d (pws c) _ LBL (Z.to_N slotZ) _ LR ltac:(lia) EP eq_refl) as (pvz & Avz & tvz & Hvz & Vz1 & Vz2).
      rewrite <- EP0 in Vz1, Vz2.
      assert (INvz : In (pvz, Avz, tvz) (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.In_lib_arenaA; exact Hvz).
      assert (HDR : forall bq a, In bq ((pb, A, tsz) :: LA') -> 16 <= ab3_size bq -> ab3_addr bq <= a < ab3_addr bq + 16 ->
                    m2 (Mem.wa a) = m (Mem.wa a)).
      { intros bq a Hbq Hsz Ra.
        assert (INq : In bq (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hbq).
        transitivity (m' (Mem.wa a)).
        - apply PA2; [exists bq; split; [exact Hbq| lia]|]. intros Rv.
          destruct (ablk3_eq_dec bq (pvz, Avz, tvz)) as [->|NEb]; [unfold ab3_addr in Ra; cbn in Ra; lia|].
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
          assert (NEab : to_ablock bq <> to_ablock (pvz, Avz, tvz)).
          { intros Eq. apply NEb. destruct bq as [[pq Aq] nq]. unfold to_ablock in Eq. injection Eq as E1q E2q E3q. subst. reflexivity. }
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                        (In_LBa_l _ _ _ _ INq) (In_LBa_l _ _ _ _ INvz) NEab) as DJ.
          destruct bq as [[pq Aq] nq]. unfold ab3_addr, ab3_size in *. cbn in DJ, Ra, Hsz. lia.
        - apply MU. rewrite Mem.wa_unsigned by (pose proof (blkA_range AI _ _ _ F _ LBL m bq HP INq) as (R1 & R2 & R3);
                                                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
                                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1; lia).
          eapply disjoint_outside; [eapply (blk_hput_disjA AI F RNG s _ LBL m bq slotZ sp HP AOK INq SLR); lia|]. lia. }
      assert (ELAK : LA2 = (pb, A, tsz) :: LA').
      { symmetry. apply (arena_chain_uniqHA m2 (mv_arena cK) (d_arena dk)); [| exact CH2].
        rewrite DKA, KA. subst cK. vmcbn. apply (arena_chain_hdr_keepHA m m2); [exact HDR| exact CH]. }
      subst LA2.
      (* the payload survived the slot clear and the destructor *)
      assert (PBS2 : bytes_at psegs m2 (mv_arena c + 16) (to_bytes bs)).
      { assert (PBS1 : bytes_at psegs m' (mv_arena c + 16) (to_bytes bs)).
        { eapply bytes_at_transport; [exact PBS| exact MU|]. unfold to_bytes; rewrite length_map.
          eapply disjoint_from_subA; [apply (blk_hput_disjA AI F RNG s _ LBL m (pb, A, tsz) slotZ sp HP AOK INHD SLR); lia| | |];
            unfold ab3_addr, ab3_size; cbn [fst snd]; unfold zlength in *; lia. }
        destruct PBS1 as (Q0 & Q1' & QB). split; [exact Q0|]. split; [exact Q1'|]. intros i Hi. rewrite <- (QB i Hi). unfold mrd.
        unfold to_bytes in Hi; rewrite length_map in Hi.
        assert (EQa : m2 (Mem.wa (mv_arena c + 16 + Z.of_nat i)) = m' (Mem.wa (mv_arena c + 16 + Z.of_nat i))).
        { apply PA2.
          - exists (pb, A, tsz). split; [left; reflexivity| unfold ab3_addr, ab3_size; cbn [fst snd]; unfold zlength in *; lia].
          - pose proof (HV (Z.to_N slotZ) (ZO_def z ds) ltac:(lia) ltac:(fold e0; exact EP) eq_refl) as NIN. rewrite <- EP0 in NIN.
            intros Rv. destruct (ablk3_eq_dec (pvz, Avz, tvz) (pb, A, tsz)) as [Ehd|NEb].
            + injection Ehd as E1' E2' E3'. subst pvz Avz tvz. apply NIN. lia.
            + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
              assert (NEab : to_ablock (pvz, Avz, tvz) <> to_ablock (pb, A, tsz)).
              { intros Eq. apply NEb. unfold to_ablock in Eq. injection Eq as E1q E2q E3q. subst. reflexivity. }
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                            (In_LBa_l _ _ _ _ INvz) (In_LBa_l _ _ _ _ INHD) NEab) as DJ.
              cbn in DJ. unfold zlength in *. lia. }
        rewrite EQa. reflexivity. }
      (* the tail of dsl_hput: the slot store, the frame down, the return *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputAW.dsl_hput_tailA RNG2 sp (V_A F) cK slotZ kind (mv_arena c + 16)
                  (zlength bs) (ac_lo F) m2 FR2 fc2 j8 x1 x8 x9 x18 x19 x20 x21 (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5
                  a6 a7 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6);
          [exact V2| exact WFCK| | exact RVK| exact MI2| exact SLR| exact HK'| exact Hp'| exact Hn'| exact ST2lo| exact LOA'| lia
          | exact VLOW'| exact FRh2| exact SZVK| | | ].
        - pose proof PREK as (_ & ALK & _). exact ALK.
        - (*         (the release path): the destructor's post is fpk; the stack and V are zone-apart *)
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FSTK'|].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.stack_zapart; [exact AOK| lia].
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FV|].
          exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.V_zapart AI F _ _ _ _ AOK HP2)).
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FVS|].
          exact (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.V_zapart AI F _ _ _ _ AOK HP2))). }
      intros ms3 PT. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_tail_postA in PT.
      destruct PT as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & ST3).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      apply implMDA_modify_bind. apply implMDA_retD'. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      split; [exact FPLE|].
      (* the filed state at m3 *)
      set (c3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h cK (hput_list (mv_h cK) (Z.to_nat slotZ) (kind, mv_arena c + 16, zlength bs))) in *.
      set (d3 := sd_h dk (set_nthN (Z.to_N slotZ) (d_h dk) {| h_kind := kind; h_p := Some o; h_n := zlength bs |})).
      assert (HLK : length (mv_h cK) = 16%nat)
        by (subst cK; vmcbn; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_list_length; [exact HL16| lia]).
      assert (PWS3 : pws c3 = set_nthN (Z.to_N slotZ) (pws cK) (mv_arena c + 16)).
      { subst c3. rewrite pws_set_hA, hput_list_set_nthA by (rewrite HLK; lia).
        rewrite map_set_nthA, set_nthN_set_nth, Z_nat_NA by lia. reflexivity. }
      assert (D3 : forall X n, (X + n <= V_A F + 16 \/ V_A F + 648 <= X) -> (X + n <= sp - 64 \/ sp <= X) ->
                   disjoint_from [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] X n).
      { intros X n H1 H2. cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
      assert (WA3 : warmA F [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] []).
      { apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
      assert (FRM3 : rw_cells psegs m3 sp frame).
      { eapply rw_cells_transport; [exact FRM2'| exact MU3| exact WM3|]. apply D3; [right; lia| right; lia]. }
      assert (STF3 : stk psegs m3 (ac_lo F) (ac_sp F)).
      { apply (stk_merge psegs m3 (ac_lo F) sp (ac_sp F)); [exact ST3| | lia].
        destruct (stk_split psegs m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(lia)) as [_ X].
        eapply stk_transport_disjoint; [exact X| exact MU3| exact WM3|]. apply D3; [right; lia| right; lia]. }
      assert (SO3 : stdout_file m3 (psa_so s2)).
      { eapply stdout_file_munchA; [exact SO2| exact MU3| exact WM3| |]; apply D3; lia. }
      assert (SZ03 : stk_shz0 psegs m3 (ac_sp F) 131072).
      { pose proof (stk_shadow_rangeA (ac_sp F) ltac:(lia) ltac:(lia)) as (SR1 & SR2).
        unfold stk_shz0, shz0, u8ro in SZ02 |- *. eapply bytes_at_transport; [exact SZ02| exact MU3|]. rewrite repeat_length.
        apply D3; [unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in RVV; lia| left; lia]. }
      assert (SCR3 : scratch_okA m3 d3 ((pb, A, tsz) :: LA')).
      { eapply scratch_okA_munchA; [exact SCR2| subst d3; dvcbnH; reflexivity| exact MU3| exact WM3| | | | |].
        1-4: apply D3; lia.
        intros bq Hbq. assert (INq : In bq (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL2))
          by (apply in_or_app; right; apply in_or_app; left; exact Hbq).
        pose proof (blkA_range AI _ _ _ F _ LBL2 m2 bq HP2 INq) as (R1 & R2 & R3).
        assert (VB : ab3_addr bq + ab3_size bq <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr bq)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.V_apart_blk; eassumption).
        apply D3; [unfold A_V_SIZE in VB; lia| left; lia]. }
      assert (DHLK : length (d_h dk) = 16%nat) by (rewrite DKH, length_set_nthN, KH; exact DHL).
      assert (DINV3 : dinv d3).
      { subst d3. apply dinv_set_hA; [exact DINV2| | | |]; rewrite ?set_nthN_set_nth.
        - rewrite length_set_nth. exact DHLK.
        - apply Forall_set_nthA; [exact (vw_h _ (di_wf _ DINV2))|]. cbn.
          destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF, zlength in *; lia.
        - apply Forall_set_nthA; [exact (di_h0 _ DINV2)|]. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; intros; lia.
        - apply Forall_set_nthA; [exact (di_bytes _ DINV2)|]. intros bs' [Eb|Eb]; cbn in Eb;
            destruct KO as [[_ ->]|[_ ->]]; inversion Eb; subst; exact FB. }
      assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3).
      { subst d3 c3. pose proof REL2 as RR. unfold vm_rel in RR |- *. dvcbnH_in RR. dvcbnH. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite hput_list_set_nthA, set_nthN_set_nth, Z_nat_NA by (rewrite ?HLK; lia).
        apply hs_rel_putA; [assumption| rewrite HLK; lia|]. unfold h_rel. cbn. repeat split; try lia. apply LR_HP_SOME. lia. }
      assert (WF3 : vm_wf d3) by exact (di_wf _ DINV3).
      assert (PAYHD : exists p A' t, In (p, A', t) (pay_arenaA ((pb, A, tsz) :: LA')) /\ mv_arena c + 16 = A' + 16
                                     /\ 16 + zlength bs <= t).
      { exists pb, A, tsz. split; [exact (head_in_pay_arenaA (pb, A, tsz) LA' LEN5)|]. split; [lia| exact TSZ]. }
      assert (FRESH' : forall a, mv_arena c + 16 <= a < mv_arena c + 16 + zlength bs ->
                       ~ (A_DSLC_LO <= a < A_DSLC_HI) /\ ~ in_ablk3 (lib_arenaA LA') a) by (rewrite EA; exact FRESH).
      assert (LRF3 : librep m2 d3 (pws c3) ((pb, A, tsz) :: LA') LBL2).
      { rewrite PWS3. subst d3.
        refine (LR_FILE m2 dk (pws cK) _ LBL2 (Z.to_N slotZ) kind o bs (mv_arena c + 16) LR2 ltac:(lia)
                 ltac:(rewrite DKH; apply nthN_set_nthN_sameA; rewrite Z_nat_NA, KH, DHL by lia; lia) KO ltac:(lia) PBS2 PAYHD _
                 m0 d0 ps0 LA' LBL0 (pb, A, tsz) LR0 (eq_trans ET0 (eq_sym (eq_trans DKT KT))) eq_refl FRESH').
        intros j Hj NEj Hn E. rewrite DKH, nthN_set_nthN_otherA in Hn by exact NEj.
        apply (HW j Hj); [rewrite <- KH; exact Hn|]. rewrite <- PWSK, nthN_set_nthN_otherA by exact NEj. exact E. }
      assert (MC3 : MemInvAc librep hp AI glob_shzA F RNG2 d3 s2 m3 c3).
      { eapply (minv_file_closeHA librep hp AI glob_shzA LR_FRAME GS_FRAME ACI_FILE ACI_BUF F RNG2 dk d3 s2 m2 m3 _ cK c3 ((pb, A, tsz) :: LA') LBL2 errv2 MO2 AOK MU3 WM3 WA3 MI3 STF3 SO3
                  SZ03 SCR3 V3 REL3 WF3 LRF3); subst d3 c3; vmcbn; dvcbnH; reflexivity. }
      unfold hputA_postA.
      exists x1, z5, z6, z7, z10, z11, z12, z13, z14, z15, a6, a7, t3, t4, t5, t6, FR2, fc2, m3, dk, c3.
      split; [reflexivity|]. split; [exact FRM2|]. split; [exact MC3|]. split; [exact FRM3|].
      split.
      { eapply presFA_transA; [eapply presFA_transA|].
        - eapply presF_armA; [exact HP| exact AOK| exact MU| exact WM| exact WA| intros iv []].
        - apply presFA_False_winA. exact PR2.
        - eapply presF_armA; [exact HP2| exact AOK| exact MU3| exact WM3| exact WA3| intros iv []]. }
      split; [rewrite EU; reflexivity|].
      split; [rewrite EU; cbn [snd]; exact KF2|].
      split; [exact DINV2|].
      split; [reflexivity| split; [exact DINV3| intros a Ra IB Wa; apply WM3; apply (WMk a Ra IB); apply WM; exact Wa]].
  Qed.

  (**           (   , proof only): the inflEnd exit of hput_siteA, cut out of its proof after the
      exit's head clear; the statement is the proof state there (Show), the proof the original tactics *)
  Lemma hput_siteA_inflEnd :
      forall (F : actxA),
      forall (RNG : footprint),
      forall (d : DS),
      forall (s : PStateA),
      forall (m : mem),
      forall (c : vmc),
      forall (A : Z),
      forall (LA' LBL : list ablk3),
      forall (errv : word),
      forall (kind : Z),
      forall (o : zobj),
      forall (bs : list Z),
      forall (pb : aptrA),
      forall (tsz : Z),
      forall (ar : list (aptrA * Z)),
      forall (m0 : mem),
      forall (d0 : DS),
      forall (ps0 : list Z),
      forall (LBL0 : list ablk3),
      forall (sp : Z),
      forall (frame : list cell),
      forall (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (AOK : actx_siteA F),
      forall (FP : fpA F RNG),
      forall (V : VAT psegs m (V_A F) c),
      forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
      forall (WF : vm_wf d),
      forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) ((pb, A, tsz) :: LA')),
      forall (SCR : scratch_okA m d ((pb, A, tsz) :: LA')),
      forall (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F ((pb, A, tsz) :: LA') LBL) m),
      forall (LR : librep m d (pws c) ((pb, A, tsz) :: LA') LBL),
      forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
      forall (SO : stdout_file m (psa_so s)),
      forall (PAY : bytes_at psegs m (ac_pay F) (to_bytes (d_prog d))),
      forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
      forall (pbf : aptrA),
      forall (Abf nbf : Z),
      forall (EBF : ac_buf F = (pbf, Abf, nbf)),
      forall (MI : mem_inv psegs m),
      forall (STK : stk psegs m (ac_lo F) (ac_sp F)),
      forall (SZ0 : stk_shz0 psegs m (ac_sp F) 131072),
      forall (SW : stk_shw psegs m (ac_sp F) 131072),
      forall (SHZV : shz0 psegs m (V_A F) A_V_SIZE),
      forall (GLOB : glob_shzA m),
      forall (VHU : vhull_okA RNG m (V_A F)),
      forall (PENm : PenvA.penvA_m m),
      forall (PENr : PenvA.penvA_rng RNG),
      forall (DINV : dinv d),
      forall (PLP : 0 < zlength (d_prog d)),
      forall (FRM : rw_cells psegs m sp frame),
      forall (FSZ : sp + Z.of_nat (cells_size frame) = ac_sp F),
      forall (SP16 : sp mod 16 = 0),
      forall (SPLO : ac_sp F - 131072 + 32768 + 64 <= sp),
      forall (KO : kind_okA kind o bs),
      forall (FB : Forall (λ b : Z, 0 <= b < 256) bs),
      forall (DAR : d_arena d = (pb, tsz) :: ar),
      forall (TSZ : 16 + zlength bs <= tsz),
      forall (PBS : bytes_at psegs m (mv_arena c + 16) (to_bytes bs)),
      forall (HV : ∀ (j : N) (ob : zobj), (j < 16)%N → h_p (nthN j (d_h d) h_empty) = Some ob → lib_payload (Some ob) = true → ¬ mv_arena c <= nthN j (pws c) 0 < mv_arena c + tsz),
      forall (AR4 : (4 ≤ length ar)%nat),
      forall (HW : ∀ j : N, (j < 16)%N → h_p (nthN j (d_h d) h_empty) ≠ None → nthN j (pws c) 0 ≠ mv_arena c + 16),
      forall (LR0 : librep m0 d0 ps0 (tl ((pb, A, tsz) :: LA')) LBL0),
      forall (ET0 : d_t d0 = d_t d),
      forall (RA2 : bv_unsigned x1 mod 2 = 0),
      forall (FRM0 : frm0 fc),
      forall (MO0 : MemInvAo librep hp AI glob_shzA F RNG d s m c ((pb, A, tsz) :: LA') LBL errv),
      forall (A32 : ac_sp F mod 32 = 0),
      forall (ALO : ATOP + 4096 <= ac_lo F),
      forall (ALS : ac_lo F + 131072 <= ac_sp F),
      forall (AAB : ac_sp F + 536 <= ac_ab F),
      forall (AB47 : ac_ab F <= 2 ^ 47),
      forall (FR32 : ac_fr F mod 32 = 0),
      forall (INB : In (pbf, Abf, nbf) (ac_lb F)),
      forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
      forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
      forall (FKA : ∀ b : ABase.ablock, In b (ac_fk F) → ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
      forall (VFK : ∃ c : Z, In {| ABase.ab_kind := ABase.ABFake c; ABase.ab_addr := ac_fr F; ABase.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) ∧ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c),
      forall (UZ2 : In [ABase.AMALLOC_PC; (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U (ac_L F))),
      forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
      forall (RV : amem_rng (V_A F) A_V_SIZE),
      forall (VIM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= V_A F),
      forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
      forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
      forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
      forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
      forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
      forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
      forall (MC : MemInvAc librep hp AI glob_shzA F RNG d s m c),
      forall (WFC : vmc_wf c),
      forall (RVV : amem_rng (V_A F) VSIZE),
      forall (VIM' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= V_A F),
      forall (PLC : 0 < mv_prog_len c),
      forall (VT : V_A F + VSIZE <= ATOP),
      forall (E1 : mv_prog c = ac_pay F),
      forall (E2 : mv_prog_len c = zlength (d_prog d)),
      forall (EA : mv_arena c = A),
      forall (AP : 0 < A),
      forall (TR : 16 <= tsz <= 16 + 65536),
      forall (next : Z),
      forall (HC : rw_cells psegs m A [C8 (wz next); C8 (wz tsz)]),
      forall (CH' : arena_chain psegs m next ar LA'),
      forall (b : Z),
      forall (d1 : DS),
      forall (EU : u8DA d = (b, d1)),
      forall (UB : b = u8_val c (to_bytes (d_prog d))),
      forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (u8_pc c))),
      forall (WF1 : vm_wf d1),
      forall (K1 : AKitDefs.dkeepA d d1),
      forall (DINV1 : dinv d1),
      forall (BR : 0 <= b < 256),
      let slotZ : Z := b mod 16 in
      forall (SLR : 0 <= slotZ < 16),
      forall (KP : d_prog d1 = d_prog d),
      forall (KC : d_cfg d1 = d_cfg d),
      forall (KFE : d_fe d1 = d_fe d),
      forall (KH : d_h d1 = d_h d),
      forall (KT : d_t d1 = d_t d),
      forall (KA : d_arena d1 = d_arena d),
      forall (KB : d_blocks d1 = d_blocks d),
      forall (KS : d_sched32 d1 = d_sched32 d),
      forall (KN : d_alloc_n d1 = d_alloc_n d),
      forall (KOB : d_out_bytes d1 = d_out_bytes d),
      forall (KOW : d_out_written d1 = d_out_written d),
      forall (KDG : d_digest d1 = d_digest d),
      forall (KTE : d_terse d1 = d_terse d),
      forall (KL : d_live d1 = d_live d),
      forall (KB' : d_blocks d1 = d_blocks d),
      forall (kd p0 n0 : Z),
      forall (NTH : nth_error (mv_h c) (Z.to_nat slotZ) = Some (kd, p0, n0)),
      let e0 : handle zobj := nthN (Z.to_N slotZ) (d_h d) h_empty in
      forall (EKD : kd = h_kind e0),
      forall (HPP : hp (h_p e0) p0),
      forall (P0R : 0 <= p0 < 2 ^ 64),
      forall (EN0 : n0 = h_n e0),
      forall (KD : kd = K_DEF ↔ ∃ (z : zstrm) (ds : deflate_state), h_p e0 = Some (ZO_def z ds)),
      forall (KI : kd = K_INF ↔ ∃ (z : zstrm) (st : inflate_state), h_p e0 = Some (ZO_inf z st)),
      forall (K0 : kd = 0 → h_p e0 = None),
      forall (KDR : 0 <= kd <= 64),
      forall (EP0 : p0 = nthN (Z.to_N slotZ) (pws c) 0),
      forall (INHB : In {| ABase.ab_kind := ABase.ABHeap pb; ABase.ab_addr := A; ABase.ab_size := tsz |} (LBa F ((pb, A, tsz) :: LA') LBL)),
      forall (HB0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= A),
      forall (HB1 : 0 <= tsz),
      forall (HB2 : A + tsz <= ATOP),
      forall (ZL : 0 <= zlength bs),
      forall (HK' : 0 <= kind < 2 ^ 31),
      forall (Hp' : zu64 (mv_arena c + 16)),
      forall (Hn' : zu64 (zlength bs)),
      forall (LOA' : ATOP <= ac_lo F),
      forall (LO' : ac_lo F + 4192 <= sp),
      forall (FS0 : 0 <= Z.of_nat (cells_size frame)),
      forall (SP47' : sp <= 2 ^ 47),
      forall (VLOW' : V_A F + VSIZE <= ac_lo F),
      forall (SEPP' : mv_prog c + mv_prog_len c <= ac_lo F),
      forall (SZS' : stk_shz0 psegs m (sp - 64) 4128),
      forall (STlo : stk psegs m (ac_lo F) sp),
      forall (SThi : stk psegs m sp (ac_sp F)),
      forall (FSTK' : ExecF.rng RNG (ac_lo F) (sp - ac_lo F)),
      forall (HL16 : length (mv_h c) = 16%nat),
      forall (DHL : length (d_h d) = 16%nat),
      forall (SPW : ATOP + 4096 <= sp - 4192),
      forall (VL6 : V_A F + 648 <= ac_lo F),
      forall (SHW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= shadow_of (sp - 4192) ∧ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO),
      forall (DW : ∀ X n : Z, X + n <= V_A F + 16 ∨ V_A F + 648 <= X → X + n <= sp - 4192 ∨ sp <= X → X + n <= shadow_of (sp - 4192) ∨ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= X → disjoint_from (A_hputA.hput_ws (V_A F) slotZ sp) X n),
      forall (WA : warmA F (A_hputA.hput_ws (V_A F) slotZ sp) []),
      forall (LEN5 : (5 ≤ length ((pb, A, tsz) :: LA'))%nat),
      forall (INHD : In (pb, A, tsz) (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL)),
      forall (FRESH : ∀ a : Z, A + 16 <= a < A + 16 + zlength bs → ¬ A_DSLC_LO <= a < A_DSLC_HI ∧ ¬ in_ablk3 (lib_arenaA LA') a),
      kd = 4 → A_hputA.hput_kdtor RNG x1 (wz (ac_gp F)) (wz RATP_A) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) c (to_bytes (d_prog d)) kind (mv_arena c + 16) (zlength bs) (ac_lo F) m (λ ms' : machine_state, implMDA RNG ((if kd =? 0 then ret tt else modify (λ d2 : DS, sd_h d2 (set_nthN (Z.to_N slotZ) (d_h d2) h_empty));;; KILLDA kd (h_p e0) (h_n e0)) d1) s (λ (r : unit * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state), implMDA RNG' ((modify (λ d2 : DS, sd_h d2 (set_nthN (Z.to_N slotZ) (d_h d2) {| h_kind := kind; h_p := Some o; h_n := zlength bs |}));;; ret (Z.to_N slotZ)) r.2) s' (λ (r0 : N * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'1 : machine_state), AFpZone.fpk (ac_L F) RNG RNG'0 ∧ hputA_postA librep hp AI glob_shzA F d m ((pb, A, tsz) :: LA') sp frame kind o (zlength bs) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r0 s'0 RNG'0 ms'1) ms'0) ms') A_hclearA.A_INFLATE_END p0.
  Proof.
    intros F RNG d s m c A LA' LBL errv kind o bs pb tsz ar m0 d0 ps0 LBL0 sp frame x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V REL WF CH SCR HP LR AEF SO PAY CFG pbf Abf nbf EBF MI STK SZ0 SW SHZV GLOB VHU PENm PENr DINV PLP FRM FSZ SP16 SPLO KO FB DAR TSZ PBS HV AR4 HW LR0 ET0 RA2 FRM0 MO0 A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK UZ2 UZ1 RV VIM VAB FSTK FV FVS FFR FFRS MC WFC RVV VIM' PLC VT E1 E2 EA AP TR next HC CH' b d1 EU UB REL1 WF1 K1 DINV1 BR slotZ SLR KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE KL KB' kd p0 n0 NTH e0 EKD HPP P0R EN0 KD KI K0 KDR EP0 INHB HB0 HB1 HB2 ZL HK' Hp' Hn' LOA' LO' FS0 SP47' VLOW' SEPP' SZS' STlo SThi FSTK' HL16 DHL SPW VL6 SHW DW WA LEN5 INHD FRESH.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in SHW.
      intros EK m' j8 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HD.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      destruct HD as (V' & MI' & ST' & FRh & PB' & RT' & SZV' & SZP' & SZS'' & MU & WM).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hv1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hslot
        in V', MU |- *.
      rewrite <- UB in V', MU |- *. fold slotZ in V', MU |- *.
      set (cK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat slotZ)))
        in *.
      (* the model: clear the slot, then the destructor *)
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(unfold K_INF in EK; lia)). apply implMDA_modify_bind.
      destruct (proj1 KI EK) as (z & ds & EP).
      change (sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) h_empty)) with (hclr (Z.to_N slotZ) d1).
      unfold z_killD. rewrite EP.
      (* the destructor's pre at m' *)
      assert (FRM' : rw_cells psegs m' sp frame).
      { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. apply DW; [right; lia| right; lia| right; lia]. }
      assert (STF : stk psegs m' (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m' (ac_lo F) (sp + -64) _ ST' FRh ltac:(lia)) as X. cbn [cells_size csize Nat.add] in X.
        replace (sp + -64 + Z.of_nat 64) with sp in X by lia.
        apply (stk_merge psegs m' (ac_lo F) sp (ac_sp F)); [exact X| | lia].
        eapply stk_transport_disjoint; [exact SThi| exact MU| exact WM|]. apply DW; [right; lia| right; lia| right; lia]. }
      assert (SO' : stdout_file m' (psa_so s)).
      { eapply stdout_file_munchA; [exact SO| exact MU| exact WM| |]; apply DW; lia. }
      assert (SZ0' : stk_shz0 psegs m' (ac_sp F) 131072).
      { unfold stk_shz0, shz0, u8ro in SZ0, SZS'' |- *.
        eapply bytes_at_zero_patchA; [exact SZ0| exact SZS''| exact MU|].
        intros x Hx Hn. replace (sp - 64 - 4128) with (sp - 4192) in Hn by lia.
        rewrite (nshz_win4128 sp SP16 ltac:(lia)) in Hn.
        apply (hput_ws_outside_shA (V_A F) slotZ sp x SLR); [| lia| exact SP16| | exact Hn].
        - unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in RVV. lia.
        - apply (stk_shadow_bandA (ac_sp F) x); [lia| lia| exact Hx]. }
      assert (DB : forall bq, In bq ((pb, A, tsz) :: LA') ->
                   disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) (ab3_addr bq) (ab3_size bq)).
      { intros bq Hbq. eapply blk_hput_disjA; [exact HP| exact AOK| | exact SLR| lia| lia].
        apply in_or_app; right; apply in_or_app; left; exact Hbq. }
      assert (SCRK : scratch_okA m' d1 ((pb, A, tsz) :: LA')).
      { eapply scratch_okA_munchA; [exact SCR| exact KT| exact MU| exact WM| | | | | exact DB]; apply DW; lia. }
      assert (RELK : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slotZ) d1) cK).
      { subst cK. apply (vm_rel_hclrHA hp LR_HP_NONE F d1 (set_pc c (u8_pc c)) slotZ REL1 ltac:(lia)). vmcbn. rewrite HL16. lia. }
      assert (PWSK : set_nthN (Z.to_N slotZ) (pws cK) p0 = pws c).
      { subst cK. rewrite pws_set_hA. rewrite <- (pws_set_hA c). apply (pws_hclear_restoreA c slotZ kd p0 n0 NTH). lia. }
      assert (MKc : MemInvKcA librep hp AI glob_shzA F RNG (Z.to_N slotZ) p0 d1 s m' cK ((pb, A, tsz) :: LA') LBL).
      { eapply (minvK_closeHA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d d1 s m m' _ c cK _ LBL errv (Z.to_N slotZ) p0 MO0 AOK MU WM WA MI' STF SO' SZ0' SCRK V'
                  RELK WF1); first [subst cK; vmcbn; reflexivity| exact PWSK| assumption]. }
      (* the destructor *)
      pose proof (AM_KILL_INF F d1 (Z.to_N slotZ) z ds p0 ltac:(rewrite KH; exact EP)) as KSt. unfold kill_stmtA in KSt.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (KSt RNG s); [exact AOK| exact FP| exact MKc| exact DINV1| | | reflexivity| reflexivity| | reflexivity| exact FRM0].
        - unfold ARM_STACK_A, KILL_STACK_A. rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by lia. clear - SP16. Z.div_mod_to_equations. lia.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.A_HPUT_RET. rewrite unsigned_lit by lia. reflexivity. }
      cbv beta. intros [[] dk] s2 RNG2 ms2 [FPLE PO]. unfold kill_postA in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & -> & FRM2 & MC2
                      & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
      rewrite unsigned_lit in STK2 by lia.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.A_HPUT_RET.
      rewrite (ret_pc_even (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_hput + 0x50))) by lia.   (* r2 AU: A_HPUT_RET = dsl_hput + 0x50 (retarget REVIEW: an address) *)
      fold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.A_HPUT_RET.
      (* after the destructor: the invariant opened at m2, the frames restored, the D-state's shape *)
      pose proof MC2 as MC2'. apply MemInvAc_iff in MC2' as (LA2 & LBL2 & errv2 & MO2).
      pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & SPC2
                         & MI2 & ST2 & AUX2 & RTC2 & SZ02 & SW2 & SHZV2 & GLOB2 & VHU2 & PEN2).
      fold (LBa F LA2 LBL2) in HP2.
      destruct (stk_split psegs m2 (ac_lo F) (sp + -64) (ac_sp F) ST2 ltac:(lia)) as [ST2lo ST2hi].
      assert (FRh2 : rw_cells psegs m2 (sp + -64) [CB 8 j8; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
      { eapply (rw_cells_restoreA m' m2); [exact FRh| intros a Ha; apply STK2; cbn [cells_size csize Nat.add] in Ha; lia|].
        cbn [cells_size csize Nat.add]. destruct (stk_split psegs m2 (sp + -64) (sp + -64 + Z.of_nat 64) (ac_sp F) ST2hi ltac:(lia))
          as [X _]. exact X. }
      assert (FRM2' : rw_cells psegs m2 sp frame).
      { eapply (rw_cells_restoreA m' m2); [exact FRM'| intros a Ha; apply STK2; lia| rewrite FSZ].
        destruct (stk_split psegs m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(lia)) as [_ X]. exact X. }
      pose proof (kf_eq _ _ KF2) as EDK.
      assert (DKH : d_h dk = set_nthN (Z.to_N slotZ) (d_h d1) h_empty) by (rewrite EDK; unfold hclr; destruct d1; reflexivity).
      assert (DKA : d_arena dk = d_arena d1 /\ d_t dk = d_t d1 /\ d_prog dk = d_prog d1 /\ d_cfg dk = d_cfg d1
                    /\ d_sched32 dk = d_sched32 d1 /\ d_alloc_n dk = d_alloc_n d1).
      { rewrite EDK. unfold hclr. destruct d1; cbn; repeat split; reflexivity. }
      destruct DKA as (DKA & DKT & DKP & DKC & DKS & DKN).
      assert (PLPK : 0 < zlength (d_prog dk)) by (rewrite DKP, KP; exact PLP).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG2 dk s2 m2 cK AOK MC2 PLPK)
        as (WFCK & PREK & _ & _ & SZVK & _ & RVK & _ & _ & _).
      (* the route X fact: the destructor kept the arena list (it writes only its victim's z_stream, inside a library
         arena block; the chain lives in the blocks' headers) *)
      destruct (LR_ZSTRM m d (pws c) _ LBL (Z.to_N slotZ) _ LR ltac:(lia) EP eq_refl) as (pvz & Avz & tvz & Hvz & Vz1 & Vz2).
      rewrite <- EP0 in Vz1, Vz2.
      assert (INvz : In (pvz, Avz, tvz) (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.In_lib_arenaA; exact Hvz).
      assert (HDR : forall bq a, In bq ((pb, A, tsz) :: LA') -> 16 <= ab3_size bq -> ab3_addr bq <= a < ab3_addr bq + 16 ->
                    m2 (Mem.wa a) = m (Mem.wa a)).
      { intros bq a Hbq Hsz Ra.
        assert (INq : In bq (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hbq).
        transitivity (m' (Mem.wa a)).
        - apply PA2; [exists bq; split; [exact Hbq| lia]|]. intros Rv.
          destruct (ablk3_eq_dec bq (pvz, Avz, tvz)) as [->|NEb]; [unfold ab3_addr in Ra; cbn in Ra; lia|].
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
          assert (NEab : to_ablock bq <> to_ablock (pvz, Avz, tvz)).
          { intros Eq. apply NEb. destruct bq as [[pq Aq] nq]. unfold to_ablock in Eq. injection Eq as E1q E2q E3q. subst. reflexivity. }
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                        (In_LBa_l _ _ _ _ INq) (In_LBa_l _ _ _ _ INvz) NEab) as DJ.
          destruct bq as [[pq Aq] nq]. unfold ab3_addr, ab3_size in *. cbn in DJ, Ra, Hsz. lia.
        - apply MU. rewrite Mem.wa_unsigned by (pose proof (blkA_range AI _ _ _ F _ LBL m bq HP INq) as (R1 & R2 & R3);
                                                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
                                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1; lia).
          eapply disjoint_outside; [eapply (blk_hput_disjA AI F RNG s _ LBL m bq slotZ sp HP AOK INq SLR); lia|]. lia. }
      assert (ELAK : LA2 = (pb, A, tsz) :: LA').
      { symmetry. apply (arena_chain_uniqHA m2 (mv_arena cK) (d_arena dk)); [| exact CH2].
        rewrite DKA, KA. subst cK. vmcbn. apply (arena_chain_hdr_keepHA m m2); [exact HDR| exact CH]. }
      subst LA2.
      (* the payload survived the slot clear and the destructor *)
      assert (PBS2 : bytes_at psegs m2 (mv_arena c + 16) (to_bytes bs)).
      { assert (PBS1 : bytes_at psegs m' (mv_arena c + 16) (to_bytes bs)).
        { eapply bytes_at_transport; [exact PBS| exact MU|]. unfold to_bytes; rewrite length_map.
          eapply disjoint_from_subA; [apply (blk_hput_disjA AI F RNG s _ LBL m (pb, A, tsz) slotZ sp HP AOK INHD SLR); lia| | |];
            unfold ab3_addr, ab3_size; cbn [fst snd]; unfold zlength in *; lia. }
        destruct PBS1 as (Q0 & Q1' & QB). split; [exact Q0|]. split; [exact Q1'|]. intros i Hi. rewrite <- (QB i Hi). unfold mrd.
        unfold to_bytes in Hi; rewrite length_map in Hi.
        assert (EQa : m2 (Mem.wa (mv_arena c + 16 + Z.of_nat i)) = m' (Mem.wa (mv_arena c + 16 + Z.of_nat i))).
        { apply PA2.
          - exists (pb, A, tsz). split; [left; reflexivity| unfold ab3_addr, ab3_size; cbn [fst snd]; unfold zlength in *; lia].
          - pose proof (HV (Z.to_N slotZ) (ZO_inf z ds) ltac:(lia) ltac:(fold e0; exact EP) eq_refl) as NIN. rewrite <- EP0 in NIN.
            intros Rv. destruct (ablk3_eq_dec (pvz, Avz, tvz) (pb, A, tsz)) as [Ehd|NEb].
            + injection Ehd as E1' E2' E3'. subst pvz Avz tvz. apply NIN. lia.
            + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
              assert (NEab : to_ablock (pvz, Avz, tvz) <> to_ablock (pb, A, tsz)).
              { intros Eq. apply NEb. unfold to_ablock in Eq. injection Eq as E1q E2q E3q. subst. reflexivity. }
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                            (In_LBa_l _ _ _ _ INvz) (In_LBa_l _ _ _ _ INHD) NEab) as DJ.
              cbn in DJ. unfold zlength in *. lia. }
        rewrite EQa. reflexivity. }
      (* the tail of dsl_hput: the slot store, the frame down, the return *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputAW.dsl_hput_tailA RNG2 sp (V_A F) cK slotZ kind (mv_arena c + 16)
                  (zlength bs) (ac_lo F) m2 FR2 fc2 j8 x1 x8 x9 x18 x19 x20 x21 (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5
                  a6 a7 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6);
          [exact V2| exact WFCK| | exact RVK| exact MI2| exact SLR| exact HK'| exact Hp'| exact Hn'| exact ST2lo| exact LOA'| lia
          | exact VLOW'| exact FRh2| exact SZVK| | | ].
        - pose proof PREK as (_ & ALK & _). exact ALK.
        - (*         (the release path): the destructor's post is fpk; the stack and V are zone-apart *)
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FSTK'|].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.stack_zapart; [exact AOK| lia].
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FV|].
          exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.V_zapart AI F _ _ _ _ AOK HP2)).
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FPLE| exact FVS|].
          exact (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.V_zapart AI F _ _ _ _ AOK HP2))). }
      intros ms3 PT. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_tail_postA in PT.
      destruct PT as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & ST3).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      apply implMDA_modify_bind. apply implMDA_retD'. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      split; [exact FPLE|].
      (* the filed state at m3 *)
      set (c3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h cK (hput_list (mv_h cK) (Z.to_nat slotZ) (kind, mv_arena c + 16, zlength bs))) in *.
      set (d3 := sd_h dk (set_nthN (Z.to_N slotZ) (d_h dk) {| h_kind := kind; h_p := Some o; h_n := zlength bs |})).
      assert (HLK : length (mv_h cK) = 16%nat)
        by (subst cK; vmcbn; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_list_length; [exact HL16| lia]).
      assert (PWS3 : pws c3 = set_nthN (Z.to_N slotZ) (pws cK) (mv_arena c + 16)).
      { subst c3. rewrite pws_set_hA, hput_list_set_nthA by (rewrite HLK; lia).
        rewrite map_set_nthA, set_nthN_set_nth, Z_nat_NA by lia. reflexivity. }
      assert (D3 : forall X n, (X + n <= V_A F + 16 \/ V_A F + 648 <= X) -> (X + n <= sp - 64 \/ sp <= X) ->
                   disjoint_from [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] X n).
      { intros X n H1 H2. cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
      assert (WA3 : warmA F [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] []).
      { apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
      assert (FRM3 : rw_cells psegs m3 sp frame).
      { eapply rw_cells_transport; [exact FRM2'| exact MU3| exact WM3|]. apply D3; [right; lia| right; lia]. }
      assert (STF3 : stk psegs m3 (ac_lo F) (ac_sp F)).
      { apply (stk_merge psegs m3 (ac_lo F) sp (ac_sp F)); [exact ST3| | lia].
        destruct (stk_split psegs m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(lia)) as [_ X].
        eapply stk_transport_disjoint; [exact X| exact MU3| exact WM3|]. apply D3; [right; lia| right; lia]. }
      assert (SO3 : stdout_file m3 (psa_so s2)).
      { eapply stdout_file_munchA; [exact SO2| exact MU3| exact WM3| |]; apply D3; lia. }
      assert (SZ03 : stk_shz0 psegs m3 (ac_sp F) 131072).
      { pose proof (stk_shadow_rangeA (ac_sp F) ltac:(lia) ltac:(lia)) as (SR1 & SR2).
        unfold stk_shz0, shz0, u8ro in SZ02 |- *. eapply bytes_at_transport; [exact SZ02| exact MU3|]. rewrite repeat_length.
        apply D3; [unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in RVV; lia| left; lia]. }
      assert (SCR3 : scratch_okA m3 d3 ((pb, A, tsz) :: LA')).
      { eapply scratch_okA_munchA; [exact SCR2| subst d3; dvcbnH; reflexivity| exact MU3| exact WM3| | | | |].
        1-4: apply D3; lia.
        intros bq Hbq. assert (INq : In bq (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL2))
          by (apply in_or_app; right; apply in_or_app; left; exact Hbq).
        pose proof (blkA_range AI _ _ _ F _ LBL2 m2 bq HP2 INq) as (R1 & R2 & R3).
        assert (VB : ab3_addr bq + ab3_size bq <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr bq)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.V_apart_blk; eassumption).
        apply D3; [unfold A_V_SIZE in VB; lia| left; lia]. }
      assert (DHLK : length (d_h dk) = 16%nat) by (rewrite DKH, length_set_nthN, KH; exact DHL).
      assert (DINV3 : dinv d3).
      { subst d3. apply dinv_set_hA; [exact DINV2| | | |]; rewrite ?set_nthN_set_nth.
        - rewrite length_set_nth. exact DHLK.
        - apply Forall_set_nthA; [exact (vw_h _ (di_wf _ DINV2))|]. cbn.
          destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF, zlength in *; lia.
        - apply Forall_set_nthA; [exact (di_h0 _ DINV2)|]. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; intros; lia.
        - apply Forall_set_nthA; [exact (di_bytes _ DINV2)|]. intros bs' [Eb|Eb]; cbn in Eb;
            destruct KO as [[_ ->]|[_ ->]]; inversion Eb; subst; exact FB. }
      assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3).
      { subst d3 c3. pose proof REL2 as RR. unfold vm_rel in RR |- *. dvcbnH_in RR. dvcbnH. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite hput_list_set_nthA, set_nthN_set_nth, Z_nat_NA by (rewrite ?HLK; lia).
        apply hs_rel_putA; [assumption| rewrite HLK; lia|]. unfold h_rel. cbn. repeat split; try lia. apply LR_HP_SOME. lia. }
      assert (WF3 : vm_wf d3) by exact (di_wf _ DINV3).
      assert (PAYHD : exists p A' t, In (p, A', t) (pay_arenaA ((pb, A, tsz) :: LA')) /\ mv_arena c + 16 = A' + 16
                                     /\ 16 + zlength bs <= t).
      { exists pb, A, tsz. split; [exact (head_in_pay_arenaA (pb, A, tsz) LA' LEN5)|]. split; [lia| exact TSZ]. }
      assert (FRESH' : forall a, mv_arena c + 16 <= a < mv_arena c + 16 + zlength bs ->
                       ~ (A_DSLC_LO <= a < A_DSLC_HI) /\ ~ in_ablk3 (lib_arenaA LA') a) by (rewrite EA; exact FRESH).
      assert (LRF3 : librep m2 d3 (pws c3) ((pb, A, tsz) :: LA') LBL2).
      { rewrite PWS3. subst d3.
        refine (LR_FILE m2 dk (pws cK) _ LBL2 (Z.to_N slotZ) kind o bs (mv_arena c + 16) LR2 ltac:(lia)
                 ltac:(rewrite DKH; apply nthN_set_nthN_sameA; rewrite Z_nat_NA, KH, DHL by lia; lia) KO ltac:(lia) PBS2 PAYHD _
                 m0 d0 ps0 LA' LBL0 (pb, A, tsz) LR0 (eq_trans ET0 (eq_sym (eq_trans DKT KT))) eq_refl FRESH').
        intros j Hj NEj Hn E. rewrite DKH, nthN_set_nthN_otherA in Hn by exact NEj.
        apply (HW j Hj); [rewrite <- KH; exact Hn|]. rewrite <- PWSK, nthN_set_nthN_otherA by exact NEj. exact E. }
      assert (MC3 : MemInvAc librep hp AI glob_shzA F RNG2 d3 s2 m3 c3).
      { eapply (minv_file_closeHA librep hp AI glob_shzA LR_FRAME GS_FRAME ACI_FILE ACI_BUF F RNG2 dk d3 s2 m2 m3 _ cK c3 ((pb, A, tsz) :: LA') LBL2 errv2 MO2 AOK MU3 WM3 WA3 MI3 STF3 SO3
                  SZ03 SCR3 V3 REL3 WF3 LRF3); subst d3 c3; vmcbn; dvcbnH; reflexivity. }
      unfold hputA_postA.
      exists x1, z5, z6, z7, z10, z11, z12, z13, z14, z15, a6, a7, t3, t4, t5, t6, FR2, fc2, m3, dk, c3.
      split; [reflexivity|]. split; [exact FRM2|]. split; [exact MC3|]. split; [exact FRM3|].
      split.
      { eapply presFA_transA; [eapply presFA_transA|].
        - eapply presF_armA; [exact HP| exact AOK| exact MU| exact WM| exact WA| intros iv []].
        - apply presFA_False_winA. exact PR2.
        - eapply presF_armA; [exact HP2| exact AOK| exact MU3| exact WM3| exact WA3| intros iv []]. }
      split; [rewrite EU; reflexivity|].
      split; [rewrite EU; cbn [snd]; exact KF2|].
      split; [exact DINV2|].
      split; [reflexivity| split; [exact DINV3| intros a Ra IB Wa; apply WM3; apply (WMk a Ra IB); apply WM; exact Wa]].
  Qed.

  Lemma hput_siteA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.hput_siteA_stmt librep hp AI glob_shzA zkill_def zkill_inf.
  Proof.
    unfold hput_siteA_stmt.
    intros F RNG d s m c LA LBL errv kind o bs pb tsz ar m0 d0 ps0 LBL0 sp frame
           x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DINV PLP FRM FSZ SP16 SPLO KO FB DAR TSZ PBS HV AR4 HW LR0 ET0 RA2 FRM0.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & (PENm & PENr)).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK &UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d s m c) by (apply MemInvAc_iff; exists LA, LBL, errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c AOK MC PLP)
      as (WFC & PRE & PB0 & SHB0 & SZV & SZP & RVV & RP & VIM' & PLC).
    unfold ARM_STACK_A, KILL_STACK_A in *.
    (* V lies in target_run's fake frame, below ATOP *)
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    (* the payload lies in the input buffer's block, below ATOP *)
    pose proof (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    (* the chain's head block holds the bytes *)
    pose proof CH as CH0. rewrite DAR in CH0. destruct LA as [|[[pb' A] tsz'] LA']; [cbn in CH0; contradiction|].
    cbn [arena_chain] in CH0. destruct CH0 as (Epb & Etsz & EA & AP & TR & next & HC & CH'). subst pb' tsz'.
    (* the model: the slot *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput. change (DSL_HANDLES DslZlib.Lz) with 16%N.
    apply (implMDA_run_bind RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 16) (choiceDA 16)); [intros s0; apply dsl_choice_runA|].
    pose proof (u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB & REL1 & WF1 & K1).
    pose proof (dinv_u8DA d DINV) as DINV1.
    destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd] in UB, REL1, WF1, K1, DINV1.
    unfold choiceDA. rewrite EU. cbn [fst snd N.eqb].
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- UB in BR.
    set (slotZ := b mod 16). pose proof (Z.mod_pos_bound b 16 ltac:(lia)) as SLR. fold slotZ in SLR.
    replace (Z.to_N b mod 16)%N with (Z.to_N slotZ) by (subst slotZ; rewrite Z2N.inj_mod by lia; reflexivity).
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE & KL & KB').
    destruct (slot_factsHA librep hp LR_KINDS F d c m (pws c) ((pb, A, tsz) :: LA') LBL slotZ REL WF LR SLR)
      as (kd & p0 & n0 & NTH & EKD & HPP & P0R & EN0 & KD & KI & K0 & KDR & EP0).
    set (e0 := nthN (Z.to_N slotZ) (d_h d) h_empty) in *.
    (* the model: dsl_hclear's read of the slot *)
    apply implMDA_bindD_cps. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at.
    apply (implMDA_run_bind RNG _ (fun d2 => (nthN (Z.to_N slotZ) (d_h d2) h_empty, d2))); [intros s0; reflexivity|].
    cbn [fst snd]. rewrite KH. fold e0. rewrite <- EKD.
    (* the machine's premises *)
    assert (INHB : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) A tsz)
                      (LBa F ((pb, A, tsz) :: LA') LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (pb, A, tsz). split; [reflexivity|].
      apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
    fold (LBa F ((pb, A, tsz) :: LA') LBL) in HP.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INHB) as (HB0 & HB1 & HB2).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in HB0, HB1, HB2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HB0.
    assert (ZL : 0 <= zlength bs) by (unfold zlength; lia).
    assert (HK' : 0 <= kind < 2 ^ 31) by (destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; lia).
    change (kind_okA kind o bs) in KO.
    assert (Hp' : zu64 (mv_arena c + 16)) by (unfold zu64; lia).
    assert (Hn' : zu64 (zlength bs)) by (unfold zu64; lia).
    assert (LOA' : ATOP <= ac_lo F) by lia.
    assert (LO' : ac_lo F + 4192 <= sp) by lia.
    assert (FS0 : 0 <= Z.of_nat (cells_size frame)) by lia.
    assert (SP47' : sp <= 2 ^ 47) by lia.
    assert (VLOW' : V_A F + VSIZE <= ac_lo F) by lia.
    assert (SEPP' : mv_prog c + mv_prog_len c <= ac_lo F) by (rewrite E1, E2; lia).
    assert (SZS' : stk_shz0 psegs m (sp - 64) 4128).
    { unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia. }
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STlo SThi].
    assert (NTH' : nth_error (mv_h c) (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hslot c (to_bytes (d_prog d))))
                   = Some (kd, p0, n0)) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hslot; rewrite <- UB; exact NTH).
    assert (FSTK' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    destruct (ac_buf F) as [[pbf Abf] nbf] eqn:EBF.
    unfold ab3_addr, ab3_size in IB1, IB2, IB3, BK, BS, BT. cbn [fst snd] in IB1, IB2, IB3, BK, BS, BT.
    assert (INBF : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pbf) Abf nbf)
                      (LBa F ((pb, A, tsz) :: LA') LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (pbf, Abf, nbf). split; [reflexivity|].
      apply in_or_app. left. exact INB. }
    destruct (blk_rng_subA AI _ _ _ _ _ pbf Abf nbf (mv_prog c) (mv_prog_len c) HP INBF ltac:(rewrite E1; unfold zlength in *; lia)
                ltac:(rewrite E1, E2; unfold zlength in *; lia) PLC) as [FP' FPS'].
    (* facts every exit uses *)
    pose proof (wf_h_len c WFC) as HL16. unfold NHANDLES in HL16.
    pose proof (vw_h_len _ WF) as DHL.
    assert (SPW : ATOP + 4096 <= sp - 4192) by lia.
    assert (VL6 : V_A F + 648 <= ac_lo F) by (unfold VSIZE in VLOW'; lia).
    assert (SHW : SHB <= shadow_of (sp - 4192)
                  /\ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= HIGHMEM_LO).
    { rewrite shadow_of_div, nshz_val by lia. unfold SHB, HIGHMEM_LO. Z.div_mod_to_equations. lia. }
    unfold SHB, HIGHMEM_LO in SHW.   (* r2 AU (addr-audit): the layout constants by name, the same term in SHW *)
    assert (DW : forall X n, (X + n <= V_A F + 16 \/ V_A F + 648 <= X) -> (X + n <= sp - 4192 \/ sp <= X) ->
                 (X + n <= shadow_of (sp - 4192) \/ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= X) ->
                 disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) X n)
      by (intros; apply hput_ws_disjA; auto).
    assert (WA : warmA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) []).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_ws.
      apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply warmA_cons_stk; [lia| lia|].
      apply warmA_cons_stksh; [| | apply warmA_nil].
      - rewrite !shadow_of_div. apply Z.add_le_mono_r. apply Z.div_le_mono; lia.
      - rewrite !shadow_of_div, nshz_val by lia. Z.div_mod_to_equations. lia. }
    assert (LEN5 : (5 <= length ((pb, A, tsz) :: LA'))%nat).
    { pose proof CH as CHL. apply arena_chain_length in CHL. rewrite CHL, DAR. cbn [length]. lia. }
    assert (INHD : In (pb, A, tsz) (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    (* the head's payload is fresh: apart from dsl.c's statics and from the older library arena *)
    assert (FRESH : forall a, A + 16 <= a < A + 16 + zlength bs ->
              ~ (A_DSLC_LO <= a < A_DSLC_HI) /\ ~ in_ablk3 (lib_arenaA LA') a).
    { intros a Ha. split; [unfold A_DSLC_LO, A_DSLC_HI; lia|]. intros (bq & Hbq & Rbq).
      assert (INq : In bq (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; right; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.In_lib_arenaA; exact Hbq).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
      assert (NEq : to_ablock (pb, A, tsz) <> to_ablock bq).
      { assert (EQL : LBa F ((pb, A, tsz) :: LA') LBL
                      = map to_ablock (ac_lb F) ++ to_ablock (pb, A, tsz) :: (map to_ablock (LA' ++ LBL) ++ ac_fk F)).
        { unfold LBa. rewrite map_app. cbn [app map]. rewrite <- app_assoc. reflexivity. }
        rewrite EQL in ND. apply NoDup_remove_2 in ND.
        intros Eq. apply ND. apply in_or_app. right. rewrite Eq. apply in_or_app. left. apply in_map.
        apply in_or_app. left. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.In_lib_arenaA. exact Hbq. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ INHD) (In_LBa_l _ _ _ _ INq) NEq) as DJ.
      destruct bq as [[pq Aq] nq]. unfold ab3_addr, ab3_size in Rbq. cbn in Rbq, DJ. unfold zlength in *. lia. }
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputAW.dsl_hput_segA MSETF RNG x1 (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc sp (V_A F) c (to_bytes (d_prog d))
              kind (mv_arena c + 16) (zlength bs) (ac_lo F) m PRE HK' Hp' Hn' LOA' LO' SP16 SP47' VLOW' SEPP' PLC RTC SZV SZP
              VHU SZS' RVV RP VIM' _ kd p0 n0 V PB0 MI STlo NTH' FSTK' FIMG FV FVS FP' FPS').
    - (* ===== no destructor: the slot was empty, or held bytes ===== *)
      (* lia sees every arithmetic hypothesis: drop the ones the machine step consumed *)
      clear FSTK FSTKS FIMG FIMGS FAKR FV FVS FP' FPS' FSTK' NTH NTH' PB0 PRE SHB0 SZV SZP RP E3 E4 E5 Erest BK BS BT
            ERR SPC AUX RTC IB1 IB2 IB3 INBF.
      intros NK3 NK4 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      destruct HM as (V' & MI' & ST' & PB' & RT' & SZV' & SZP' & SZS'' & MU & WM).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hvmc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hv1,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hslot in V', MU.
      rewrite <- UB in V', MU. fold slotZ in V', MU.
      set (c' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (hput_list (mv_h c) (Z.to_nat slotZ) (kind, mv_arena c + 16, zlength bs))) in *.
      assert (PWS' : pws c' = set_nthN (Z.to_N slotZ) (pws c) (mv_arena c + 16)).
      { subst c'. rewrite pws_set_hA, hput_list_set_nthA by (rewrite HL16; lia).
        rewrite map_set_nthA, set_nthN_set_nth, Z_nat_NA by lia. reflexivity. }
      (* the frames, the stack and the image cells at m' *)
      assert (FRM' : rw_cells psegs m' sp frame).
      { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. apply DW; [right; lia| right; lia| right; lia]. }
      assert (STF : stk psegs m' (ac_lo F) (ac_sp F)).
      { apply (stk_merge psegs m' (ac_lo F) sp (ac_sp F)); [exact ST'| | lia].
        eapply stk_transport_disjoint; [exact SThi| exact MU| exact WM|]. apply DW; [right; lia| right; lia| right; lia]. }
      assert (SO' : stdout_file m' (psa_so s)).
      { eapply stdout_file_munchA; [exact SO| exact MU| exact WM| |]; apply DW; lia. }
      assert (SZ0' : stk_shz0 psegs m' (ac_sp F) 131072).
      { unfold stk_shz0, shz0, u8ro in SZ0, SZS'' |- *.
        eapply bytes_at_zero_patchA; [exact SZ0| exact SZS''| exact MU|].
        intros x Hx Hn. replace (sp - 64 - 4128) with (sp - 4192) in Hn by lia.
        rewrite (nshz_win4128 sp SP16 ltac:(lia)) in Hn.
        apply (hput_ws_outside_shA (V_A F) slotZ sp x SLR); [| lia| exact SP16| | exact Hn].
        - unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in RVV. lia.
        - apply (stk_shadow_bandA (ac_sp F) x); [lia| lia| exact Hx]. }
      assert (DB : forall bq, In bq ((pb, A, tsz) :: LA') ->
                   disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) (ab3_addr bq) (ab3_size bq)).
      { intros bq Hbq. eapply blk_hput_disjA; [exact HP| exact AOK| | exact SLR| lia| lia].
        apply in_or_app; right; apply in_or_app; left; exact Hbq. }
      (* the filed D-state *)
      set (enew := hput_eA kind o (zlength bs)).
      set (d' := sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) enew)).
      assert (DINV' : dinv d').
      { subst d'. apply dinv_set_hA; [exact DINV1| | | |]; rewrite ?set_nthN_set_nth.
        - rewrite length_set_nth, KH. exact DHL.
        - apply Forall_set_nthA; [rewrite KH; exact (vw_h _ WF)|]. subst enew. cbn.
          destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF, zlength in *; lia.
        - apply Forall_set_nthA; [rewrite KH; exact (di_h0 _ DINV)|]. subst enew. cbn.
          destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; intros; lia.
        - apply Forall_set_nthA; [rewrite KH; exact (di_bytes _ DINV)|]. subst enew. intros bs' [Eb|Eb]; cbn in Eb;
            destruct KO as [[_ ->]|[_ ->]]; inversion Eb; subst; exact FB. }
      assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d' c').
      { subst d' c'. pose proof REL1 as RR. unfold vm_rel in RR |- *. dvcbnH_in RR. dvcbnH. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite hput_list_set_nthA, set_nthN_set_nth, Z_nat_NA, KH by (rewrite ?HL16; lia).
        apply hs_rel_putA; [rewrite <- KH; assumption| rewrite HL16; lia|]. subst enew. unfold h_rel, hput_eA. cbn.
        repeat split; try lia. apply LR_HP_SOME. lia. }
      assert (WF' : vm_wf d') by exact (di_wf _ DINV').
      assert (LR1 : librep m d1 (pws c) ((pb, A, tsz) :: LA') LBL) by (apply (LR_VM m d d1 (pws c) _ LBL LR KH KT KB KA)).
      assert (PAYHD : exists p A' t, In (p, A', t) (pay_arenaA ((pb, A, tsz) :: LA')) /\ mv_arena c + 16 = A' + 16
                                     /\ 16 + zlength bs <= t).
      { exists pb, A, tsz. split; [exact (head_in_pay_arenaA (pb, A, tsz) LA' LEN5)|]. split; [lia| exact TSZ]. }
      assert (FRESH' : forall a, mv_arena c + 16 <= a < mv_arena c + 16 + zlength bs ->
                       ~ (A_DSLC_LO <= a < A_DSLC_HI) /\ ~ in_ablk3 (lib_arenaA LA') a) by (rewrite EA; exact FRESH).
      assert (LRF : librep m d' (pws c') ((pb, A, tsz) :: LA') LBL).
      { rewrite PWS'. subst d' enew.
        destruct (Z.eq_dec kd 0) as [KZ|KNZ].
        - (* empty slot: file directly *)
          assert (E0 : nthN (Z.to_N slotZ) (d_h d1) h_empty = h_empty).
          { rewrite KH. fold e0. pose proof (proj1 (Forall_forall _ _) (di_h0 _ DINV) e0) as X. apply X; [| rewrite <- EKD; exact KZ].
            subst e0. rewrite nthN_nth. apply nth_In. rewrite DHL. lia. }
          refine (LR_FILE m d1 (pws c) _ LBL (Z.to_N slotZ) kind o bs (mv_arena c + 16) LR1 ltac:(lia) E0 KO ltac:(lia) PBS PAYHD _
                    m0 d0 ps0 LA' LBL0 (pb, A, tsz) LR0 (eq_trans ET0 (eq_sym KT)) eq_refl FRESH').
          intros j Hj _ Hn. apply (HW j Hj). rewrite <- KH. exact Hn.
        - (* bytes in the slot: clear, then file *)
          assert (NLP : lib_payload (h_p (nthN (Z.to_N slotZ) (d_h d1) h_empty)) = false).
          { rewrite KH. fold e0. destruct (h_p e0) as [[bs'|bs'|z ds|z st0]|] eqn:EPe; try reflexivity; exfalso.
            - apply NK3. apply (proj2 KD). exists z, ds. reflexivity.
            - apply NK4. apply (proj2 KI). exists z, st0. reflexivity. }
          pose proof (LR_CLEAR m d1 (pws c) _ LBL (Z.to_N slotZ) LR1 NLP) as LR2.
          pose proof (LR_FILE m (hclr (Z.to_N slotZ) d1) (set_nthN (Z.to_N slotZ) (pws c) 0) _ LBL (Z.to_N slotZ) kind o bs
                        (mv_arena c + 16) LR2 ltac:(lia)
                        ltac:(unfold hclr; rewrite d_h_sd_hA; apply nthN_set_nthN_sameA; rewrite Z_nat_NA, KH, DHL by lia; lia)
                        KO ltac:(lia) PBS PAYHD
                        ltac:(intros j Hj NEj Hn; unfold hclr in Hn; rewrite d_h_sd_hA, nthN_set_nthN_otherA in Hn by exact NEj;
                              rewrite nthN_set_nthN_otherA by exact NEj; apply (HW j Hj); rewrite <- KH; exact Hn)
                        m0 d0 ps0 LA' LBL0 (pb, A, tsz) LR0 (eq_trans ET0 (eq_sym KT)) eq_refl FRESH') as LR3.
          unfold hclr in LR3. rewrite d_h_sd_hA, sd_h_sd_hA, !set_nthN_twiceA in LR3. exact LR3. }
      assert (SCR' : scratch_okA m' d' ((pb, A, tsz) :: LA')).
      { eapply scratch_okA_munchA; [exact SCR| subst d'; dvcbnH; exact KT| exact MU| exact WM| | | | | exact DB];
          apply DW; lia. }
      assert (MC' : MemInvAc librep hp AI glob_shzA F RNG d' s m' c').
      { eapply (minv_file_closeHA librep hp AI glob_shzA LR_FRAME GS_FRAME ACI_FILE ACI_BUF F RNG d d' s m m' _ c c' ((pb, A, tsz) :: LA') LBL errv MO0 AOK MU WM WA MI' STF SO' SZ0' SCR' V'
                  REL' WF' LRF); subst d' c'; vmcbn; dvcbnH; try reflexivity; assumption. }
      (* the model's tail: the slot store and the return, from either D-state the destructor-free path leaves *)
      assert (TAIL : forall dm : DS, dm = d1 \/ dm = hclr (Z.to_N slotZ) d1 ->
        implMDA RNG (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify (fun d2 : DS => sd_h d2 (set_nthN (Z.to_N slotZ) (d_h d2)
                                {| h_kind := kind; h_p := Some o; h_n := zlength bs |})))
                           (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (Z.to_N slotZ)) dm) s
          (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
             /\ hputA_postA librep hp AI glob_shzA F d m ((pb, A, tsz) :: LA') sp frame kind o (zlength bs) x1 x8 x9 x18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
          (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23
                   x24 x25 x26 x27 y28 y29 y30 y31) FR (ret_pc x1) fc None m' (seg_rom psegs))).
      { intros dm Hdm. apply implMDA_modify_bind. apply implMDA_retD'. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl|].
        unfold hputA_postA.
        exists x1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, m', (hclr (Z.to_N slotZ) d1), c'.
        assert (ED : sd_h dm (set_nthN (Z.to_N slotZ) (d_h dm) {| h_kind := kind; h_p := Some o; h_n := zlength bs |}) = d').
        { subst d' enew. unfold hput_eA. destruct Hdm as [-> | ->]; [reflexivity|]. unfold hclr.
          rewrite d_h_sd_hA, sd_h_sd_hA, set_nthN_twiceA. reflexivity. }
        rewrite ED.
        split; [reflexivity|]. split; [exact FRM0|]. split; [exact MC'|]. split; [exact FRM'|].
        split; [eapply presF_armA; [exact HP| exact AOK| exact MU| exact WM| exact WA| intros iv []]|].
        split; [rewrite EU; reflexivity|].
        split; [rewrite EU; cbn [snd]; apply kill_frame_reflA|].
        split; [apply dinv_clear_slotA; exact DINV1|].
        split; [| split; [exact DINV'| intros a _ _ Wa; apply WM; exact Wa]].
        subst d' enew. unfold hclr, hput_eA. rewrite d_h_sd_hA, sd_h_sd_hA, set_nthN_twiceA. reflexivity. }
      destruct (Z.eq_dec kd 0) as [KZ|KNZ].
      + rewrite (proj2 (Z.eqb_eq _ _) KZ). apply implMDA_retD'. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        cbn [fst snd]. apply TAIL. left. reflexivity.
      + rewrite (proj2 (Z.eqb_neq _ _) KNZ). apply implMDA_modify_bind.
        assert (KRET : forall s0, (KILLDA kd (h_p e0) (h_n e0) : MDA unit) (hclr (Z.to_N slotZ) d1) s0
                                  = mret (tt, hclr (Z.to_N slotZ) d1) s0).
        { intros s0. unfold z_killD. destruct (h_p e0) as [[bs'|bs'|z ds|z st1]|] eqn:EPe; try reflexivity; exfalso.
          - apply NK3. apply (proj2 KD). exists z, ds. reflexivity.
          - apply NK4. apply (proj2 KI). exists z, st1. reflexivity. }
        unfold hclr in KRET |- *.
        apply (implMDA_run RNG _ (fun dd => (tt, dd))); [intros s0; apply KRET|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbn [fst snd]. apply TAIL. right. reflexivity.
    - (* ===== deflateEnd: the victim is a deflate stream ===== *)
      clear FSTKS FIMG FIMGS FAKR FP' FPS' NTH' PB0 PRE SHB0 SZV SZP RP E3 E4 E5 Erest BK BS BT
            ERR SPC AUX RTC IB1 IB2 IB3 INBF.
      exact (hput_siteA_deflEnd F RNG d s m c A LA' LBL errv kind o bs pb tsz ar m0 d0 ps0 LBL0 sp frame x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V REL WF CH SCR HP LR AEF SO PAY CFG pbf Abf nbf EBF MI STK SZ0 SW SHZV GLOB VHU PENm PENr DINV PLP FRM FSZ SP16 SPLO KO FB DAR TSZ PBS HV AR4 HW LR0 ET0 RA2 FRM0 MO0 A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK UZ2 UZ1 RV VIM VAB FSTK FV FVS FFR FFRS MC WFC RVV VIM' PLC VT E1 E2 EA AP TR next HC CH' b d1 EU UB REL1 WF1 K1 DINV1 BR SLR KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE KL KB' kd p0 n0 NTH EKD HPP P0R EN0 KD KI K0 KDR EP0 INHB HB0 HB1 HB2 ZL HK' Hp' Hn' LOA' LO' FS0 SP47' VLOW' SEPP' SZS' STlo SThi FSTK' HL16 DHL SPW VL6 SHW DW WA LEN5 INHD FRESH).
    - (* ===== inflateEnd: the victim is an inflate stream ===== *)
      clear FSTKS FIMG FIMGS FAKR FP' FPS' NTH' PB0 PRE SHB0 SZV SZP RP E3 E4 E5 Erest BK BS BT
            ERR SPC AUX RTC IB1 IB2 IB3 INBF.
      exact (hput_siteA_inflEnd F RNG d s m c A LA' LBL errv kind o bs pb tsz ar m0 d0 ps0 LBL0 sp frame x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V REL WF CH SCR HP LR AEF SO PAY CFG pbf Abf nbf EBF MI STK SZ0 SW SHZV GLOB VHU PENm PENr DINV PLP FRM FSZ SP16 SPLO KO FB DAR TSZ PBS HV AR4 HW LR0 ET0 RA2 FRM0 MO0 A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK UZ2 UZ1 RV VIM VAB FSTK FV FVS FFR FFRS MC WFC RVV VIM' PLC VT E1 E2 EA AP TR next HC CH' b d1 EU UB REL1 WF1 K1 DINV1 BR SLR KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE KL KB' kd p0 n0 NTH EKD HPP P0R EN0 KD KI K0 KDR EP0 INHB HB0 HB1 HB2 ZL HK' Hp' Hn' LOA' LO' FS0 SP47' VLOW' SEPP' SZS' STlo SThi FSTK' HL16 DHL SPW VL6 SHW DW WA LEN5 INHD FRESH).
  Qed.
End HsiteA.
