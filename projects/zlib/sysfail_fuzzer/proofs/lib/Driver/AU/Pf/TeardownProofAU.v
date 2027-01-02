(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DispatchSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require TeardownBodiesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverGzipSiteA.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_frame_hdr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU ArmReadLemA A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitSSAU ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA ShadowKitA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAUx kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ExitKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require UnregAS EkitPresAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_hclear_segA_r2 dsl_hclear_segA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_S08_TD_steps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_S08_TD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require TeardownBodiesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipKillSiteAU.
Section TDBodies.
Context {rc : runConstT}.
Variable RESV : list (Z * Z).
Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable kit : mem -> Prop.
  Hypothesis keep : DispatchSAU.EXIT_KIT_KEEP_lawA AI kit.
  Hypothesis project : forall m, kit m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ExitKitSAU.exit_kitSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.UnregAS.UPRE_SAU m.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = K_DEF <-> exists z ds, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds))
  /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = K_INF <-> exists z st, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf z st))
  /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = None) /\ (exists pv, hp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e) pv /\ 0 <= pv < 2^64)
  /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = K_RAW <-> exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_raw bs))
  /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = K_ZBUF <-> exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_zbuf bs))
  /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ <-> exists g, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g))
  /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_FD <-> exists f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_fd f)).

Variable GZCLOSE_STACK_SAU : Z.
Hypothesis GZCLOSE_ROOM : GZCLOSE_STACK_SAU <= ARM_STACK_A.
Hypothesis MSETF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.asan_memset_run6aF.


Hypothesis EKIT_ACI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.EkitPresAS.EKIT_ACI_SAU AI.

#[local] Abbreviation hclr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hclr.
#[local] Abbreviation lib_payload := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.lib_payload.
#[local] Abbreviation kill_frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.kill_frame.
#[local] Abbreviation kill_frame_gz := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.kill_frame_gz.
#[local] Abbreviation hclear_ws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_ws.
#[local] Abbreviation hclr_mem := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclr_mem.
#[local] Abbreviation sys_cells := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation kill_stmtPSAU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.kill_stmtPSAU.

Hypothesis LR_CLEAR : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
  librep m (hclr i d) (set_nthN i ps 0) LA LBL.
Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
Hypothesis AM_KILL_DEF : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
  kill_stmtPSAU librep hp AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.SAU_DEFLATE_END
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.KILL_STACK_SAU kill_frame (zkill_def z ds) pv F i d.
Hypothesis AM_KILL_INF : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
  kill_stmtPSAU librep hp AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.SAU_INFLATE_END
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.KILL_STACK_SAU kill_frame (zkill_inf z st) pv F i d.
Hypothesis AM_KILL_GZ : forall F d i g pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
  DriverGzipSiteA.kill kit librep hp AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.SAU_GZCLOSE
    GZCLOSE_STACK_SAU kill_frame_gz (zkill_gz g) pv F i d.

 
Lemma implMDA_modify_bindSAU : forall {B} RNG (f : DS -> DS)
    (k : unit -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) (d : DS) s Q ms,
  implMDA RNG (k tt (f d)) s Q ms ->
  implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f) k d) s Q ms.
Proof.
  intros B RNG f k d s Q ms H.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.modifyD.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind RNG _ _ s
            (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto.
  - intros p s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
Qed.

 
Lemma implMDA_retSAU : forall {A} RNG (a : A) (d : DS) s Q ms,
  ExecF.evtF psegsAUS RNG (Q (a, d) s RNG) ms -> implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret a d) s Q ms.
Proof.
  intros A RNG a d s Q ms H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.retD.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. exact H.
Qed.

 
Lemma stk_shz0_joinSAU : forall W m m' SP k,
  0 < k < ARM_STACK_A -> k mod 8 = 0 -> SP mod 8 = 0 -> ARM_STACK_A <= SP -> SP <= 2^47 ->
  stk_shz0 psegsAUS m SP ARM_STACK_A -> munch W m m' ->
  disjoint_from W (shadow_of (SP - ARM_STACK_A)) (Z.of_nat (nshz (SP - ARM_STACK_A) (ARM_STACK_A - k))) ->
  stk_shz0 psegsAUS m' SP k -> stk_shz0 psegsAUS m' SP ARM_STACK_A.
Proof.
  intros W m m' SP k K0 K8 S8 SA S47 Z0 MU DJ Z1. unfold stk_shz0 in *.
  assert (E : shz0 psegsAUS m' (SP - ARM_STACK_A) ((ARM_STACK_A - k) + k)).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app;
      [lia| lia| lia| unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia
                     | unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia| lia| |].
    - eapply shz0_munchA; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact Z0]
                          | exact MU| exact DJ]; lia.
    - replace (SP - ARM_STACK_A + (ARM_STACK_A - k)) with (SP - k) by lia. exact Z1. }
  replace ((ARM_STACK_A - k) + k) with ARM_STACK_A in E by lia. exact E.
Qed.



Lemma hclr_windowSAU : forall F K SPE RNG (d : DS) st m m' s sv c LA LBL errv i,
  spctx_okSAU F K SPE -> MemInvAo librep hp AI F RNG d st m c LA LBL errv -> sprivSAU F SPE s sv m -> 0 <= i < 16 ->
  hclr_mem (V_A F) i (ac_sp F) (ac_lo F) c m m' ->
  warmA F (hclear_ws (V_A F + VH_OFF + 24 * i) (ac_sp F)) []
  /\ stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A /\ stdout_file m' (psa_so st) /\ scratch_okA m' d LA
  /\ sprivSAU F SPE s sv m' /\ presFA AI F (winFSAU F SPE) m m'
  /\ sys_cells m' (zt_sys (d_t d)) /\ sbufs_cellsA m'.
Proof.
  intros F K SPE RNG d st m m' s sv c LA LBL errv i SP MO SPR IR (V' & MU & WM & MI' & ST' & SZ4).
  close_ctxSAU F K SPE SP. unfold SAU_V_SIZE in VLO. unfold ARM_STACK_A in ALS.
  pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                    & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
  pose proof (div8_bounds (ac_sp F - 4128)) as D1. pose proof (div8_bounds (ac_sp F)) as D2.
  assert (N4 : Z.of_nat (nshz (ac_sp F - 4128) 4096) = 512) by (rewrite nshz_val by lia; Z.div_mod_to_equations; lia).
  set (W := hclear_ws (V_A F + VH_OFF + 24 * i) (ac_sp F)) in MU |- *.
  assert (WA : warmA F W []).
  { subst W. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_ws, warmA, warmGA. rewrite N4.
    constructor; [| constructor; [| constructor; [| constructor]]]; unfold warm_bodyA, warm_baseA; cbn [fst snd].
    - right. right. left. unfold VH_OFF, V_A, SAU_V_OFF, SAU_V_SIZE in *. lia.
    - left. lia.
    - right. left. rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
  assert (HWS : win_vss F (ac_sp F - 4128) W).
  { subst W. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_ws, win_vss. rewrite N4.
    constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
    - left. unfold VH_OFF, V_A, SAU_V_OFF, SAU_V_SIZE in *. lia.
    - right. left. lia.
    - right. right. rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
  assert (SI : scr_ivsA LA []) by (intros iv []).
  pose proof (actx_okA_site F AOK) as AOKs.
  assert (IH1 : AddrAUS.img_hi <= SHB) by (vm_compute; discriminate).
  pose proof (shadow_band (ac_sp F) ltac:(lia)) as (SB1 & SB2).
  pose proof (shadow_band (ac_sp F - 4128) ltac:(lia)) as (SB3 & SB4).
   
  assert (DJW : forall A k, (A + k <= V_A F \/ V_A F + SAU_V_SIZE <= A) -> A + k <= ac_sp F - 4128 ->
                  (A + k <= SHB \/ HIGHMEM_LO <= A) -> disjoint_from W A k).
  { intros A k E1 E2 E3. eapply disjoint_from_vss; [exact HWS| exact E1| left; exact E2|].
    destruct E3 as [E3|E3]; [left; lia| right; lia]. }
  assert (IMG : forall A n, A + n <= AddrAUS.img_hi -> disjoint_from W A n).
  { intros A n H. apply DJW; [left; lia| lia| left; lia]. }
  split; [exact WA|].
  split.
  { refine (stk_shz0_joinSAU W m m' (ac_sp F) _ _ _ _ _ _ SZ0 MU _ SZ4).
    - unfold ARM_STACK_A; lia.
    - reflexivity.
    - Z.div_mod_to_equations; lia.
    - unfold ARM_STACK_A; lia.
    - lia.
    - eapply (disjoint_from_vss_band F (ac_sp F - 4128) W); [exact HWS| exact RV| | | | |].
      + unfold HIGHMEM_LO; lia.
      + lia.
      + exact (proj1 (shadow_band (ac_sp F - ARM_STACK_A) ltac:(unfold ARM_STACK_A; lia))).
      + rewrite nshz_val by (unfold ARM_STACK_A; lia). rewrite shadow_of_div. unfold SHB, HIGHMEM_LO, ARM_STACK_A in *.
        Z.div_mod_to_equations. lia.
      + left. rewrite nshz_val by (unfold ARM_STACK_A; lia). rewrite !shadow_of_div. unfold ARM_STACK_A in *.
        Z.div_mod_to_equations. lia. }
  split.
  { eapply stdout_file_munchA; [exact SO| exact MU| apply IMG| apply IMG]; vm_compute; discriminate. }
  split.
  { eapply scratch_okA_munchD; [exact SCR| reflexivity| exact MU| apply IMG; vm_compute; discriminate..|].
    intros b Hb. assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
    pose proof (V_apart_blk AI F 0 RNG st LA LBL m HP AOKs b HbL) as VB.
    pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA LBL m b HP HbL) as (BK & B1 & BR).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
    apply DJW; unfold SHB, HIGHMEM_LO in *; lia. }
  assert (PRV : presFA AI F (winVA F) m m').
  { eapply presF_armA; first [exact HP | exact AOKs | exact MU | exact WM | exact WA | exact SI | eassumption]. }
  split; [eapply sprivSAU_presFA; [exact SP| exact SPR| exact PRV| eapply win_privSAU_winVA; exact SP]|].
  split; [apply presFA_winVA_winFSAU; exact PRV|].
  split; [eapply sys_cells_imgSAU; [exact SYSC| exact MU| apply IMG; lia]|].
  eapply sbufs_cellsA_img; [exact SBUF| exact MU| apply IMG; lia].
Qed.

 
Lemma td_hcl_preSAU : forall F K SPE RNG (d : DS) st m c LA LBL errv i kd p n,
  spctx_okSAU F K SPE -> fpA F RNG -> MemInvAo librep hp AI F RNG d st m c LA LBL errv -> 0 <= i < 16 ->
  nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) ->
  hcl_pre RNG m (ac_sp F) (V_A F) (ac_lo F) i c kd p n.
Proof.
  intros F K SPE RNG d st m c LA LBL errv i kd p n SP FP MO IR NTH.
  close_ctxSAU F K SPE SP. unfold SAU_V_SIZE in VLO. unfold ARM_STACK_A in ALS.
  pose proof (al_top_speSAU F K SPE SP) as AT.
  pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                    & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
  pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
  pose proof (minv_wfcA librep hp AI _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
  split; [exact V|]. split; [exact WFC|]. split; [unfold V_A, SAU_V_OFF; Z.div_mod_to_equations; lia|].
  split; [exact RV|]. split; [exact VIM|]. split; [exact MEMI|]. split; [lia|]. split; [exact NTH|].
  split; [exact RTC|]. split; [exact SHZV|]. split; [exact VHU|]. split; [exact STK|]. split; [lia|]. split; [lia|].
  split; [unfold V_A, SAU_V_OFF, VSIZE in *; lia|]. split; [Z.div_mod_to_equations; lia|]. split; [lia|].
  split; [unfold stk_shz0 in *; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0];
          unfold ARM_STACK_A; lia|].
  split; [eapply ExecF.rng_sub'; [exact FP1| lia]|]. split; [eapply ExecF.rng_sub'; [exact FP3| lia]|].
  split; [exact FP6| exact FP7].
Qed.

 
Lemma gz_bound_hclrSAU : forall (d : DS) i, length (d_h d) = 16%nat ->
  (forall j g, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some (ZO_gz g) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d) g) ->
  forall j g, (j < 16)%N -> h_p (nthN j (d_h (hclr i d)) h_empty) = Some (ZO_gz g) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps (hclr i d)) g.
Proof.
  intros d i L H j g Hj E.
  change (d_steps (hclr i d)) with (d_steps d). change (d_h (hclr i d)) with (set_nthN i (d_h d) h_empty) in E.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nthN_set_nth in E.
  destruct (Nat.eq_dec (N.to_nat j) (N.to_nat i)) as [EQ|NE].
  - rewrite <- EQ in E. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nth_set_nth_same in E by lia. cbn in E. discriminate E.
  - rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nth_set_nth_other in E by exact NE. apply (H j g Hj). rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth. exact E.
Qed.

 
Lemma td_globcSAU : forall F RNG (d : DS) st m c, MemInvAc librep hp AI F RNG d st m c -> glob_shzSAU m.
Proof.
  intros F RNG d st m c MC. apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
  destruct MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GLOB & _).
  exact GLOB.
Qed.

Lemma td_globSAU : forall F RNG (d : DS) st m, MemInvA librep hp AI F RNG d st m -> glob_shzSAU m.
Proof. intros F RNG d st m (c & MC). exact (td_globcSAU F RNG d st m c MC). Qed.

Lemma td_ekitSAU : forall F W m m', presFA AI F W m m' -> glob_shzSAU m' ->
  kit m -> kit m'.
Proof using keep. intros. eapply keep; eassumption. Qed.

Lemma td_localeSAU : forall F W m m', presFA AI F W m m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ExitKitSAU.exit_kitSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.UnregAS.UPRE_SAU m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.LOCALE_OK_SAU m'.
Proof.
  intros F W m m' P (_ & _ & L). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.LOCALE_OK_SAU.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ExitKitSAU.LOCALE_OK_magreeSAU _ m m'
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.EkitPresAS.presFA_magreeSAU AI F W m m'
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.EkitPresAS.ekit_addrSAU P
               (fun a Ha => conj (EKIT_ACI a Ha) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.EkitPresAS.ekit_alibSAU a Ha))));
    [| exact L].
  intros a Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.EkitPresAS.ekit_addrSAU. right. left. exact Ha.
Qed.

Lemma td_same_allocSAU : forall (d : DS), d_alloc_n d <= d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S.
Proof. intros d. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S. lia. Qed.

Lemma td_hclr_allocSAU : forall i (d : DS),
  d_alloc_n (hclr i d) <= d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S.
Proof. intros i d. cbn. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S. lia. Qed.

Lemma td_kf_allocSAU : forall i (d d' : DS), kill_frame (hclr i d) d' ->
  d_alloc_n d' <= d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S.
Proof. intros i d d' [E _]. rewrite E. cbn. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S. lia. Qed.

Lemma td_kg_allocSAU : forall i (d d' : DS), kill_frame_gz (hclr i d) d' ->
  d_alloc_n d' <= d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S.
Proof.
  intros i d d' [_ _ T]. cbn in T.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S in T.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S. lia.
Qed.

 
Lemma close_stack_room (F : actxA) (K : spconstSAU) (SPE : Z) : spctx_okSAU F K SPE ->
  ac_sp F + 16 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F).
Proof.
  intros SP. pose proof (al_top_speSAU F K SPE SP) as top.
  destruct SP as (_ & _ & _ & ES & _). rewrite ES. unfold sau_tr_s1, SAU_TR_FRAME.
  change (-32) with (Z.lnot (Z.ones 5)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2 ^ 5) with 32.
  Z.div_mod_to_equations. lia.
Qed.

Lemma frag_TD2_body_proofSAU : TeardownBodiesAU.frag_TD2_body_stmtSAU RESV zkill_def zkill_inf zkill_gz librep hp AI kit.
Proof.
  unfold TeardownBodiesAU.frag_TD2_body_stmtSAU.
  intros F K SPE RNG d st m s sv i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x24 x28 x29 x30 x31 FR fc
         SP FP MI SPR DC DINV IR FRM XK XT ARESV.
  destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
  close_ctxSAU F K SPE SP. unfold SAU_V_SIZE in VLO. unfold ARM_STACK_A in ALS.
  pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                    & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
  pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
  pose proof (minv_wfcA librep hp AI _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
  pose proof (actx_okA_site F AOK) as AOKs.
  pose proof (al_top_speSAU F K SPE SP) as AT.
  pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.KILL_STACK_SAU_room as (KR1 & KR2).
  edestruct (slot_factsA librep hp) as (kd & p & n & NTH & EKD & HPP & PR & EN & KD & KI & K0 & KDR & KG & KFD);
    [exact LR_KINDS| exact REL| exact WF| exact LR| exact IR|].
  assert (L16 : (Z.to_nat i < length (mv_h c))%nat) by (pose proof (wf_h_len c WFC) as HL16; unfold NHANDLES in HL16; lia).
  set (e0 := nthN (Z.to_N i) (d_h d) h_empty) in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at. apply implMDA_pure_bindA. cbn [fst snd]. fold e0. rewrite <- EKD.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
  apply (SAU_tr_TD2_step (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_hclear_segA_r2_proof.dsl_hclear_segA_r2_proof _ MSETF) RNG _ F SPE (ac_lo F) i c
           kd p n m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x24 x28 x29 x30 x31).
  - exact (td_hcl_preSAU F K SPE RNG d st m c LA LBL errv i kd p n SP FP MO IR NTH).
  -  
    intros K00 m' y10 y11 y12 y13 y14 V' MU' WM' MI' ST'. apply ExecF.evtF_done.
    rewrite (proj2 (Z.eqb_eq _ _) K00). apply implMDA_retSAU. apply ExecF.evtF_done.
    assert (HWV : win_vs F (ac_sp F - 32) [(V_A F + VH_OFF + 24 * i, V_A F + VH_OFF + 24 * i + 24); (ac_sp F - 32, ac_sp F)]).
    { constructor; [left; cbn; unfold VH_OFF, V_A, SAU_V_OFF, SAU_V_SIZE; lia| constructor; [right; cbn; lia| constructor]]. }
    assert (CL : MemInvA librep hp AI F RNG d st m' /\ sprivSAU F SPE s sv m' /\ presFA AI F (winFSAU F SPE) m m').
    { eapply (frag_closeSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d st m m' s sv c c LA LBL
                errv _ (ac_sp F - 32) SP MO SPR MU' WM' MI');
        [exact ST'| exact HWV| lia| lia| exact V'| exact REL| exact WF| reflexivity..| exact GZB]. }
    destruct CL as (MI2 & SPR2 & PR2).
    split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
    exists (Z_to_bv 64 SAU_TD2_TAIL), x5, x6, x7, y10, y11, y12, y13, y14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|]. split; [exact MI2|]. split; [exact SPR2|]. split; [exact PR2|].
    split; [exact DINV|].
    split; [| split; [exact (td_ekitSAU F _ m m' PR2 (td_globSAU _ _ _ _ _ MI2) XK)| apply td_same_allocSAU]].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.hclear_rel. left. split; [| reflexivity].
    pose proof (vw_h_len _ WF) as HL16.
    pose proof (proj1 (Forall_forall _ _) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_h0 _ DINV) e0
                  ltac:(subst e0; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth; apply nth_In; rewrite Z_nat_NA by lia; lia)) as H00.
    apply H00. rewrite <- EKD. exact K00.
  -  
    intros N0 N3 N4 N5 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
    rewrite (proj2 (Z.eqb_neq kd 0) N0). apply implMDA_modify_bindSAU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS.
    assert (NLP : lib_payload (h_p e0) = false).
    { destruct (h_p e0) as [[bs|bs|z ds|z st0|g|fd]|] eqn:EP; try reflexivity; exfalso.
      - apply N3. apply (proj2 KD). exists z, ds. reflexivity.
      - apply N4. apply (proj2 KI). exists z, st0. reflexivity.
      - apply N5. apply (proj2 KG). exists g. reflexivity. }
    pose proof (hclr_windowSAU F K SPE RNG d st m m' s sv c LA LBL errv i SP MO SPR IR HM)
      as (WA & SZ' & SO' & SCR' & SPR' & PR' & SYS' & SBUF').
    destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
    assert (MINV' : MemInvAc librep hp AI F RNG (hclr (Z.to_N i) d) st m'
                      (set_h c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat i)))).
    { eapply minv_clear_closeA; try eassumption.
      - eapply vm_rel_hclrA; try eassumption; lia.
      - reflexivity.
      - rewrite pws_hclearA by exact L16. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nthN_set_nth, Z_nat_NA by lia. reflexivity.
      - apply gz_bound_hclrSAU; [exact (vw_h_len _ WF)| exact GZB]. }
    destruct (h_p e0) as [[bs|bs|z ds|z st0|g|fd]|] eqn:EP; try (cbn in NLP; discriminate NLP).
    all: apply implMDA_retSAU; apply ExecF.evtF_done.
    all: split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
    all: exists (Z_to_bv 64 SAU_TD2_TAIL), y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, m'.
    all: split; [reflexivity|]; split; [exact FRM|]; split; [eexists; exact MINV'|].
    all: split; [exact SPR'|]; split; [exact PR'|]; split; [apply dinv_clear_slotA; exact DINV|].
    all: split; [| split; [exact (td_ekitSAU F _ m m' PR' (td_globcSAU _ _ _ _ _ _ MINV') XK)| apply td_hclr_allocSAU]].
    all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.hclear_rel; right; split; [subst e0; rewrite <- EKD; lia|].
    all: left; constructor; [reflexivity| apply incl_refl].
  -  
    intros E3 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
    rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMDA_modify_bindSAU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS.
    destruct (proj1 KD E3) as (z & ds & EP). rewrite EP.
    pose proof (hclr_windowSAU F K SPE RNG d st m m' s sv c LA LBL errv i SP MO SPR IR HM)
      as (WA & SZ' & SO' & SCR' & SPR' & PR' & SYS' & SBUF').
    destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
    assert (MK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.MemInvKcA librep hp AI F RNG (Z.to_N i) p d st m'
                   (set_h c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
    { eapply minvK_closeA; try eassumption.
      - eapply vm_rel_hclrA; try eassumption; lia.
      - reflexivity.
      - eapply pws_hclear_restoreA; [exact NTH| lia]. }
    pose proof (AM_KILL_DEF F d (Z.to_N i) z ds p EP) as KS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.kill_stmtPSAU in KS.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { unfold lregsSAU.
      eapply (KS RNG st); [exact AOKs| exact FP| exact MK| exact DINV
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; lia
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; lia
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; Z.div_mod_to_equations; lia
                          | reflexivity| reflexivity| rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by (unfold SAU_TD2_TAIL; lia); reflexivity
                          | reflexivity| exact FRM| exact (td_localeSAU F _ m m' PR' (project _ XK))| exact XT]. }
    cbv beta. intros [[] d'] st' RNG' ms' (LE & PO). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.kill_postPSAU in PO. cbn [snd] in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2
                    & PR2 & PA2 & STK2 & DINV' & KFR & WMk).
    split; [exact LE|].
    exists (Z_to_bv 64 SAU_TD2_TAIL), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even SAU_TD2_TAIL); [| unfold SAU_TD2_TAIL; lia| reflexivity].
    split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
    split; [eapply (sprivSAU_presFA AI F K SPE (fun _ => False)); [exact SP| exact SPR'| exact PR2| intros a0' []]|].
    assert (PR3 : presFA AI F (winFSAU F SPE) m m'')
      by (eapply presFA_trans; [exact PR'| eapply presFA_weaken; [exact PR2| intros a0' []]]).
    split; [exact PR3|].
    split; [exact DINV'|].
    split; [| split; [exact (td_ekitSAU F _ m m'' PR3 (td_globcSAU _ _ _ _ _ _ MI2) XK)
                     | first [exact (td_kf_allocSAU _ _ _ KFR)| exact (td_kg_allocSAU _ _ _ KFR)]]].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.hclear_rel. right. split; [subst e0; rewrite <- EKD; lia| left; exact KFR].
  -  
    intros E4 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
    rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMDA_modify_bindSAU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS.
    destruct (proj1 KI E4) as (z & st0 & EP). rewrite EP.
    pose proof (hclr_windowSAU F K SPE RNG d st m m' s sv c LA LBL errv i SP MO SPR IR HM)
      as (WA & SZ' & SO' & SCR' & SPR' & PR' & SYS' & SBUF').
    destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
    assert (MK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.MemInvKcA librep hp AI F RNG (Z.to_N i) p d st m'
                   (set_h c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
    { eapply minvK_closeA; try eassumption.
      - eapply vm_rel_hclrA; try eassumption; lia.
      - reflexivity.
      - eapply pws_hclear_restoreA; [exact NTH| lia]. }
    pose proof (AM_KILL_INF F d (Z.to_N i) z st0 p EP) as KS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.kill_stmtPSAU in KS.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { unfold lregsSAU.
      eapply (KS RNG st); [exact AOKs| exact FP| exact MK| exact DINV
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; lia
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; lia
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; Z.div_mod_to_equations; lia
                          | reflexivity| reflexivity| rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by (unfold SAU_TD2_TAIL; lia); reflexivity
                          | reflexivity| exact FRM| exact (td_localeSAU F _ m m' PR' (project _ XK))| exact XT]. }
    cbv beta. intros [[] d'] st' RNG' ms' (LE & PO). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.kill_postPSAU in PO. cbn [snd] in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2
                    & PR2 & PA2 & STK2 & DINV' & KFR & WMk).
    split; [exact LE|].
    exists (Z_to_bv 64 SAU_TD2_TAIL), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even SAU_TD2_TAIL); [| unfold SAU_TD2_TAIL; lia| reflexivity].
    split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
    split; [eapply (sprivSAU_presFA AI F K SPE (fun _ => False)); [exact SP| exact SPR'| exact PR2| intros a0' []]|].
    assert (PR3 : presFA AI F (winFSAU F SPE) m m'')
      by (eapply presFA_trans; [exact PR'| eapply presFA_weaken; [exact PR2| intros a0' []]]).
    split; [exact PR3|].
    split; [exact DINV'|].
    split; [| split; [exact (td_ekitSAU F _ m m'' PR3 (td_globcSAU _ _ _ _ _ _ MI2) XK)
                     | first [exact (td_kf_allocSAU _ _ _ KFR)| exact (td_kg_allocSAU _ _ _ KFR)]]].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.hclear_rel. right. split; [subst e0; rewrite <- EKD; lia| left; exact KFR].
  -  
    intros E5 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
    rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMDA_modify_bindSAU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS.
    destruct (proj1 KG E5) as (g & EP). rewrite EP.
    pose proof (hclr_windowSAU F K SPE RNG d st m m' s sv c LA LBL errv i SP MO SPR IR HM)
      as (WA & SZ' & SO' & SCR' & SPR' & PR' & SYS' & SBUF').
    destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
    assert (MK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.MemInvKcA librep hp AI F RNG (Z.to_N i) p d st m'
                   (set_h c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
    { eapply minvK_closeA; try eassumption.
      - eapply vm_rel_hclrA; try eassumption; lia.
      - reflexivity.
      - eapply pws_hclear_restoreA; [exact NTH| lia]. }
    pose proof (AM_KILL_GZ F d (Z.to_N i) g p EP ARESV) as KS. unfold DriverGzipSiteA.kill in KS.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { unfold lregsSAU.
      eapply (KS RNG st); [exact AOKs| exact FP| exact MK| exact DINV
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; lia
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; lia
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; exact (close_stack_room F K SPE SP)
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; Z.div_mod_to_equations; lia
                          | reflexivity| reflexivity| rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by (unfold SAU_TD2_TAIL; lia); reflexivity
                          | reflexivity| exact FRM| exact (td_localeSAU F _ m m' PR' (project _ XK))| apply (keep F _ m m' XK PR');
                            destruct MK as (ev & MK); do 23 (destruct MK as [_ MK]); exact (proj1 MK)
                          | exact XT]. }
    cbv beta. intros [[] d'] st' RNG' ms' (LE & PO). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.kill_postPSAU in PO. cbn [snd] in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2
                    & PR2 & PA2 & STK2 & DINV' & KFR & WMk).
    split; [exact LE|].
    exists (Z_to_bv 64 SAU_TD2_TAIL), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even SAU_TD2_TAIL); [| unfold SAU_TD2_TAIL; lia| reflexivity].
    split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
    split; [eapply (sprivSAU_presFA AI F K SPE (fun _ => False)); [exact SP| exact SPR'| exact PR2| intros a0' []]|].
    assert (PR3 : presFA AI F (winFSAU F SPE) m m'')
      by (eapply presFA_trans; [exact PR'| eapply presFA_weaken; [exact PR2| intros a0' []]]).
    split; [exact PR3|].
    split; [exact DINV'|].
    split; [| split; [exact (td_ekitSAU F _ m m'' PR3 (td_globcSAU _ _ _ _ _ _ MI2) XK)
                     | first [exact (td_kf_allocSAU _ _ _ KFR)| exact (td_kg_allocSAU _ _ _ KFR)]]].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.hclear_rel. right. split; [subst e0; rewrite <- EKD; lia| right; exact KFR].
Qed.

 
Lemma frag_TD1_body_proofSAU : TeardownBodiesAU.frag_TD1_body_stmtSAU RESV zkill_def zkill_inf zkill_gz librep hp AI kit.
Proof.
  unfold TeardownBodiesAU.frag_TD1_body_stmtSAU.
  intros F K SPE RNG d st m s sv k i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc
         SP FP MI SPR DC DINV KRNG IR FRM XK XT ARESV.
  pose proof MI as MI0.
  destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
  close_ctxSAU F K SPE SP. unfold SAU_V_SIZE in VLO. unfold ARM_STACK_A in ALS.
  pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                    & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
  pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
  pose proof (minv_wfcA librep hp AI _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
  pose proof (actx_okA_site F AOK) as AOKs.
  pose proof (al_top_speSAU F K SPE SP) as AT.
  pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.KILL_STACK_SAU_room as (KR1 & KR2).
  edestruct (slot_factsA librep hp) as (kd & p & n & NTH & EKD & HPP & PR & EN & KD & KI & K0 & KDR & KG & KFD);
    [exact LR_KINDS| exact REL| exact WF| exact LR| exact IR|].
  assert (L16 : (Z.to_nat i < length (mv_h c))%nat) by (pose proof (wf_h_len c WFC) as HL16; unfold NHANDLES in HL16; lia).
  set (e0 := nthN (Z.to_N i) (d_h d) h_empty) in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at. apply implMDA_pure_bindA. cbn [fst snd]. fold e0. rewrite <- EKD.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
  apply (SAU_tr_TD1_step (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_hclear_segA_r2_proof.dsl_hclear_segA_r2_proof _ MSETF) RNG _ F SPE (ac_lo F) k i c
           kd p n m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31).
  - exact (td_hcl_preSAU F K SPE RNG d st m c LA LBL errv i kd p n SP FP MO IR NTH).
  - exact KRNG.
  -  
    intros NK y10. apply ExecF.evtF_done.
    rewrite (proj2 (Z.eqb_neq _ _) NK). apply implMDA_retSAU. apply ExecF.evtF_done.
    split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
    exists x1, x5, x6, x7, y10, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m.
    split; [reflexivity|]. split; [exact FRM|]. split; [exact MI0|]. split; [exact SPR|]. split; [apply presFA_refl|].
    split; [exact DINV|].
    split; [| split; [exact XK| apply td_same_allocSAU]].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.td1_rel. fold e0. rewrite <- EKD, (proj2 (Z.eqb_neq _ _) NK). reflexivity.
  -  
    intros EK N3 N4 N5 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
    rewrite (proj2 (Z.eqb_eq _ _) EK).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at. apply implMDA_pure_bindA. cbn [fst snd]. fold e0. rewrite <- EKD.
    rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMDA_modify_bindSAU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS.
    assert (NLP : lib_payload (h_p e0) = false).
    { destruct (h_p e0) as [[bs|bs|z ds|z st0|g|fd]|] eqn:EP; try reflexivity; exfalso.
      - apply N3. rewrite <- EK. apply (proj2 KD). exists z, ds. reflexivity.
      - apply N4. rewrite <- EK. apply (proj2 KI). exists z, st0. reflexivity.
      - apply N5. rewrite <- EK. apply (proj2 KG). exists g. reflexivity. }
    pose proof (hclr_windowSAU F K SPE RNG d st m m' s sv c LA LBL errv i SP MO SPR IR HM)
      as (WA & SZ' & SO' & SCR' & SPR' & PR' & SYS' & SBUF').
    destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
    assert (MINV' : MemInvAc librep hp AI F RNG (hclr (Z.to_N i) d) st m'
                      (set_h c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat i)))).
    { eapply minv_clear_closeA; try eassumption.
      - eapply vm_rel_hclrA; try eassumption; lia.
      - reflexivity.
      - rewrite pws_hclearA by exact L16. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nthN_set_nth, Z_nat_NA by lia. reflexivity.
      - apply gz_bound_hclrSAU; [exact (vw_h_len _ WF)| exact GZB]. }
    destruct (h_p e0) as [[bs|bs|z ds|z st0|g|fd]|] eqn:EP; try (cbn in NLP; discriminate NLP).
    all: apply implMDA_retSAU; apply ExecF.evtF_done.
    all: split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
    all: exists (Z_to_bv 64 SAU_TD_ITAIL), y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, m'.
    all: split; [reflexivity|]; split; [exact FRM|]; split; [eexists; exact MINV'|].
    all: split; [exact SPR'|]; split; [exact PR'|]; split; [apply dinv_clear_slotA; exact DINV|].
    all: split; [| split; [exact (td_ekitSAU F _ m m' PR' (td_globcSAU _ _ _ _ _ _ MINV') XK)| apply td_hclr_allocSAU]].
    all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.td1_rel; fold e0; rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.hclear_rel; right; split; [subst e0; rewrite <- EKD; lia|].
    all: left; constructor; [reflexivity| apply incl_refl].
  -  
    intros EK E3 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
    assert (EKN : kd = 3) by lia.
    rewrite (proj2 (Z.eqb_eq _ _) EK).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at. apply implMDA_pure_bindA. cbn [fst snd]. fold e0. rewrite <- EKD.
    rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMDA_modify_bindSAU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS.
    destruct (proj1 KD EKN) as (z & ds & EP). rewrite EP.
    pose proof (hclr_windowSAU F K SPE RNG d st m m' s sv c LA LBL errv i SP MO SPR IR HM)
      as (WA & SZ' & SO' & SCR' & SPR' & PR' & SYS' & SBUF').
    destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
    assert (MK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.MemInvKcA librep hp AI F RNG (Z.to_N i) p d st m'
                   (set_h c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
    { eapply minvK_closeA; try eassumption.
      - eapply vm_rel_hclrA; try eassumption; lia.
      - reflexivity.
      - eapply pws_hclear_restoreA; [exact NTH| lia]. }
    pose proof (AM_KILL_DEF F d (Z.to_N i) z ds p EP) as KS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.kill_stmtPSAU in KS.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { unfold lregsSAU.
      eapply (KS RNG st); [exact AOKs| exact FP| exact MK| exact DINV
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; lia
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; lia
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; Z.div_mod_to_equations; lia
                          | reflexivity| reflexivity| rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by (unfold SAU_TD_ITAIL; lia); reflexivity
                          | reflexivity| exact FRM| exact (td_localeSAU F _ m m' PR' (project _ XK))| exact XT]. }
    cbv beta. intros [[] d'] st' RNG' ms' (LE & PO). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.kill_postPSAU in PO. cbn [snd] in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2
                    & PR2 & PA2 & STK2 & DINV' & KFR & WMk).
    split; [exact LE|].
    exists (Z_to_bv 64 SAU_TD_ITAIL), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even SAU_TD_ITAIL); [| unfold SAU_TD_ITAIL; lia| reflexivity].
    split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
    split; [eapply (sprivSAU_presFA AI F K SPE (fun _ => False)); [exact SP| exact SPR'| exact PR2| intros a0' []]|].
    assert (PR3 : presFA AI F (winFSAU F SPE) m m'')
      by (eapply presFA_trans; [exact PR'| eapply presFA_weaken; [exact PR2| intros a0' []]]).
    split; [exact PR3|].
    split; [exact DINV'|].
    split; [| split; [exact (td_ekitSAU F _ m m'' PR3 (td_globcSAU _ _ _ _ _ _ MI2) XK)
                     | first [exact (td_kf_allocSAU _ _ _ KFR)| exact (td_kg_allocSAU _ _ _ KFR)]]].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.td1_rel; fold e0; rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.hclear_rel. right. split; [subst e0; rewrite <- EKD; lia| left; exact KFR].
  -  
    intros EK E4 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
    assert (EKN : kd = 4) by lia.
    rewrite (proj2 (Z.eqb_eq _ _) EK).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at. apply implMDA_pure_bindA. cbn [fst snd]. fold e0. rewrite <- EKD.
    rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMDA_modify_bindSAU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS.
    destruct (proj1 KI EKN) as (z & st0 & EP). rewrite EP.
    pose proof (hclr_windowSAU F K SPE RNG d st m m' s sv c LA LBL errv i SP MO SPR IR HM)
      as (WA & SZ' & SO' & SCR' & SPR' & PR' & SYS' & SBUF').
    destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
    assert (MK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.MemInvKcA librep hp AI F RNG (Z.to_N i) p d st m'
                   (set_h c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
    { eapply minvK_closeA; try eassumption.
      - eapply vm_rel_hclrA; try eassumption; lia.
      - reflexivity.
      - eapply pws_hclear_restoreA; [exact NTH| lia]. }
    pose proof (AM_KILL_INF F d (Z.to_N i) z st0 p EP) as KS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.kill_stmtPSAU in KS.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { unfold lregsSAU.
      eapply (KS RNG st); [exact AOKs| exact FP| exact MK| exact DINV
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; lia
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; lia
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; Z.div_mod_to_equations; lia
                          | reflexivity| reflexivity| rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by (unfold SAU_TD_ITAIL; lia); reflexivity
                          | reflexivity| exact FRM| exact (td_localeSAU F _ m m' PR' (project _ XK))| exact XT]. }
    cbv beta. intros [[] d'] st' RNG' ms' (LE & PO). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.kill_postPSAU in PO. cbn [snd] in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2
                    & PR2 & PA2 & STK2 & DINV' & KFR & WMk).
    split; [exact LE|].
    exists (Z_to_bv 64 SAU_TD_ITAIL), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even SAU_TD_ITAIL); [| unfold SAU_TD_ITAIL; lia| reflexivity].
    split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
    split; [eapply (sprivSAU_presFA AI F K SPE (fun _ => False)); [exact SP| exact SPR'| exact PR2| intros a0' []]|].
    assert (PR3 : presFA AI F (winFSAU F SPE) m m'')
      by (eapply presFA_trans; [exact PR'| eapply presFA_weaken; [exact PR2| intros a0' []]]).
    split; [exact PR3|].
    split; [exact DINV'|].
    split; [| split; [exact (td_ekitSAU F _ m m'' PR3 (td_globcSAU _ _ _ _ _ _ MI2) XK)
                     | first [exact (td_kf_allocSAU _ _ _ KFR)| exact (td_kg_allocSAU _ _ _ KFR)]]].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.td1_rel; fold e0; rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.hclear_rel. right. split; [subst e0; rewrite <- EKD; lia| left; exact KFR].
  -  
    intros EK E5 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
    assert (EKN : kd = 5) by lia.
    rewrite (proj2 (Z.eqb_eq _ _) EK).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at. apply implMDA_pure_bindA. cbn [fst snd]. fold e0. rewrite <- EKD.
    rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMDA_modify_bindSAU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS.
    destruct (proj1 KG EKN) as (g & EP). rewrite EP.
    pose proof (hclr_windowSAU F K SPE RNG d st m m' s sv c LA LBL errv i SP MO SPR IR HM)
      as (WA & SZ' & SO' & SCR' & SPR' & PR' & SYS' & SBUF').
    destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
    assert (MK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.MemInvKcA librep hp AI F RNG (Z.to_N i) p d st m'
                   (set_h c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
    { eapply minvK_closeA; try eassumption.
      - eapply vm_rel_hclrA; try eassumption; lia.
      - reflexivity.
      - eapply pws_hclear_restoreA; [exact NTH| lia]. }
    pose proof (AM_KILL_GZ F d (Z.to_N i) g p EP ARESV) as KS. unfold DriverGzipSiteA.kill in KS.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { unfold lregsSAU.
      eapply (KS RNG st); [exact AOKs| exact FP| exact MK| exact DINV
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; lia
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; lia
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; exact (close_stack_room F K SPE SP)
                          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia; Z.div_mod_to_equations; lia
                          | reflexivity| reflexivity| rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by (unfold SAU_TD_ITAIL; lia); reflexivity
                          | reflexivity| exact FRM| exact (td_localeSAU F _ m m' PR' (project _ XK))| apply (keep F _ m m' XK PR');
                            destruct MK as (ev & MK); do 23 (destruct MK as [_ MK]); exact (proj1 MK)
                          | exact XT]. }
    cbv beta. intros [[] d'] st' RNG' ms' (LE & PO). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.kill_postPSAU in PO. cbn [snd] in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2
                    & PR2 & PA2 & STK2 & DINV' & KFR & WMk).
    split; [exact LE|].
    exists (Z_to_bv 64 SAU_TD_ITAIL), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even SAU_TD_ITAIL); [| unfold SAU_TD_ITAIL; lia| reflexivity].
    split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
    split; [eapply (sprivSAU_presFA AI F K SPE (fun _ => False)); [exact SP| exact SPR'| exact PR2| intros a0' []]|].
    assert (PR3 : presFA AI F (winFSAU F SPE) m m'')
      by (eapply presFA_trans; [exact PR'| eapply presFA_weaken; [exact PR2| intros a0' []]]).
    split; [exact PR3|].
    split; [exact DINV'|].
    split; [| split; [exact (td_ekitSAU F _ m m'' PR3 (td_globcSAU _ _ _ _ _ _ MI2) XK)
                     | first [exact (td_kf_allocSAU _ _ _ KFR)| exact (td_kg_allocSAU _ _ _ KFR)]]].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.td1_rel; fold e0; rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.hclear_rel. right. split; [subst e0; rewrite <- EKD; lia| right; exact KFR].
Qed.

End TDBodies.
