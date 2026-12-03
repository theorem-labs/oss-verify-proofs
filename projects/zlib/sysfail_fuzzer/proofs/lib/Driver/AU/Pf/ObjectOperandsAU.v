(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Strings.String Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
Import -(notations) DslBytes DslState DState.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Unset Lia Cache.

#[local] Notation kind_matches_u := DslRunD.kind_matches_u (only parsing).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ObjectModelAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA ASpPresSAU ArmReadLemA A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU ASpKitSSAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_VOP_run_ctx SAU_VOP_checks SAU_VOP_note_budget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_Vkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Module PLm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Module PFm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.
Module PLNm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.
Module KFm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2 dsl_u32_specA_r2 dsl_u8_specA_r2_proof dsl_u32_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitBSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require FpKitA.
Section ObjShort.
Context {rc : runConstT}.
Import MState USpTac FpKitA.
#[local] Notation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF (only parsing).
#[local] Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint (only parsing).
Local Open Scope Z_scope.

Local Lemma obj_short_entrySAU : forall (F : actxA) (K : spconstSAU) (SPE : Z)
  (RNG : footprint) (c : vmc) (payload : list byte) (m : word -> option byte)
  (FR : bvmap 5 word) (fc : bv 32)
  (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
  spctx_okSAU F K SPE -> fpA F RNG -> vop_ctxSAU F RNG c payload m ->
  0 <= mv_pc c -> mv_frame_end c - mv_pc c < 14 ->
  evtF psegsAUS RNG
    (fun ms => exists y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31,
      ms = MS (lregsSAU F SPE y1 y5 y6 y7 y10 (wz AddrAUS.d___str__21)
               y12 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31)
              FR (wz SAU_K_NOTE_FAIL) fc None m (seg_rom psegsAUS))
    (MS (lregsSAU F SPE x1 x5 x6 x7 (wz SAU_V_OBJ) (wz SAU_VOP_TABLE) (wz 6)
         x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
        FR (wz SAU_V_OBJ) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros SP FP CTX PC0 SHORT.
  destruct CTX as (VI & VB & AL & VC & WF & MI & RV & RO & LEN & CUR & FE & REST).
  pose proof (wf_pc _ WF) as R1. pose proof (wf_frame_end _ WF) as R2.
  unfold zu64 in R1, R2. unfold VSIZE in *.
  unfold lregsSAU, SAU_V_OBJ, SAU_K_NOTE_FAIL, SAU_VOP_TABLE.
  remember (V_A F) as V in *. vat_open VC.

  do 12 first
    [ lazymatch goal with
      | |- ExecF.evtF _ _ _ (MS _ _ ?pc _ _ _ _) =>
          unify pc (wz SAU_K_NOTE_FAIL);
          apply ExecF.evtF_done; do 18 eexists; reflexivity
      end
    | brF_f B | brF_t B | zstep ].
Qed.

End ObjShort.

Local Lemma obj_read_disjointSAU : forall (fr sp a n : Z),
  fr + 2048 <= sp - 48 ->
  (sp + 24 <= a \/ ((a + n <= fr + 32 \/ fr + 680 <= a) /\ a + n <= fr + 2048)) ->
  disjoint_from [(fr + 32 + 16, fr + 32 + 24); (sp - 48, sp); (sp, sp + 24)] a n.
Proof.
  intros fr sp a n GAP [ABOVE | [[HEAD|TAIL] TOP]];
    cbn [disjoint_from fst snd].
  - split; [right; lia|]. split; [right; lia|]. split; [right; exact ABOVE|exact I].
  - split; [left; lia|]. split; [left; lia|]. split; [left; lia|exact I].
  - split; [right; lia|]. split; [left; lia|]. split; [left; lia|exact I].
Qed.

Local Lemma obj_reads_privateSAU {rc : runConstT} : forall F K SPE s sv m mn,
  let W := [(V_A F + 16, V_A F + 24); (ac_sp F - 48, ac_sp F);
            (ac_sp F, ac_sp F + Z.of_nat SAU_SCR_N)] in
  spctx_okSAU F K SPE -> sprivSAU F SPE s sv m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m mn ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m mn -> win_amem W ->
  sprivSAU F SPE s sv mn.
Proof.
  intros F K SPE s sv m mn W SP PR MU WM WIN.
  close_ctxSAU F K SPE SP.
  assert (Gap : ac_fr F + 2048 <= ac_sp F - 48).
  { clear - FKF ALO ALS AL. unfold ARM_STACK_A in ALS. lia. }
  assert (SaveStart : ac_sp F + 24 <= SPE - 104) by (clear - CS; lia).
  assert (StackBase : 0 <= ac_sp F) by (clear - F0 Gap; lia).
  assert (ImageBelow : AddrAUS.img_hi <= ac_sp F).
  { clear - VIM Gap. unfold V_A, SAU_V_OFF in VIM. lia. }
  assert (ShBand : SHB <= shadow_of (ac_fr F) /\
                   shadow_of (ac_fr F) + 140 <= HIGHMEM_LO).
  { clear - F0 Gap AAB AB47. rewrite shadow_of_div.
    pose proof (div8_bounds (ac_fr F)). unfold SHB, HIGHMEM_LO. split; lia. }
  clear - W PR MU WM WIN Gap SaveStart StackBase ImageBelow ShBand S47.
  assert (Keep : forall a cs, rw_cells psegsAUS m a cs ->
      (ac_sp F + 24 <= a \/
       ((a + Z.of_nat (cells_size cs) <= ac_fr F + 32 \/ ac_fr F + 680 <= a) /\
         a + Z.of_nat (cells_size cs) <= ac_fr F + 2048)) -> rw_cells psegsAUS mn a cs).
  { intros a cs R BAND. eapply rw_cells_munchD; [exact R|exact MU|].
    exact (obj_read_disjointSAU (ac_fr F) (ac_sp F) a (Z.of_nat (cells_size cs)) Gap BAND). }
  assert (KeepShadow : forall a cs, rw_cells psegsAUS m a cs ->
      shadow_of (ac_fr F) <= a ->
      a + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 140 -> rw_cells psegsAUS mn a cs).
  { intros a cs R LO HI. eapply rw_cells_munchD; [exact R|exact MU|].
    apply disjoint_from_band; [exact WIN|exact (Z.le_trans _ _ _ (proj1 ShBand) LO)|exact (Z.le_trans _ _ _ HI (proj2 ShBand))]. }
  destruct PR as (_ & S2 & (j3 & S3) & S4 & (j5 & S5) & S6 & FK & SZ & ST & SW).
  destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j4 & K4) & K5 & K6 & K7).
  assert (SFn : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS mn (ac_sp F) SPE)
    by (eapply A_dkitF.stk_wmonoA; [exact ST|exact ImageBelow|exact WM]).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_split psegsAUS mn (ac_sp F)
    (ac_sp F + 24) SPE SFn ltac:(clear - SaveStart; lia))) as ST24.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_carve psegsAUS mn (ac_sp F)
    (ac_sp F + 24) 24 ST24 ltac:(clear - F; cbn; lia)) as [_ [junk Rj]].
  replace (ac_sp F + 24 - Z.of_nat 24) with (ac_sp F) in Rj by (clear - F; lia).
  unfold sprivSAU, fkprivSAU. split; [exists junk; exact Rj|].
  split; [eapply Keep; [exact S2|left; apply Z.le_refl]|].
  split; [exists j3; eapply Keep; [exact S3|left; change (ac_sp F + 24 <= ac_sp F + 288); clear - F; lia]|].
  split; [eapply Keep; [exact S4|left; change (ac_sp F + 24 <= ac_sp F + 312); clear - F; lia]|].
  split; [exists j5; eapply Keep; [exact S5|left; change (ac_sp F + 24 <= ac_sp F + 320); clear - F; lia]|].
  split; [eapply Keep; [exact S6|left; exact SaveStart]|].
  split.
  - split; [eapply Keep; [exact K1|right; change ((ac_fr F + 24 <= ac_fr F + 32 \/ ac_fr F + 680 <= ac_fr F) /\ ac_fr F + 24 <= ac_fr F + 2048); clear - F; split; [left; lia|lia]]|].
    let tail_cell h n := eapply Keep; [exact h|right;
      lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with n end;
      clear - F; cbv delta [SAU_TR_MID SAU_TR_LINE SAU_TR_RZ SAU_TR_FLAGW]; split; [right; lia|lia]] in
    split; [exists j2; tail_cell K2 constr:(136%Z)|]; split; [exists ln; tail_cell K3 constr:(240%Z)|];
    split; [exists j4; tail_cell K4 constr:(984%Z)|]; split; [tail_cell K5 constr:(8%Z)|]; split;
    [ eapply KeepShadow; [exact K6|apply Z.le_refl|change (shadow_of (ac_fr F) + 4 <= shadow_of (ac_fr F) + 140); clear - F; lia]
    | eapply KeepShadow; [exact K7|change (shadow_of (ac_fr F) <= shadow_of (ac_fr F) + 85); clear - F; lia|
      change (shadow_of (ac_fr F) + 85 + 55 <= shadow_of (ac_fr F) + 140); clear - F; lia] ].
  - split; [eapply shz0_munch_band; [exact SZ|exact MU|exact WIN|exact StackBase|clear - SaveStart; lia|clear - S47; lia]|].
    split; [exact SFn|unfold shw in SW |- *; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wr_at_transport; eassumption].
Qed.

Section ObjShortClose.
  Context {rc : runConstT}.

  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  #[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
  #[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.

  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).

  #[local] Abbreviation MINV := (MemInvA librep hp AI).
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

  Hypothesis HVNOTE : VOP_note_callerSAU librep hp AI.

Import MState Arr USpTac FpKitA.
Local Open Scope Z_scope.
Local Ltac obj_mismatch_pc :=
  lazymatch goal with |- ExecF.evtF ?g ?r ?q (MS ?rs ?fr ?pc ?fc ?rv ?m ?rom) =>
    let n := eval vm_compute in (bv_unsigned pc) in
    tryif StepF.is_closed_lits n then
      let resumed := constr:(ExecF.evtF g r q (MS rs fr (wz n) fc rv m rom)) in
      first [change resumed | cut resumed; [let H := fresh in intro H;
        exact (eq_rect (wz n) (fun k : word => ExecF.evtF g r q (MS rs fr k fc rv m rom)) H pc (MState.Z_to_bv_bv_unsigned pc))|idtac]]
    else fail 0 "OBJ OPEN RETURN PC" end.
Local Lemma obj_operands_negativeSAU : forall
  (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : ExecF.footprint)
  (d : DS) (st : PStateA) (m : word -> option byte) (c : vmc)
  (s : trslotsSAU) (sv : svregsSAU) (FR : bvmap 5 word) (fc : bv 32)
  (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
  spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c ->
  sprivSAU F SPE s sv m -> slots_invSAU F K s -> dconstSAU K d ->
  14 <= mv_frame_end c - mv_pc c ->
  let p := mv_pc c in let vA := V_A F in let sp := ac_sp F in
  let payload := to_bytes (d_prog d) in
  let slot := USpTac.zbyte_at payload p in
  let scratch := [(sp, sp + Z.of_nat SAU_SCR_N)] in
  let whole := [(vA+16,vA+24); (sp-48,sp); (sp,sp+Z.of_nat SAU_SCR_N)] in
  let reach := ExecF.evtF psegsAUS RNG in
  let rom := seg_rom psegsAUS in
  let read := fun (byte_call : bool) (v : vmc) (next : machine_state -> Prop)
                  (start : machine_state) =>
    reach (fun call => exists (b : word -> option byte)
      (ra r3 r4 r5 r6 r7 r8 r9 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21
       r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 : word),
      call = MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra (wz sp)
        r3 r4 r5 r6 r7 r8 r9 (wz vA) r11 r12 r13 r14 r15 r16 r17 r18 r19 r20
        r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31)
        FR (wz (if byte_call then dsl_u8_specA_r2.A_DSL_U8F
                             else dsl_u32_specA_r2.A_DSL_U32)) fc None b rom /\
      VAT psegsAUS b vA v /\
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch scratch (ms_mem start) b /\
      reach (fun ret =>
        (if byte_call then dsl_u8_specA_r2.dsl_u8_postA
            r3 r4 r5 r6 r7 r8 r9 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31
            FR fc ra sp vA v payload (ac_lo F) b ret
          else dsl_u32_specA_r2.dsl_u32_postA
            r3 r4 r5 r6 r7 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31
            FR fc ra sp vA v payload (ac_lo F) b ret) /\ next ret) call) start in
  let ready := fun (b : word -> option byte) =>
    MemInvAc librep hp AI F RNG (sd_pc d (p+14)) st b (set_pc c (p+14)) /\
    sprivSAU F SPE s sv b /\ presFA AI F (winFSAU F SPE) m b /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch whole m b /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m b in
  let fifth := fun ret => exists (mn : word -> option byte)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    ret = MS (lregsSAU F SPE y1 y5 y6 y7 (wz (U_u32.u32_val (set_pc c (p+10)) payload))
      y11 y12 y13 y14 y15 y16 y17 (wz (USpTac.zbyte_at payload (p+1))) (wz slot)
      (wz (U_u32.u32_val (set_pc c (p+2)) payload)) y28 y29 y30 y31)
      FR (wz (SAU_V_OBJ+344)) fc None mn rom /\
    (exists cs, rw_cells psegsAUS mn sp cs /\ cells_size cs = SAU_SCR_N /\
      cell_at cs 16%nat = Some (C8 (wz (U_u32.u32_val (set_pc c (p+6)) payload)))) in
  let range_note := fun ms => exists (b : word -> option byte)
    (y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31 : word),
    ms = MS (lregsSAU F SPE (wz SAU_FAIL_TAIL) y5 y6 y7 (wz vA)
          (wz AddrAUS.d___str__22) (wz slot) y13 y14 y15 y16 y17
          y20 y22 y24 y28 y29 y30 y31) FR (wz SAU_DSL_VNOTE) fc None b rom /\
    ready b in
  let dead_note := fun ms => exists (b : word -> option byte)
    (y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31 : word),
    ms = MS (lregsSAU F SPE (wz SAU_FAIL_TAIL) y5 y6 y7 (wz vA)
          (wz AddrAUS.d___str__23) (wz slot) y13 y14 y15 y16 y17
          y20 y22 y24 y28 y29 y30 y31) FR (wz SAU_DSL_VNOTE) fc None b rom /\
    ready b in
  let mismatch_note := fun (hk : Z) ms => exists (mr : word -> option byte) (nr : Z) y5 y6 y7 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31,
        ms = MS (lregsSAU F SPE (wz nr) y5 y6 y7 (wz vA) (wz AddrAUS.d___str__24) (wz slot)
           (wz (USpTac.zbyte_at payload (p+1))) (wz hk) y15 y16 y17 y20 y22 y24 y28 y29 y30 y31) FR (wz SAU_DSL_VNOTE) fc None mr rom /\
        (let regs := fun (a1 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a28 a29 a30 a31 : word) =>
          lregsSAU F SPE a1 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 y20 y22 y24 a28 a29 a30 a31 in
         forall (rng : ExecF.footprint) (fr : bvmap 5 word) (fc' : bv 32) (mem' : word -> option byte)
                (a1 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a28 a29 a30 a31 : word),
           ExecF.evtF psegsAUS rng (fun done =>
             exists b1 b5 b6 b7 b10 b11 b12 b13 b14 b15 b16 b17 b28 b29 b30 b31,
             done = MS (regs b1 b5 b6 b7 b10 b11 b12 b13 b14 b15 b16 b17 b28 b29 b30 b31)
                       fr (wz SAU_FAIL_TAIL) fc' None mem' (seg_rom psegsAUS))
             (MS (regs a1 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a28 a29 a30 a31)
                 fr (MState.ret_pc (wz nr)) fc' None mem' (seg_rom psegsAUS))) /\
    ready mr in
  read true c
    (read true (set_pc c (p+1))
      (read false (set_pc c (p+2))
        (read false (set_pc c (p+6))
          (read false (set_pc c (p+10)) (fun ret => ready (ms_mem ret) /\ fifth ret /\
            (16 <= slot -> reach (fun ms => range_note ms /\
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch scratch
                  (ms_mem ret) (ms_mem ms)) ret) /\
            (forall deadptr deadlen, 0 <= slot < 16 -> nth_error (mv_h c) (Z.to_nat slot) = Some (0,deadptr,deadlen) -> reach (fun ms => dead_note ms /\
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch scratch
                  (ms_mem ret) (ms_mem ms)) ret) /\
            (forall hk rowptr rowlen, 0 <= slot < 16 -> nth_error (mv_h c) (Z.to_nat slot) = Some (hk,rowptr,rowlen) -> hk <> 0 -> DslRunD.kind_matches_u hk (USpTac.zbyte_at payload (p+1)) = false -> reach (fun ms => mismatch_note hk ms /\
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch scratch
                  (ms_mem ret) (ms_mem ms)) ret))))))
    (MS (lregsSAU F SPE x1 x5 x6 x7 (wz SAU_V_OBJ) (wz SAU_VOP_TABLE) (wz 6)
           x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
       FR (wz SAU_V_OBJ) fc None m rom).
Proof.
  intros F K SPE RNG d st m c s sv FR fc x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31
    SP FP MC PR SL DC AV.
  intros p vA sp payload slot scratch whole reach rom read ready fifth range_note dead_note mismatch_note.
  pose proof MC as M0. apply MemInvAc_iff in M0. destruct M0 as (LA & LBL & errv & MO).
  pose proof MO as (VAT0 & REL & WF & _).
  pose proof REL as (_ & LEN0 & PC0 & _ & FE0 & _).
  pose proof (vw_cur _ WF) as CUR0.
  assert (LP : 0 < zlength (d_prog d)) by lia.
  destruct (vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MC LP) as [CTX _].
  clear LEN0. destruct CTX as (VI & VB & ALN & V0 & VCWF & MI0 & VR & RO0 & LEN & CUR & FE & PSZ & PAM & PFR & PFS & SEP & SAP & Vzero & VSR & VAP & SHB0 & PPO & PPB & SFR).
  close_ctxSAU F K SPE SP.
  assert (GOTend : A_SHGOT + 8 <= AddrAUS.img_hi) by (vm_compute; congruence).
  assert (VARend : A_SHVAR + 8 <= AddrAUS.img_hi) by (vm_compute; congruence).
  assert (V47 : V_A F + VSIZE <= 2^47) by (unfold amem_rng, SHB, SAU_V_SIZE, VSIZE in RV |- *; lia).
  assert (P47 : mv_prog c + mv_prog_len c <= 2^47) by (unfold amem_rng, SHB in PAM; lia).
  pose proof FP as (RSTACK & _ & RIMG & _).
  destruct (ASpKitFSAU.frame_ctxSAU F K SPE RNG SP FP) as (_ & _ & RealFrame).
  assert (ScratchAccess : ExecF.rng RNG (ac_sp F) 24).
  { eapply ExecF.rng_sub; [exact RealFrame|lia|lia]. }
  pose proof (al_top_speSAU F K SPE SP) as ATop.
  pose proof (wf_pc _ VCWF) as RP. pose proof (wf_frame_end _ VCWF) as RF.
  unfold zu64 in RP, RF.
  assert (Vpos : 0 < V_A F) by (unfold V_A, SAU_V_OFF; lia).
  assert (WIN : win_amem whole).
  { unfold whole, vA, sp, SAU_SCR_N. constructor.
    - cbn [fst snd]. unfold amem_rng, SAU_V_SIZE in RV |- *. unfold SHB, HIGHMEM_LO in *; lia.
    - constructor; [cbn [fst snd]; unfold amem_rng, SHB, HIGHMEM_LO, ARM_STACK_A in *; lia|].
      constructor; [cbn [fst snd Z.of_nat]; unfold amem_rng, HIGHMEM_LO, ARM_STACK_A in *; lia|constructor]. }
  assert (READY : forall mn, VAT psegsAUS mn vA (set_pc c (p+14)) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS mn ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch whole m mn ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m mn -> ready mn).
  { intros mn VN MI MU WM. unfold ready. fold p vA sp whole.
    pose proof (minvc_to_runSAU librep hp AI F K SPE s sv RNG d st m c SP PR MC) as UP.
    apply MemInvAc_iff in UP. destruct UP as (lA & lB & er & UO).
    pose proof UO as (UV & UR & UW & UCH & USCR & UH & ULR & UC & USO & UPAY & UCFG & I1 & I2 & I3 & UERR & UCEL & UMI & UST & UAUX & URT & USZ & USW & UVZ & UG & UVH & UPEN & UEV & USYS & USB & UGZ).
  pose proof MO as (MV & MR & MW & MCH & MSCR & MHP & MLR & MAE & MSO & MPAY & MCFG & MB1 & MB2 & MB3 & MERR & MCEL & MMI & ST0 & MAUX & MRT & SZ0 & SW0 & MT).
    assert (DJ : forall a k, a+k <= ac_lo F -> (a+k <= V_A F \/ V_A F + SAU_V_SIZE <= a) -> disjoint_from whole a k).
    { intros a k B E. unfold whole, vA, sp. cbn [disjoint_from fst snd]. unfold ARM_STACK_A, SAU_V_SIZE, SAU_SCR_N in *; repeat split; try exact I; lia. }
    assert (DJI : forall a k, a+k <= V_A F -> disjoint_from whole a k).
    { intros a k B; apply DJ; [unfold SAU_V_SIZE in VLO; lia|left; lia]. }
    assert (S0 : scr_ivsA lA []) by (intros iv []).
    assert (WA : warmA (run_ctxSAU F) whole []).
    { assert (Veq : V_A (run_ctxSAU F) = V_A F) by reflexivity.
      assert (Lo : ac_lo (run_ctxSAU F) = ac_sp F + 128 - ARM_STACK_A) by reflexivity.
      assert (Hi : ac_sp (run_ctxSAU F) = ac_sp F + 128) by reflexivity.
      unfold whole, vA, sp. apply warmA_cons_V; rewrite ?Veq; try solve [cbv delta [SAU_V_SIZE]; lia].
      apply warmA_cons_stk; rewrite ?Lo, ?Hi; try solve [cbv delta [ARM_STACK_A]; lia].
      change (Z.of_nat SAU_SCR_N) with 24.
      apply warmA_cons_stk; rewrite ?Lo, ?Hi; try solve [cbv delta [ARM_STACK_A]; lia].
      apply warmA_nil. }
    pose proof (run_ctx_siteSAU F K SPE SP) as Usite.
    assert (STn : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS mn (ac_lo F) (ac_sp F)).
    { eapply A_dkitF.stk_wmonoA; [exact ST0|lia|exact WM]. }
    assert (STu : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS mn (ac_lo (run_ctxSAU F)) (ac_sp (run_ctxSAU F))).
    { eapply A_dkitF.stk_wmonoA; [exact UST|cbn [run_ctxSAU ac_lo]; lia|exact WM]. }
    assert (SZn : stk_shz0 psegsAUS mn (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *. eapply shz0_munch_band; [exact SZ0|exact MU|exact WIN| | | ]; unfold ARM_STACK_A in *; lia. }
    assert (SWn : stk_shw psegsAUS mn (ac_sp F) ARM_STACK_A).
    { unfold stk_shw, shw in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wr_at_transport; eassumption. }
    assert (SZU : stk_shz0 psegsAUS mn (ac_sp (run_ctxSAU F)) ARM_STACK_A).
    { unfold stk_shz0 in *. eapply shz0_munch_band; [exact USZ|exact MU|exact WIN| | | ]; cbn [run_ctxSAU ac_sp]; unfold ARM_STACK_A in *; lia. }
    assert (RL : vm_rel hp (ac_pay F) (ac_cfg F) (sd_pc d (p+14)) (set_pc c (p+14))) by (vm_rel_fromA REL).
    assert (WD : vm_wf (sd_pc d (p+14))) by (destruct WF; constructor; dvcbnA; unfold p in *; try assumption; lia).
    assert (Un : MemInvAc librep hp AI (run_ctxSAU F) RNG (sd_pc d (p+14)) st mn (set_pc c (p+14))).
    { eapply (minvc_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF (run_ctxSAU F) RNG d (sd_pc d (p+14)) st st m mn whole [] c (set_pc c (p+14)) lA lB er UO Usite MU WM WA S0 MI STu);
        try reflexivity; try exact SZU; try exact VN; try exact RL; try exact WD; try exact UGZ.
      - eapply stdout_file_munchA; [exact USO|exact MU|apply DJI|apply DJI]; unfold V_A, SAU_V_OFF; lia.
      - eapply scratch_okA_munchD; [exact USCR|reflexivity|exact MU|apply DJI|apply DJI|apply DJI|apply DJI|]; try (unfold V_A, SAU_V_OFF; lia).
        intros b Hb. assert (HbL : In b (ac_lb (run_ctxSAU F) ++ lA ++ lB)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
        pose proof (V_apart_blk AI (run_ctxSAU F) 0 RNG st lA lB m UH Usite b HbL) as HB.
        pose proof (blkA_range AI (ac_L (run_ctxSAU F)) RNG (psa_m st) (run_ctxSAU F) lA lB m b UH HbL) as (_ & _ & BA).
        apply DJ; [lia|exact HB].
      - eapply sys_cells_imgSAU; [exact USYS|exact MU|apply DJI; lia].
      - eapply sbufs_cellsA_img; [exact USB|exact MU|apply DJI; lia]. }
    split.
    { eapply (minvc_from_runSAU librep hp AI F K SPE RNG (sd_pc d (p+14)) st mn mn (set_pc c (p+14)) (ac_sp F));
        first [assumption|lia|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl]. }
    split.
    { exact (obj_reads_privateSAU F K SPE s sv m mn SP PR MU WM WIN). }
    split; [|exact (conj MU WM)].
    pose proof (presF_armA AI (run_ctxSAU F) RNG st lA lB m mn whole [] UH Usite MU WM WA S0) as HH.
    intros a HAL HA. apply HH; [exact HAL|exact (ASpKitBSAU.aclient_upSAU AI F K SPE a SP HA)]. }
  assert (Kmem : forall mn, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch whole m mn ->
    shbase_ok psegsAUS mn /\ shz0 psegsAUS mn vA VSIZE /\ shz psegsAUS mn (mv_prog c) (mv_prog_len c) /\
    u8ro psegsAUS mn (mv_prog c) payload).
  { intros mn MU. split.
    { assert (ImageCell : forall a, a + 8 <= AddrAUS.img_hi -> disjoint_from whole a 8).
      { intros a B. unfold whole, vA, sp. cbn [disjoint_from fst snd].
        clear - B VI VLO ALS. unfold ARM_STACK_A in ALS. unfold SAU_V_SIZE in VLO.
        repeat split; try exact I; left; lia. }
      destruct SHB0 as [GA GV]. split.
      - eapply rw_cells_munchD; [exact GA|exact MU|exact (ImageCell _ GOTend)].
      - eapply rw_cells_munchD; [exact GV|exact MU|exact (ImageCell _ VARend)]. }
    split; [eapply shz0_munch_band; [exact Vzero|exact MU|exact WIN|unfold vA; lia|unfold VSIZE; lia|unfold vA, VSIZE; unfold SAU_V_SIZE in *; lia]|].
    split; [apply shz0_shz; [lia|lia|]; eapply shz0_munch_band; [exact PSZ|exact MU|exact WIN|lia|lia|lia]|].
    eapply u8ro_transport; [exact RO0|exact MU|]. unfold whole, vA, sp, payload; cbn [disjoint_from fst snd]; unfold VSIZE, SAU_V_SIZE, ARM_STACK_A in *; repeat split; try exact I; lia. }
  assert (KeepV : forall mn mb v, VAT psegsAUS mn vA v ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch scratch mn mb -> VAT psegsAUS mb vA v).
  { intros mn mb v VV MU. eapply rw_cells_munchD; [exact VV|exact MU|rewrite vcells_size].
    unfold scratch, sp, vA. cbn [disjoint_from fst snd]. unfold VSIZE, SAU_V_SIZE, ARM_STACK_A in *; split; [left; lia|exact I]. }
  assert (P0 : U_u8.u8_pre vA c payload).
  { unfold U_u8.u8_pre. repeat first [assumption | split | lia]. }
  assert (Pset : forall q, p <= q <= mv_frame_end c -> U_u8.u8_pre vA (set_pc c q) payload).
  { intros q B. destruct P0 as (WFc & A & B0 & C0 & L & C & E & P & D).
    unfold U_u8.u8_pre. split; [destruct WFc; constructor; vmcbn; try assumption; unfold zu64, p in *; lia|].
    vmcbn; repeat first [assumption|split|lia]. }
  assert (Add8 : forall v, mv_pc v < mv_frame_end v -> U_u8.u8_pc v = mv_pc v + 1).
  { intros v H; unfold U_u8.u8_pc. destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); [reflexivity|lia]. }
  assert (Add32 : forall v, mv_pc v + 4 <= mv_frame_end v -> U_u32.u32_pc v payload = mv_pc v + 4).
  { intros v H. unfold U_u32.u32_pc, U_u32.u32_fun, U_u32.obyte.
    repeat match goal with |- context [if ?a <? ?b then _ else _] =>
      let E := fresh in assert (E : (a <? b) = true) by (apply Z.ltb_lt; lia); rewrite E; cbn [snd] end. lia. }
  pose proof (USpTac.zbyte_at_range payload p) as SLOT; fold slot in SLOT.
  assert (LowBound : 0 <= U_u32.u32_val (set_pc c (p+6)) payload < 2^32).
  { apply (proj1 (U_u32.u32_bounds (mv_frame_end (set_pc c (p+6))) payload
                  (mv_pc (set_pc c (p+6))) ltac:(vmcbn; unfold p; lia))). }
  pose proof (proj1 PR) as [junk CH]. unfold SAU_SCR_N in CH.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl whole m) as Wsum.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl psegsAUS m) as Wmon.
  assert (STK0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m (ac_lo F) (ac_sp F)) by (destruct MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST0 & _); exact ST0).
  assert (STKmore : forall b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m b -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS b (ac_lo F) sp).
  { intros b Hm; eapply A_dkitF.stk_wmonoA; [exact STK0|lia|exact Hm]. }
  unfold whole, SAU_SCR_N in Wsum.
  pose proof V0 as RAW. vat_open RAW.
  unfold lregsSAU, SAU_V_OBJ, SAU_VOP_TABLE.
  fold vA in RAW, VLO, Vpos, V0, VR, RV, VSR, ALN, VB, VI |- *. fold sp in CH, STK0 |- *.
  unfold VSIZE in VB, VR.
  let seek := ltac:(fun target =>
    lazymatch goal with |- ExecF.evtF ?segs ?rng ?post (MS ?r ?fr ?pc ?fc ?rv ?m ?rom) =>
      lazymatch pc with Z_to_bv _ _ => idtac | _ =>
        let n := eval vm_compute in (bv_unsigned pc) in
        tryif OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.is_closed_lits n then
          let resumed := constr:(ExecF.evtF segs rng post (MS r fr (Z_to_bv 64 n) fc rv m rom)) in
          first [change resumed | cut resumed;
            [let H := fresh in intro H; exact (eq_rect (Z_to_bv 64 n)
              (fun ip : word => ExecF.evtF segs rng post (MS r fr ip fc rv m rom))
              H pc (MState.Z_to_bv_bv_unsigned pc)) | idtac]]
        else fail 1 "object reader: return PC is not closed"
      end end;
    let rec go n :=
      lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ ?k _ _ _ _) =>
        tryif unify k (wz target) then idtac
        else lazymatch n with S ?n' =>
          first [let B := fresh in brF_f B | let B := fresh in brF_t B | StepF.step; zsimp
                | fail 2 "object reader: no next step, fuel remaining" n];
          repeat first [progress rewrite USpTac.sx32_small by lia |
                        progress rewrite USpTac.zext32_small by lia]; go n'
        | O => fail 2 "object reader: target not reached" end
      end in go 32%nat) in
  let one := ltac:(fun v endoff site spec =>
    lazymatch goal with |- read _ _ _ (MS _ _ _ _ _ ?orig _) =>
      let Trace := fresh in pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl scratch orig) as Trace;
      unfold scratch, SAU_SCR_N in Trace;
      unfold read at 1; cbv beta; unfold reach at 1;
      lazymatch goal with |- ExecF.evtF _ _ ?Q _ => let Hold := fresh in set (Hold := Q); seek site;
        idtac;
        lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mb _) =>
          let VC := fresh in assert (VC : VAT psegsAUS mb vA v) by (first [assumption|eapply KeepV; [exact V0|exact Trace]]);
          let G := fresh in let SZ := fresh in let SH := fresh in let RO := fresh in destruct (Kmem mb Wsum) as (G & SZ & SH & RO);
          apply ExecF.evtF_done; unfold Hold; cbv beta iota;
          do 30 eexists; split; [reflexivity|]; split; [exact VC|]; split; [exact Trace|]; clear Trace;
          idtac;
          eapply ExecF.evtF_mono;
          [ eapply (spec RNG sp vA v payload (ac_lo F) mb FR fc);
            first [assumption | solve [apply STKmore; exact Wmon] | solve [apply Pset; unfold p in *; lia]
                  | solve [change VSIZE with SAU_V_SIZE; assumption] | solve_rng
                  | solve [vmcbn; assumption]
                  | solve [right; vmcbn; unfold sp, VSIZE, SAU_V_SIZE, ARM_STACK_A in *; lia]
                  | solve [vmcbn; unfold sp, VSIZE, SAU_V_SIZE, ARM_STACK_A in *; lia]
                  | lazymatch goal with |- ?obligation =>
                      let rec report t := lazymatch t with
                        | ?f ?arg => report f
                        | _ => fail 2 "object reader: unmet precondition head" t "after offset" endoff
                        end in report obligation end ]
          | let r := fresh in let post := fresh in intros r post; split; [exact post|];
            let E := fresh in let mu := fresh in let wm := fresh in let MI := fresh in let VC' := fresh in
            destruct_exs post; destruct post as (E & mu & wm & MI & VC' & _); subst r;
            cbn [ms_mem] in *; lazymatch type of mu with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch _ _ ?mn =>
              try clear RAW; clear VC;
              lazymatch type of CH with rw_cells _ ?old ?a ?cs =>
                let Cnext := fresh in assert (Cnext : rw_cells psegsAUS mn a cs) by
                  (eapply rw_cells_munchD; [exact CH|exact mu|];
                   cbn [disjoint_from fst snd]; unfold sp, vA, VSIZE, SAU_V_SIZE, ARM_STACK_A in *;
                   split; [right; lia|split; [right; lia|exact I]]);
                clear CH; rename Cnext into CH; idtac end;
              transport_after_call psegsAUS mb mn mu wm; clear mu wm;
              let Epc := fresh in
              first [assert (Epc : U_u8.u8_pc v = p+endoff) by (rewrite Add8; vmcbn; unfold p; lia); rewrite Epc in VC'
                    |assert (Epc : U_u32.u32_pc v payload = p+endoff) by (rewrite Add32; vmcbn; unfold p; lia); rewrite Epc in VC'];
              change (VAT psegsAUS mn vA (set_pc c (p+endoff))) in VC';
              clear V0; rename VC' into V0;
              pose proof V0 as RAW; vat_open RAW;
              cbv beta; try unfold U_u8.u8_val;
              repeat match goal with |- context [if ?pc <? mv_frame_end ?vv then _ else _] =>
                let Hp := fresh in assert (Hp : (pc <? mv_frame_end vv) = true) by (apply Z.ltb_lt; vmcbn; unfold p; lia); rewrite Hp end;
              try fold p payload slot; idtac
            end ]
        end
      end
    end) in
  let u8 := constr:(@dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof rc) in
  let u32 := constr:(@dsl_u32_specA_r2_proof.dsl_u32_specA_r2_proof rc u8) in
  one c constr:(1) dsl_u8_specA_r2.A_DSL_U8F u8;
  one constr:(set_pc c (p+1)) constr:(2) dsl_u8_specA_r2.A_DSL_U8F u8;
  one constr:(set_pc c (p+2)) constr:(6) dsl_u32_specA_r2.A_DSL_U32 u32;
  one constr:(set_pc c (p+6)) constr:(10) dsl_u32_specA_r2.A_DSL_U32 u32;
  one constr:(set_pc c (p+10)) constr:(14) dsl_u32_specA_r2.A_DSL_U32 u32;
  split; [apply READY; assumption|]; split;
  [ unfold fifth; do 16 eexists; split;
    [ lazymatch goal with |- MS _ _ ?pc _ _ _ _ = MS _ _ ?want _ _ _ _ =>
        let P := fresh in assert (P : pc = want) by
          (transitivity (wz (bv_unsigned pc)); [symmetry; apply MState.Z_to_bv_bv_unsigned | vm_compute; reflexivity]);
        try rewrite P; first [reflexivity | unfold lregsSAU; reflexivity]
      end
    | eexists; split; [exact CH|]; split; reflexivity ]
  | idtac ]; split; [ intros OUT;
  lazymatch goal with |- reach _ (MS _ _ _ _ _ ?mr _) =>
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl scratch mr) as Trace;
    unfold scratch, SAU_SCR_N in Trace; unfold reach;
    lazymatch goal with |- ExecF.evtF _ _ ?q _ => let Q := fresh in set (Q := q);
      seek SAU_DSL_VNOTE; apply ExecF.evtF_done; unfold Q; cbv beta; split;
      [unfold range_note; do 16 eexists; split; [reflexivity|apply READY; [eapply KeepV; [exact V0|exact Trace]|assumption|exact Wsum|exact Wmon]]|exact Trace]
    end end | idtac ].

  lazymatch goal with |- (forall ptr len : Z, _ -> _ -> reach _ ?last) /\ _ =>
    assert (Selected : forall (hk rowptr rowlen : Z), 0 <= slot < 16 ->
      nth_error (mv_h c) (Z.to_nat slot) = Some (hk,rowptr,rowlen) ->
      forall linePost : machine_state -> Prop,
        ((hk = 0 /\ linePost = dead_note) \/
         (hk <> 0 /\ DslRunD.kind_matches_u hk (USpTac.zbyte_at payload (p+1)) = false /\
          linePost = mismatch_note hk)) ->
        reach (fun ms => linePost ms /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch
          scratch (ms_mem last) (ms_mem ms)) last)
  end.
  { intros hk rowptr rowlen IsDeadSlot Entry linePost Mode.
  unfold reach. lazymatch goal with |- ExecF.evtF _ _ ?q (MS _ _ _ _ _ ?mr _) =>
    set (Note := q); tryif is_var mr then rename mr into mn5 else set (mn5 := mr) in * end.
  set (kind := USpTac.zbyte_at payload (p+1)).
  set (count := U_u32.u32_val (set_pc c (p+2)) payload).
  set (low := U_u32.u32_val (set_pc c (p+6)) payload).
  set (high := U_u32.u32_val (set_pc c (p+10)) payload).
  pose proof (proj1 (Forall_forall _ _) (wf_h c VCWF) _ (nth_error_In _ _ Entry)) as RowWF.
  change (zi31 hk /\ zu64 rowptr /\ zu64 rowlen) in RowWF. destruct RowWF as (HK & HP & HN).
  unfold zi31 in HK.
  assert (StartAt : forall (a1 a5 a6 a7 a11 a12 a13 a14 a15 a16 a17 a28 a29 a30 a31 : word),
       ExecF.evtF psegsAUS RNG Note (MS (lregsSAU F SPE a1 a5 a6 a7 (wz high) a11 a12 a13 a14 a15 a16 a17
         (wz kind) (wz slot) (wz count) a28 a29 a30 a31) FR (wz (SAU_V_OBJ+344)) fc None mn5 rom)).
  { intros a1 a5 a6 a7 a11 a12 a13 a14 a15 a16 a17 a28 a29 a30 a31.
  destruct (Kmem mn5 Wsum) as (sb5 & sz5 & sh5 & ro5).
  fold low in LowBound.
  assert (VSP : vA + VSIZE <= ac_sp F - 48) by (unfold vA; change VSIZE with SAU_V_SIZE; unfold ARM_STACK_A in ALS; lia).
  unfold sp in CH. unfold rom.

  lazymatch type of CH with rw_cells _ _ _ ?cs =>
    let at16 := Step.eval_cell_at cs constr:(16%nat) in
    lazymatch at16 with Some ?cl =>
      pose proof (Step.rw_cells_read psegsAUS mn5 (ac_sp F) cs 16%nat cl CH eq_refl) as RdLow;
      let ed := fresh in let ln := fresh in let hs := fresh in let tail := fresh in
      let pre := fresh in let post := fresh in
      assert (OnlyLow : rw_cells psegsAUS mn5 (ac_sp F + 16) [cl]) by
        (destruct (cell_at_split cs 16%nat cl cl eq_refl) as (pre & post & ed & ln & _);
         pose proof CH as hs; rewrite ed in hs;
         destruct (proj1 (Startup_kit.rw_cells_app psegsAUS mn5 (ac_sp F) pre (cl :: post)) hs) as [_ tail];
         rewrite ln in tail;
         change (rw_cells psegsAUS mn5 (ac_sp F + 16) ([cl] ++ post)) in tail;
         exact (proj1 (proj1 (Startup_kit.rw_cells_app psegsAUS mn5 (ac_sp F + 16) [cl] post) tail)))
    end end.
  let C := lazymatch type of CH with rw_cells _ _ _ ?cs => cs end in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_of_rw_cells psegsAUS mn5 (ac_sp F) C CH) as ScratchStack.
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS mn5 (ac_sp F) (ac_sp F+24)) in ScratchStack.
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_split psegsAUS mn5 (ac_sp F) (ac_sp F+16)
    (ac_sp F+24) ScratchStack ltac:(lia))) as ScratchPrefix.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_carve psegsAUS mn5 (ac_sp F) (ac_sp F+16) 16
    ScratchPrefix ltac:(change (ac_sp F <= ac_sp F+16-16); lia)) as [_ [freebytes PrefixCells]].
  replace (ac_sp F+16-Z.of_nat 16) with (ac_sp F) in PrefixCells by lia.
  assert (Scratch : rw_cells psegsAUS mn5 (ac_sp F) [CB 16 freebytes; C8 (wz low)]).
  { apply (proj2 (Startup_kit.rw_cells_app psegsAUS mn5 (ac_sp F) [CB 16 freebytes] [C8 (wz low)])).
    exact (conj PrefixCells OnlyLow). }
  unfold lregsSAU. fold vA.
  pose proof (wf_h_len c VCWF) as Hlen.
  pose proof (proj1 (VAT_hsplit psegsAUS mn5 vA (set_pc c (p+14)) Hlen) V0) as (_ & VH & _).
  cbn [mv_h set_pc] in VH.
  destruct (Arr.nth_error_split _ _ _ Entry) as (pre & post & Hs & Lp). rewrite Hs in VH.
  apply (proj1 (hcells_split3 psegsAUS mn5 (vA+192) pre (hk,rowptr,rowlen) post)) in VH.
  destruct VH as (_ & EH & _). rewrite Lp, Z2Nat.id in EH by lia. unfold hcell in EH.
  set (Haddr := vA + 192 + 24*slot) in EH.
  assert (HaBounds : vA+192 <= Haddr /\ Haddr+24 <= vA+576) by (clear - IsDeadSlot; unfold Haddr; lia).
  assert (HaAl : Haddr mod 8 = 0) by (unfold Haddr; Z.div_mod_to_equations; lia).
  assert (N81 : nshz vA 648 = 81%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
  unfold shz0 in sz5. change (u8ro psegsAUS mn5 (shadow_of vA) (repeat (Z_to_bv 8 0) (nshz vA 648))) in sz5.
  rewrite N81 in sz5. unfold shadow_of in sz5.
  change (ExecF.rng RNG (shadow_of vA) (Z.of_nat (nshz vA 648))) in VSR.
  rewrite N81 in VSR. unfold shadow_of in VSR. change (Z.of_nat 81) with 81 in VSR.
  set (SBV := Z.shiftr vA 3 + SHB) in sz5, VSR.
  assert (Shade : Z.shiftr Haddr 3 + SHB = SBV+(24+3*slot)).
  { unfold Haddr, SBV. replace (vA+192+24*slot) with (vA+8*(24+3*slot)) by ring.
    rewrite ShadowA.shr3_add by lia. ring. }
  assert (ShadowIndex : 0 <= 24 + 3 * slot < 81) by (clear - IsDeadSlot; lia).
  assert (ShadowNth : nth_error (repeat (Z_to_bv 8 0) 81%nat)
                       (Z.to_nat (24 + 3 * slot)) = Some (Z_to_bv 8 0)).
  { apply dsl_u8_specA_r2_proof.zeros_nth. clear - ShadowIndex; lia. }
  pose proof (Arr.u8ro_read psegsAUS mn5 SBV (repeat (Z_to_bv 8 0) 81%nat)
                (24 + 3 * slot) (Z_to_bv 8 0)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (SBV + (24 + 3 * slot)))
                sz5 ShadowNth (proj1 ShadowIndex) eq_refl) as RdShadow.
  destruct sb5 as [Got Var]. unfold A_SHGOT, A_SHVAR in Got, Var.
  pose proof (Step.rw_cells_read psegsAUS mn5 Haddr _ 0%nat (C4 (wz hk)) EH eq_refl) as RdKind.
  change (ov_read_bytes psegsAUS mn5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (Haddr+0)) 4 =
    Some (cbytes (C4 (wz hk)))) in RdKind. rewrite Z.add_0_r in RdKind.
  assert (KindAccess : ExecF.rng RNG Haddr 4) by (eapply ExecF.rng_sub; [exact VR|lia|lia]).
  assert (ShadowAccess : ExecF.rng RNG (SBV+(24+3*slot)) 1) by (eapply ExecF.rng_sub; [exact VSR|lia|lia]).
  assert (KindBound : 0 <= kind < 256) by apply USpTac.zbyte_at_range.
  assert (HighBound : 0 <= high < 2^32) by (apply (proj1 (U_u32.u32_bounds (mv_frame_end (set_pc c (p+10))) payload
          (mv_pc (set_pc c (p+10))) ltac:(vmcbn; unfold p in *; lia)))).
  change (vA+648 <= 2^47) in V47. change (0 < vA) in Vpos.
  assert (TableRange : 0 < vA+192 /\ vA+576 < 2^63) by (clear - V47 Vpos; lia).
  assert (RowRange : 0 < Haddr < 2^63) by (clear - HaBounds TableRange; lia).
  assert (ShadowRange : 0 <= SBV /\ SBV+81 < 2^63).
  { unfold SBV, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations; lia. }
  assert (OffsetRange : 0 <= 24*slot <= 360) by (clear - IsDeadSlot; lia).
  assert (ShaAlign : (vA+192) mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SlotCases : slot = 0 \/ slot = 1 \/ slot = 2 \/ slot = 3 \/
    slot = 4 \/ slot = 5 \/ slot = 6 \/ slot = 7 \/ slot = 8 \/ slot = 9 \/
    slot = 10 \/ slot = 11 \/ slot = 12 \/ slot = 13 \/ slot = 14 \/ slot = 15) by (clear - IsDeadSlot; lia).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl [(ac_sp F,ac_sp F+24)] mn5) as Writes.
  let arith := ltac:(first [congruence|lia|rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia]) in
  let reduce := ltac:(repeat first [progress rewrite USpTac.sx32_small by lia
                       | progress rewrite USpTac.zext32_small by lia
                       | progress rewrite USpTac.lxor_ones64 by lia
                       | progress rewrite USpTac.land7_mod8 by lia
                       | progress rewrite (USpTac.shl_mod64_small slot 5) by lia
                       | progress rewrite (USpTac.shl_mod64_small (slot+slot*2^1) 3) by lia
                       | progress rewrite (USpTac.shl_mod64_small (slot*2^1+slot) 3) by lia
                       | progress rewrite (USpTac.shl_mod64_small slot 3) by lia
                       | progress rewrite (USpTac.shl_mod64_small slot 1) by lia
                       | progress rewrite (USpTac.shl_mod64_small high 32) by lia
                       | progress rewrite Shade
                       | match goal with |- context [wz ?v] =>
                           tryif constr_eq v Haddr then fail 0 else
                             (lazymatch v with context [slot] => idtac end;
                              progress replace v with Haddr by (unfold Haddr; ring)) end]) in
  let per_slot := ltac:(fun D =>
    let rec check cases := lazymatch type of cases with
      | _ \/ _ => let E := fresh in let rest := fresh in destruct cases as [E|rest];
                  [rewrite E; vm_compute; first [reflexivity|split; congruence]|check rest]
      | _ => rewrite cases; vm_compute; first [reflexivity|split; congruence]
      end in check D) in
  let shared_guard := ltac:(fun test =>
    lazymatch test with bv_ltu (wz (?base + ?leftoff)) (wz ?rightoff) =>
      constr_eq leftoff rightoff;
      let O := fresh "RowDisplacement" in let R := fresh in
      first [assert (O : rightoff = 24 * slot) by
              (first [reflexivity | ring | clear - SlotCases; per_slot SlotCases]);
             assert (R : 0 <= rightoff < 4096) by (clear - O OffsetRange; rewrite O; lia); idtac
            |assert (R : 0 <= rightoff < 4096) by (clear - SlotCases; per_slot SlotCases);
             idtac];
      let Hb := fresh in assert (Hb : 0 < base < 2^63) by (clear - TableRange; change (0 < vA+192 < 2^63); lia);
      let L := fresh in let R64 := fresh in let B := fresh in
      assert (R64 : 0 <= rightoff < 2^64) by (clear - R; lia);
      assert (L : 0 <= base+leftoff < 2^64) by (clear - Hb R; lia);
      assert (B : test = false) by
        (rewrite bv_ltu_Z; rewrite (unsigned_lit _ L), (unsigned_lit _ R64);
         apply Z.ltb_ge; clear - Hb; lia);
      rewrite B; cbv iota; try rewrite O;
      idtac
    end) in
  let prove_obj_guard := ltac:(fun t => first [shared_guard t | let B := fresh in brF_f_by B arith | let B := fresh in brF_t_by B arith]) in
  let rec walk fuel :=
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ ?pc _ _ _ _) =>
      tryif unify pc (wz SAU_DSL_VNOTE) then idtac else
      lazymatch fuel with O => fail 1 "OBJ NOTE NOT REACHED" | S ?rest =>
        lazymatch pc with
        | if ?test then _ else _ =>
          reduce;
          lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ (if ?t then _ else _) _ _ _ _) =>
            first [prove_obj_guard t |
              destruct Mode as [[Zero Which]|[Live [Mismatch Which]]];
              [subst linePost; subst hk
              |subst linePost; fold kind in Mismatch;
               unfold DslRunD.kind_matches_u in Mismatch; apply Z.eqb_neq in Mismatch;
               rewrite DslBytes.m32_mod in Mismatch; change DslBytes.two32 with (2^32) in Mismatch;
               rewrite Z.mod_small in Mismatch by (clear - HK KindBound; lia);
               pose proof Mismatch as NE];
              reduce;
              lazymatch goal with
              | |- ExecF.evtF _ _ _ (MS _ _ (if ?test' then _ else _) _ _ _ _) => prove_obj_guard test'
              | _ => idtac end]
          | _ => idtac end
        | _ => first [StepF.step | reduce; StepF.step]; try zsimp
        end; walk rest end end in walk 40%nat.
  {
  lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mr _) =>
    apply ExecF.evtF_done; unfold Note; cbv beta iota; split;
    [unfold dead_note; do 16 eexists; split; [first [reflexivity|unfold lregsSAU; fold vA; reflexivity]|];
       apply READY; [eapply KeepV; [exact V0|exact Writes]|assumption|exact Wsum|exact Wmon]
    |exact Writes] end. }
  {
  lazymatch goal with |- ExecF.evtF _ _ _ (MS ?rs _ _ _ _ _ _) =>
    let project := ltac:(fun i => constr:(reg_get rs (Z_to_bv 5 i))) in
    let norm := ltac:(Step.simp_regs; first [reflexivity|
      repeat first [progress rewrite USpTac.sx32_small by lia
                   |progress rewrite USpTac.swrap32_id by lia
                   |progress rewrite USpTac.zext32_small by lia
                   |progress rewrite unsigned_lit by lia
                   |progress rewrite Z.mod_small by lia
                   |progress zsimp];
      first [reflexivity|f_equal; lia]]) in
    let check := ltac:(fun name i want =>
      let v := project i in assert (name : v = want) by norm) in
    let ra := project constr:(1%Z) in
    let value := open_constr:(_ : word) in
    assert (R1Read : ra = value) by (Step.simp_regs; reflexivity);
    let a := lazymatch type of R1Read with _ = ?v => v end in
    let d := eval vm_compute in (bv_unsigned a - AddrAUS.f_target_run) in
    lazymatch eval vm_compute in ((0 <=? d) && (d <? AddrAUS.fz_target_run))%bool with
    | true =>
      idtac d;
      assert (ReturnArg : ra = wz (AddrAUS.f_target_run + d)) by
        (rewrite R1Read; first [reflexivity|vm_compute;reflexivity])
    | _ => fail 1 "OBJ MISMATCH RETURN NOT A CLOSED IN-FUNCTION OFFSET"
    end;
    idtac; check VMArg constr:(10%Z) constr:(wz vA);
    idtac; check FormatArg constr:(11%Z) constr:(wz AddrAUS.d___str__24);
    idtac; check SlotArg constr:(12%Z) constr:(wz slot);
    idtac; check RequestedArg constr:(13%Z) constr:(wz kind);
    idtac; check ObservedArg constr:(14%Z) constr:(wz hk)
  end.
  lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mr _) =>
    apply ExecF.evtF_done; unfold Note; cbv beta iota; split; [unfold mismatch_note; cbv beta; exists mr|exact Writes]
  end.
  lazymatch type of ReturnArg with _ = wz ?target => exists target end.
  do 13 eexists; split.
  { unfold lregsSAU. fold vA kind.
    lazymatch goal with |- MS ?rl _ _ _ _ _ _ = MS ?rr _ _ _ _ _ _ =>
      assert (Regs : rl = rr) by
        (cbv beta iota delta [mkR]; repeat first [
          reflexivity |exact ReturnArg |exact VMArg |exact FormatArg |exact SlotArg
          |exact RequestedArg |exact ObservedArg
          |lazymatch goal with |- TNode _ _ _ = TNode _ _ _ => f_equal end
          |lazymatch goal with |- Some _ = Some _ => f_equal end]);
      rewrite Regs; reflexivity
    end. }
  split.
  { cbv zeta beta. intros rng' fr' fc' mem' r1 r5 r6 r7 r10 r11 r12 r13 r14 r15 r16 r17 r28 r29 r30 r31.
    lazymatch goal with |- ExecF.evtF _ _ ?P _ => set (ResumePost := P) end.
    unfold lregsSAU. obj_mismatch_pc.
    let rec resume n :=
      lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ ?k _ _ _ _) =>
        tryif unify k (wz SAU_FAIL_TAIL) then idtac
        else lazymatch n with
        | O => fail 1 "OBJ MISMATCH POST-NOTE FAIL TAIL NOT YET REACHED"
        | S ?n' => first [let B := fresh in brF_f_by B ltac:(congruence || lia)
                         |let B := fresh in brF_t_by B ltac:(congruence || lia)
                         |zstep; try zsimp]; resume n'
        end end in resume 12%nat.
    apply ExecF.evtF_done; unfold ResumePost; cbv beta iota. do 16 eexists.
    first [reflexivity|unfold lregsSAU; fold vA; reflexivity]. }
  apply READY; [eapply KeepV; [exact V0|exact Writes]|assumption|exact Wsum|exact Wmon]. }
  }
  lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ ?pc _ _ _ _) =>
    let P := fresh in assert (P : pc = wz (SAU_V_OBJ+344)) by
      (transitivity (wz (bv_unsigned pc)); [symmetry; apply MState.Z_to_bv_bv_unsigned | vm_compute; reflexivity]);
    try rewrite P; eapply StartAt end. }
  split.
  - intros ptr n InSlot Entry.
    exact (Selected 0 ptr n InSlot Entry dead_note (or_introl (conj eq_refl eq_refl))).
  - intros hk ptr n InSlot Entry Live Wrong.
    exact (Selected hk ptr n InSlot Entry (mismatch_note hk)
      (or_intror (conj Live (conj Wrong eq_refl)))).
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_Vchk_lib.
Local Lemma obj_short_fullSAU :
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
           (s : trslotsSAU) (sv : svregsSAU)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSAU F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE s sv m -> slots_invSAU F K s ->
      dconstSAU K d -> dinv d -> aroomSAU d -> frm0 fc ->
      1 <= d_pc d -> znth (d_prog d) (d_pc d - 1) = 6 ->
      x10 = wz (SAU_V_ENTRY 6) -> x11 = wz SAU_VOP_TABLE -> x12 = wz 6 ->
      d_fe d - d_pc d < 14 ->
      implMDA RNG ((ok <- vop_checkD psa_so set_so_psa TGT 6 ;; if ok then ret tt else chk_fail) d) st
        (vpostSAU librep hp AI F SPE RNG s sv m)
        (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
            FR (wz (SAU_V_ENTRY 6)) fc None m (seg_rom psegsAUS)).
Proof.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
      x20 x22 x24 x28 x29 x30 x31 FR fc SP FP (c & MCc) SPR SINV DC DI (NF & ROOM & NC)
      FRM PC SUB X10 X11 X12 SHORT.
    subst x10 x11 x12. change (SAU_V_ENTRY 6) with SAU_V_OBJ.
    assert (OB : d_out_bytes d + 239 < 2^63) by lia.
    pose proof MCc as MC. apply MemInvAc_iff in MC. destruct MC as (LA0 & LBL0 & errv0 & MO0).
    pose proof MO0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST0 & _ & _ & SZ0 & SW0 & _).
    pose proof MO0 as (_ & _ & WF0 & _).
    pose proof (vw_cur _ WF0) as (_ & PCFE & FEPROG).
    destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MCc ltac:(lia))
      as (CTX & REL0 & WFentry).
    pose proof REL0 as (_ & _ & EPC & _ & EFE & _).
    apply A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut.
    { exact (obj_short_entrySAU F K SPE RNG c _ m FR fc x1 x5 x6 x7 x13 x14 x15 x16 x17
        x20 x22 x24 x28 x29 x30 x31 SP FP CTX ltac:(lia) ltac:(lia)). }
    intros ms (j1 & j5 & j6 & j7 & j10 & j12 & j13 & j14 & j15 & j16 & j17 & j20 & j22 & j24 & j28 & j29 & j30 & j31 & ->).
    apply ExecF.evtF_done.
    assert (Pself : presFA AI F (winFSAU F SPE) m m) by apply presFA_refl.
    assert (NFn : d_n_fail d + 2 < 2^63) by lia.
  set (Qmid := fun (r : bool * DS) st' R' ms' => dconstSAU K (snd r) /\
         SAU_Vchk_lib.chk_midSAU librep hp AI F SPE RNG s sv m r st' R' ms').
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d st Qmid).
  2:{ intros v d' st' R' ms' (DC' & MID). eapply SAU_Vchk_lib.chk_finishSAU with (K:=K); eassumption. }

    unfold vop_checkD, fr_avail. apply ASpKitTDSAU.implMDA_pure_bindA.
    cbv beta zeta. cbn [fst snd].
    cbn [DslRun.DSL_VOP_DIGEST DslRun.DSL_VOP_COUNT DslRun.DSL_VOP_LAST
         DslRun.DSL_VOP_LIVE DslRun.DSL_VOP_SLOT DslRun.DSL_VOP_OBJ Z.eqb Pos.eqb].
    assert (SHORT14 : (14 <=? Z.to_N (d_fe d - d_pc d))%N = false)
      by (apply N.leb_gt; lia).
    rewrite SHORT14. cbn [negb].
    apply A_zallocA.implMDA_prefix. eapply trSAU_Nfail. apply ExecF.evtF_done.
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d st
               (fun r st1 R1 ms1 => Qmid (false,snd r) st1 R1 ms1)).
  - eapply (SAU_Vchk_lib.chk_note_to_midSAU librep hp AI) with (K:=K) (s:=s) (sv:=sv) (m0:=m)
       (c:=c) (fmt:=PFm.FMT_expect_obj_short) (args:=[]) (ok:=false); try eassumption.
    + vm_compute. reflexivity.
    + exact I.
    + exact PLNm.line_expect_obj_short.
    + vm_compute. reflexivity.
    + unfold zlength; vm_compute; split; discriminate.
    + change (KFm.bytes_ok (DslBytes.s "expect obj short FAIL"%string ++ [10])).
        apply KFm.bytes_ok_app; [apply KFm.bytes_ok_s|apply KFm.bytes_ok_cons; [lia|apply KFm.bytes_ok_nil]].
    + unfold SAU_Vchk_lib.chk_backSAU; intros Rr fr' fc' mb t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
      rewrite (ret_pc_even SAU_K_R_SHORT) by (unfold SAU_K_R_SHORT; vm_compute; first [split; congruence | reflexivity]).
      apply trSAU_Rshort. apply ExecF.evtF_done; do 19 eexists; reflexivity.
  - intros [] d' st' R' ms' OUT. apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. exact OUT.
Qed.

Local Lemma obj_fifth_negativeSAU : forall
  (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : ExecF.footprint)
  (d : DS) (st : PStateA) (m : word -> option byte) (c : vmc)
  (s : trslotsSAU) (sv : svregsSAU) (FR : bvmap 5 word) (fc : bv 32)
  (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
  spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c ->
  sprivSAU F SPE s sv m -> slots_invSAU F K s -> dconstSAU K d ->
  14 <= mv_frame_end c - mv_pc c ->
  let p := mv_pc c in let vA := V_A F in let sp := ac_sp F in
  let payload := to_bytes (d_prog d) in
  let slot := USpTac.zbyte_at payload p in
  let scratch := [(sp, sp + Z.of_nat SAU_SCR_N)] in
  let whole := [(vA+16,vA+24); (sp-48,sp); (sp,sp+Z.of_nat SAU_SCR_N)] in
  let reach := ExecF.evtF psegsAUS RNG in
  let rom := seg_rom psegsAUS in
  let read := fun (byte_call : bool) (v : vmc) (next : machine_state -> Prop)
                  (start : machine_state) =>
    reach (fun call => exists (b : word -> option byte)
      (ra r3 r4 r5 r6 r7 r8 r9 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21
       r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 : word),
      call = MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra (wz sp)
        r3 r4 r5 r6 r7 r8 r9 (wz vA) r11 r12 r13 r14 r15 r16 r17 r18 r19 r20
        r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31)
        FR (wz (if byte_call then dsl_u8_specA_r2.A_DSL_U8F
                             else dsl_u32_specA_r2.A_DSL_U32)) fc None b rom /\
      VAT psegsAUS b vA v /\
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch scratch (ms_mem start) b /\
      reach (fun ret =>
        (if byte_call then dsl_u8_specA_r2.dsl_u8_postA
            r3 r4 r5 r6 r7 r8 r9 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31
            FR fc ra sp vA v payload (ac_lo F) b ret
          else dsl_u32_specA_r2.dsl_u32_postA
            r3 r4 r5 r6 r7 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31
            FR fc ra sp vA v payload (ac_lo F) b ret) /\ next ret) call) start in
  let ready := fun (b : word -> option byte) =>
    MemInvAc librep hp AI F RNG (sd_pc d (p+14)) st b (set_pc c (p+14)) /\
    sprivSAU F SPE s sv b /\ presFA AI F (winFSAU F SPE) m b /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch whole m b /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m b in
  let fifth := fun ret => exists (mn : word -> option byte)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    ret = MS (lregsSAU F SPE y1 y5 y6 y7 (wz (U_u32.u32_val (set_pc c (p+10)) payload))
      y11 y12 y13 y14 y15 y16 y17 (wz (USpTac.zbyte_at payload (p+1))) (wz slot)
      (wz (U_u32.u32_val (set_pc c (p+2)) payload)) y28 y29 y30 y31)
      FR (wz (SAU_V_OBJ+344)) fc None mn rom /\
    (exists cs, rw_cells psegsAUS mn sp cs /\ cells_size cs = SAU_SCR_N /\
      cell_at cs 16%nat = Some (C8 (wz (U_u32.u32_val (set_pc c (p+6)) payload)))) in
  let range_note := fun ms => exists (b : word -> option byte)
    (y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31 : word),
    ms = MS (lregsSAU F SPE (wz SAU_FAIL_TAIL) y5 y6 y7 (wz vA)
          (wz AddrAUS.d___str__22) (wz slot) y13 y14 y15 y16 y17
          y20 y22 y24 y28 y29 y30 y31) FR (wz SAU_DSL_VNOTE) fc None b rom /\
    ready b in
  let dead_note := fun ms => exists (b : word -> option byte)
    (y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31 : word),
    ms = MS (lregsSAU F SPE (wz SAU_FAIL_TAIL) y5 y6 y7 (wz vA)
          (wz AddrAUS.d___str__23) (wz slot) y13 y14 y15 y16 y17
          y20 y22 y24 y28 y29 y30 y31) FR (wz SAU_DSL_VNOTE) fc None b rom /\
    ready b in
  let mismatch_note := fun (hk : Z) ms => exists (mr : word -> option byte) (nr : Z) y5 y6 y7 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31,
        ms = MS (lregsSAU F SPE (wz nr) y5 y6 y7 (wz vA) (wz AddrAUS.d___str__24) (wz slot)
           (wz (USpTac.zbyte_at payload (p+1))) (wz hk) y15 y16 y17 y20 y22 y24 y28 y29 y30 y31) FR (wz SAU_DSL_VNOTE) fc None mr rom /\
        (let regs := fun (a1 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a28 a29 a30 a31 : word) =>
          lregsSAU F SPE a1 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 y20 y22 y24 a28 a29 a30 a31 in
         forall (rng : ExecF.footprint) (fr : bvmap 5 word) (fc' : bv 32) (mem' : word -> option byte)
                (a1 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a28 a29 a30 a31 : word),
           ExecF.evtF psegsAUS rng (fun done =>
             exists b1 b5 b6 b7 b10 b11 b12 b13 b14 b15 b16 b17 b28 b29 b30 b31,
             done = MS (regs b1 b5 b6 b7 b10 b11 b12 b13 b14 b15 b16 b17 b28 b29 b30 b31)
                       fr (wz SAU_FAIL_TAIL) fc' None mem' (seg_rom psegsAUS))
             (MS (regs a1 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a28 a29 a30 a31)
                 fr (MState.ret_pc (wz nr)) fc' None mem' (seg_rom psegsAUS))) /\
    ready mr in
  reach (fun ret => ready (ms_mem ret) /\ fifth ret /\
            (16 <= slot -> reach (fun ms => range_note ms /\
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch scratch
                  (ms_mem ret) (ms_mem ms)) ret) /\
            (forall deadptr deadlen, 0 <= slot < 16 -> nth_error (mv_h c) (Z.to_nat slot) = Some (0,deadptr,deadlen) -> reach (fun ms => dead_note ms /\
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch scratch
                  (ms_mem ret) (ms_mem ms)) ret) /\
            (forall hk rowptr rowlen, 0 <= slot < 16 -> nth_error (mv_h c) (Z.to_nat slot) = Some (hk,rowptr,rowlen) -> hk <> 0 -> DslRunD.kind_matches_u hk (USpTac.zbyte_at payload (p+1)) = false -> reach (fun ms => mismatch_note hk ms /\
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch scratch
                  (ms_mem ret) (ms_mem ms)) ret))
    (MS (lregsSAU F SPE x1 x5 x6 x7 (wz SAU_V_OBJ) (wz SAU_VOP_TABLE) (wz 6)
           x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
       FR (wz SAU_V_OBJ) fc None m rom).
Proof.
  intros F K SPE RNG d st m c s sv FR fc x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 SP FP MC PR SL DC AV p vA sp payload slot scratch whole reach rom read ready fifth range_note dead_note mismatch_note.
  pose proof (obj_operands_negativeSAU F K SPE RNG d st m c s sv FR fc x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 SP FP MC PR SL DC AV) as RemainingCalls.
  change (read true c
    (read true (set_pc c (p+1))
      (read false (set_pc c (p+2))
        (read false (set_pc c (p+6))
          (read false (set_pc c (p+10)) (fun ret => ready (ms_mem ret) /\ fifth ret /\
            (16 <= slot -> reach (fun ms => range_note ms /\
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch scratch
                  (ms_mem ret) (ms_mem ms)) ret) /\
            (forall deadptr deadlen, 0 <= slot < 16 -> nth_error (mv_h c) (Z.to_nat slot) = Some (0,deadptr,deadlen) -> reach (fun ms => dead_note ms /\
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch scratch
                  (ms_mem ret) (ms_mem ms)) ret) /\
            (forall hk rowptr rowlen, 0 <= slot < 16 -> nth_error (mv_h c) (Z.to_nat slot) = Some (hk,rowptr,rowlen) -> hk <> 0 -> DslRunD.kind_matches_u hk (USpTac.zbyte_at payload (p+1)) = false -> reach (fun ms => mismatch_note hk ms /\
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch scratch
                  (ms_mem ret) (ms_mem ms)) ret))))))
(MS (lregsSAU F SPE x1 x5 x6 x7 (wz SAU_V_OBJ) (wz SAU_VOP_TABLE) (wz 6)
           x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
       FR (wz SAU_V_OBJ) fc None m rom)) in RemainingCalls.
  do 5 (unfold read at 1 in RemainingCalls; eapply ExecF.evtF_cut; [exact RemainingCalls|]; clear RemainingCalls;
        let call := fresh in let C := fresh in intros call C; destruct_exs C; destruct C as (_ & _ & _ & RemainingCalls);
        eapply ExecF.evtF_cut; [exact RemainingCalls|]; clear RemainingCalls; let ret := fresh in intros ret [_ RemainingCalls]).
  apply ExecF.evtF_done. exact RemainingCalls.
Qed.

Local Lemma obj_fifth_reachSAU : forall
  (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : ExecF.footprint)
  (d : DS) (st : PStateA) (m : word -> option byte) (c : vmc)
  (s : trslotsSAU) (sv : svregsSAU) (FR : bvmap 5 word) (fc : bv 32)
  (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
  spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c ->
  sprivSAU F SPE s sv m -> slots_invSAU F K s -> dconstSAU K d ->
  14 <= mv_frame_end c - mv_pc c ->
  let p := mv_pc c in let vA := V_A F in let sp := ac_sp F in
  let payload := to_bytes (d_prog d) in
  let slot := USpTac.zbyte_at payload p in
  let scratch := [(sp, sp + Z.of_nat SAU_SCR_N)] in
  let whole := [(vA+16,vA+24); (sp-48,sp); (sp,sp+Z.of_nat SAU_SCR_N)] in
  let reach := ExecF.evtF psegsAUS RNG in
  let rom := seg_rom psegsAUS in
  let read := fun (byte_call : bool) (v : vmc) (next : machine_state -> Prop)
                  (start : machine_state) =>
    reach (fun call => exists (b : word -> option byte)
      (ra r3 r4 r5 r6 r7 r8 r9 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21
       r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 : word),
      call = MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra (wz sp)
        r3 r4 r5 r6 r7 r8 r9 (wz vA) r11 r12 r13 r14 r15 r16 r17 r18 r19 r20
        r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31)
        FR (wz (if byte_call then dsl_u8_specA_r2.A_DSL_U8F
                             else dsl_u32_specA_r2.A_DSL_U32)) fc None b rom /\
      VAT psegsAUS b vA v /\
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch scratch (ms_mem start) b /\
      reach (fun ret =>
        (if byte_call then dsl_u8_specA_r2.dsl_u8_postA
            r3 r4 r5 r6 r7 r8 r9 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31
            FR fc ra sp vA v payload (ac_lo F) b ret
          else dsl_u32_specA_r2.dsl_u32_postA
            r3 r4 r5 r6 r7 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31
            FR fc ra sp vA v payload (ac_lo F) b ret) /\ next ret) call) start in
  let ready := fun (b : word -> option byte) =>
    MemInvAc librep hp AI F RNG (sd_pc d (p+14)) st b (set_pc c (p+14)) /\
    sprivSAU F SPE s sv b /\ presFA AI F (winFSAU F SPE) m b /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch whole m b /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m b in
  let fifth := fun ret => exists (mn : word -> option byte)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    ret = MS (lregsSAU F SPE y1 y5 y6 y7 (wz (U_u32.u32_val (set_pc c (p+10)) payload))
      y11 y12 y13 y14 y15 y16 y17 (wz (USpTac.zbyte_at payload (p+1))) (wz slot)
      (wz (U_u32.u32_val (set_pc c (p+2)) payload)) y28 y29 y30 y31)
      FR (wz (SAU_V_OBJ+344)) fc None mn rom /\
    (exists cs, rw_cells psegsAUS mn sp cs /\ cells_size cs = SAU_SCR_N /\
      cell_at cs 16%nat = Some (C8 (wz (U_u32.u32_val (set_pc c (p+6)) payload)))) in
  let range_note := fun ms => exists (b : word -> option byte)
    (y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31 : word),
    ms = MS (lregsSAU F SPE (wz SAU_FAIL_TAIL) y5 y6 y7 (wz vA)
          (wz AddrAUS.d___str__22) (wz slot) y13 y14 y15 y16 y17
          y20 y22 y24 y28 y29 y30 y31) FR (wz SAU_DSL_VNOTE) fc None b rom /\
    ready b in
  reach (fun ret => ready (ms_mem ret) /\ fifth ret /\
        (16 <= slot -> reach (fun ms => range_note ms /\
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch scratch (ms_mem ret) (ms_mem ms)) ret))
    (MS (lregsSAU F SPE x1 x5 x6 x7 (wz SAU_V_OBJ) (wz SAU_VOP_TABLE) (wz 6)
           x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
       FR (wz SAU_V_OBJ) fc None m rom).
Proof.
  intros F K SPE RNG d st m c s sv FR fc x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 SP FP MC PR SL DC AV p vA sp payload slot scratch whole reach rom read ready fifth range_note.
  pose proof (obj_fifth_negativeSAU F K SPE RNG d st m c s sv FR fc x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 SP FP MC PR SL DC AV) as AllBranches.
  eapply ExecF.evtF_mono; [exact AllBranches|].
  intros ret (HR & HF & RANGE & _). exact (conj HR (conj HF RANGE)).
Qed.

Local Lemma obj_range_evalSAU : forall (d : DS) (st : PStateA),
  let p := d_pc d in let slot := znth (d_prog d) p in
  14 <= d_fe d - p -> 16 <= slot ->
  vop_checkD psa_so set_so_psa TGT 6 d st =
  DslMonad.bindD (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz
    ((DslBytes.s "expect obj slot="%string ++ DslBytes.udecZ slot) ++ DslBytes.s " range FAIL"%string ++ [10]))
    (fun _ => DslMonad.retD false) (sd_pc d (p+14)) st.
Proof.
  intros d st p slot AV OUT.
  refine (eq_trans (ObjectModelAU.v_obj_check_evalSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd d st) _).
  cbv beta zeta. fold p.
  assert (NS : (d_fe d - p <? 14) = false) by (apply Z.ltb_ge; lia).
  rewrite NS. assert (FIRST : A_vop_libA.u8DSA d = (slot,sd_pc d (p+1))).
  { unfold A_vop_libA.u8DSA. fold p. rewrite (proj2 (Z.leb_gt (d_fe d) p) ltac:(lia)). reflexivity. }
  assert (BYTE : forall q, p <= q < p+14 -> A_vop_libA.u8DSA (sd_pc d q) =
                    (znth (d_prog d) q,sd_pc d (q+1))).
  { intros q B. unfold A_vop_libA.u8DSA. rewrite A_vop_libA.d_fe_sd_pcSA, A_vop_libA.d_pc_sd_pcSA.
    rewrite (proj2 (Z.leb_gt (d_fe d) q) ltac:(lia)). rewrite A_vop_libA.d_prog_sd_pcSA, A_vop_libA.sd_pc_sd_pcSA. reflexivity. }
  rewrite FIRST. cbv beta iota. unfold A_vop_libA.u64DSA, A_vop_libA.u32DSA, A_vop_libA.u16DSA.
  repeat (rewrite BYTE by lia; cbv beta iota).
  change (Z.of_N (DSL_HANDLES (DslRunD.dtD_limits TGT))) with 16.
  rewrite (proj2 (Z.leb_le 16 slot) OUT).
  lazymatch goal with |- _ _ (sd_pc d ?q) _ = _ => replace q with (p+14) by lia end. reflexivity.
Qed.

Local Lemma obj_range_fullSAU :
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
           (s : trslotsSAU) (sv : svregsSAU)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSAU F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE s sv m -> slots_invSAU F K s ->
      dconstSAU K d -> dinv d -> aroomSAU d -> frm0 fc ->
      1 <= d_pc d -> znth (d_prog d) (d_pc d - 1) = 6 ->
      x10 = wz (SAU_V_ENTRY 6) -> x11 = wz SAU_VOP_TABLE -> x12 = wz 6 ->
      14 <= d_fe d - d_pc d -> 16 <= znth (d_prog d) (d_pc d) ->
      implMDA RNG ((ok <- vop_checkD psa_so set_so_psa TGT 6 ;; if ok then ret tt else chk_fail) d) st
        (vpostSAU librep hp AI F SPE RNG s sv m)
        (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
            FR (wz (SAU_V_ENTRY 6)) fc None m (seg_rom psegsAUS)).
Proof.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
      x20 x22 x24 x28 x29 x30 x31 FR fc SP FP (c & MCc) SPR SINV DC DI (NF & ROOM & NC)
      FRM PC SUB X10 X11 X12 AVAIL BAD.
    subst x10 x11 x12. change (SAU_V_ENTRY 6) with SAU_V_OBJ.
    assert (OB : d_out_bytes d + 239 < 2^63) by lia.
    pose proof MCc as MC. apply MemInvAc_iff in MC. destruct MC as (LA0 & LBL0 & errv0 & MO0).
    pose proof MO0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST0 & _ & _ & SZ0 & SW0 & _).
    pose proof MO0 as (_ & _ & WF0 & _).
    pose proof (vw_cur _ WF0) as ((OP0 & OPPC) & PCFE & FEPROG).
    assert (PC0 : 0 <= d_pc d) by (exact (Z.le_trans _ _ _ OP0 OPPC)).
    destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MCc ltac:(lia))
      as (CTX & REL0 & WFentry).
    pose proof REL0 as (_ & _ & EPC & _ & EFE & _).
    set (slot := znth (d_prog d) (d_pc d)) in BAD.
    assert (KB : USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c) = slot).
    { rewrite EPC. exact (A_vop_libA.zbyte_at_to_bytesSA (d_prog d) (d_pc d)
                            (vw_prog d WFentry) PC0). }
    assert (KR : 0 <= slot < 256) by (rewrite <- KB; apply USpTac.zbyte_at_range).
    pose proof (obj_fifth_reachSAU F K SPE RNG d st m c s sv FR fc x1 x5 x6 x7 x13 x14 x15 x16 x17
       x20 x22 x24 x28 x29 x30 x31 SP FP MCc SPR SINV DC ltac:(rewrite EFE,EPC; exact AVAIL)) as WALK.
    cbv beta zeta in WALK. rewrite KB, EPC in WALK.
    apply A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut; [exact WALK|].
    intros ret (_ & _ & NEXT). eapply ExecF.evtF_cut; [exact (NEXT BAD)|].
    intros ms [(m2 & j5 & j6 & j7 & j13 & j14 & j15 & j16 & j17 & j20 & j22 & j24 & j28 & j29 & j30 & j31 & -> & MCn & SPRn & PRn & _) _].
    apply ExecF.evtF_done. close_ctxSAU F K SPE SP.
    set (cn := set_pc c (d_pc d + 14)) in MCn.
    set (dn := sd_pc d (d_pc d + 14)) in MCn.
    pose proof MCn as HCn. apply MemInvAc_iff in HCn. destruct HCn as (LAn & LBLn & errn & MOn).
    pose proof MOn as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST2 & _ & _ & SZn & SWn & _).
    assert (NFn : d_n_fail dn + 2 < 2^63) by (change (d_n_fail d + 2 < 2^63); lia).
  assert (UL : forall v, (length (DslBytes.udecZ v) <= 24)%nat).
  { assert (UA : forall f v, (length (DslBytes.udigits_aux v f) <= f)%nat).
    { induction f as [|f IH]; intros v; cbn [DslBytes.udigits_aux length]; [lia|].
      destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia. }
    intro v. unfold DslBytes.udecZ, DslBytes.dec_fuel. destruct (v =? 0); [cbn;lia|apply UA]. }
  set (Qmid := fun (r : bool * DS) st' R' ms' => dconstSAU K (snd r) /\
         SAU_Vchk_lib.chk_midSAU librep hp AI F SPE RNG s sv m r st' R' ms').
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d st Qmid).
  2:{ intros v d' st' R' ms' (DC' & MID). eapply SAU_Vchk_lib.chk_finishSAU with (K:=K); eassumption. }
    pose proof (obj_range_evalSAU d st AVAIL BAD) as MODEL.
    lazymatch goal with |- implMDA _ _ _ ?Q ?msn =>
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA at 1; rewrite MODEL;
      change (implMDA RNG (DslMonad.bindD (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz
         ((DslBytes.s "expect obj slot="%string ++ DslBytes.udecZ slot) ++ DslBytes.s " range FAIL"%string ++ [10]))
         (fun _ => DslMonad.retD false) dn) st Q msn) end.
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ dn st
               (fun r st1 R1 ms1 => Qmid (false,snd r) st1 R1 ms1)).
  - eapply (SAU_Vchk_lib.chk_note_to_midSAU librep hp AI) with (K:=K) (s:=s) (sv:=sv) (m0:=m)
       (c:=cn) (fmt:=PFm.FMT_expect_obj_range) (args:=[PLm.PA_u slot]) (ok:=false); try eassumption.
    + vm_compute. reflexivity.
    + cbn [SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU app].
        split; [split; [lia | rewrite unsigned_lit by lia; apply Z.mod_small; lia] | exact I].
    + apply PLNm.line_expect_obj_range; lia.
    + vm_compute; reflexivity.
    + pose proof (UL slot). unfold zlength. rewrite !length_app. cbn [length DslBytes.s]. lia.
    + change (KFm.bytes_ok (DslBytes.s "expect obj slot="%string ++ DslBytes.udecZ slot ++
                              DslBytes.s " range FAIL"%string ++ [10])).
        repeat first [apply KFm.bytes_ok_app | apply KFm.bytes_ok_s | apply KFm.bytes_ok_udecZ |
                      apply KFm.bytes_ok_cons; [lia|] | apply KFm.bytes_ok_nil].
    + unfold SAU_Vchk_lib.chk_backSAU; intros Rr fr' fc' mb t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
      rewrite (ret_pc_even SAU_FAIL_TAIL) by (unfold SAU_FAIL_TAIL; vm_compute; first [split; congruence | reflexivity]).
      apply ExecF.evtF_done; do 19 eexists; reflexivity.
  - intros [] d' st' R' ms' OUT. apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. exact OUT.
Qed.

Local Lemma obj_slot_rel_check : forall (F : actxA) (d : DS) c slot,
  vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> 0 <= slot < 16 ->
  let e := nthN (Z.to_N slot) (d_h d) h_empty in
  exists ptr n, nth_error (mv_h c) (Z.to_nat slot) = Some (h_kind e,ptr,n) /\
    hp (h_p e) ptr /\ 0 <= ptr < 2^64 /\ n = h_n e /\ 0 <= h_kind e <= 64.
Proof.
  intros F d c slot REL WF IR e.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
    destruct (nth_error (mv_h c) (Z.to_nat slot)) as [[[kd p] n]|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
  pose proof (ASpKitTDSAU.hs_rel_nth_errorA hp _ _ _ _ _ _ HS E) as HR.
  unfold e. rewrite KFm.nthN_nth, ASpKitTDSAU.Z_nat_NA by lia.
  destruct HR as (EK & EP & PB & EN). subst kd.
  assert (INS : In (nth (Z.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
  pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ INS) as [KR _].
  exists p,n. repeat split; try assumption; lia.
Qed.

Local Open Scope Z_scope.
Local Lemma obj_dead_evalSAU : forall (d : DS) (st : PStateA),
  let p := d_pc d in let slot := znth (d_prog d) p in
  14 <= d_fe d - p -> slot < 16 ->
  h_kind (nthN (Z.to_N slot) (d_h d) h_empty) = 0 ->
  vop_checkD psa_so set_so_psa TGT 6 d st =
  DslMonad.bindD (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz
    ((DslBytes.s "expect obj slot="%string ++ DslBytes.udecZ slot) ++ DslBytes.s " dead FAIL"%string ++ [10]))
    (fun _ => DslMonad.retD false) (sd_pc d (p+14)) st.
Proof.
  intros d st p slot AV INB DEAD.
  refine (eq_trans (ObjectModelAU.v_obj_check_evalSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd d st) _).
  cbv beta zeta. fold p.
  assert (NS : (d_fe d - p <? 14) = false) by (apply Z.ltb_ge; lia).
  rewrite NS. assert (FIRST : A_vop_libA.u8DSA d = (slot,sd_pc d (p+1))).
  { unfold A_vop_libA.u8DSA. fold p. rewrite (proj2 (Z.leb_gt (d_fe d) p) ltac:(lia)). reflexivity. }
  assert (BYTE : forall q, p <= q < p+14 -> A_vop_libA.u8DSA (sd_pc d q) =
                    (znth (d_prog d) q,sd_pc d (q+1))).
  { intros q B. unfold A_vop_libA.u8DSA. rewrite A_vop_libA.d_fe_sd_pcSA, A_vop_libA.d_pc_sd_pcSA.
    rewrite (proj2 (Z.leb_gt (d_fe d) q) ltac:(lia)). rewrite A_vop_libA.d_prog_sd_pcSA, A_vop_libA.sd_pc_sd_pcSA. reflexivity. }
  rewrite FIRST. cbv beta iota. unfold A_vop_libA.u64DSA, A_vop_libA.u32DSA, A_vop_libA.u16DSA.
  repeat (rewrite BYTE by lia; cbv beta iota).
  change (Z.of_N (DSL_HANDLES (DslRunD.dtD_limits TGT))) with 16.
  rewrite (proj2 (Z.leb_gt 16 slot) INB).
  lazymatch goal with |- context [d_h (sd_pc d ?pos)] => change (d_h (sd_pc d pos)) with (d_h d) end. rewrite DEAD. cbn [Z.eqb].
  lazymatch goal with |- _ _ (sd_pc d ?q) _ = _ => replace q with (p+14) by lia end. reflexivity.
Qed.

Local Lemma obj_dead_fullSAU :
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
           (s : trslotsSAU) (sv : svregsSAU)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSAU F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE s sv m -> slots_invSAU F K s ->
      dconstSAU K d -> dinv d -> aroomSAU d -> frm0 fc ->
      1 <= d_pc d -> znth (d_prog d) (d_pc d - 1) = 6 ->
      x10 = wz (SAU_V_ENTRY 6) -> x11 = wz SAU_VOP_TABLE -> x12 = wz 6 ->
      14 <= d_fe d - d_pc d -> znth (d_prog d) (d_pc d) < 16 ->
      h_kind (nthN (Z.to_N (znth (d_prog d) (d_pc d))) (d_h d) h_empty) = 0 ->
      implMDA RNG ((ok <- vop_checkD psa_so set_so_psa TGT 6 ;; if ok then ret tt else chk_fail) d) st
        (vpostSAU librep hp AI F SPE RNG s sv m)
        (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
            FR (wz (SAU_V_ENTRY 6)) fc None m (seg_rom psegsAUS)).
Proof.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
      x20 x22 x24 x28 x29 x30 x31 FR fc SP FP (c & MCc) SPR SINV DC DI (NF & ROOM & NC)
      FRM PC SUB X10 X11 X12 AVAIL SlotInRange DEAD.
    subst x10 x11 x12. change (SAU_V_ENTRY 6) with SAU_V_OBJ.
    assert (OB : d_out_bytes d + 239 < 2^63) by lia.
    pose proof MCc as MC. apply MemInvAc_iff in MC. destruct MC as (LA0 & LBL0 & errv0 & MO0).
    pose proof MO0 as (_ & _ & WF0 & _).
    pose proof (vw_cur _ WF0) as ((OP0 & OPPC) & PCFE & FEPROG).
    assert (PC0 : 0 <= d_pc d) by (exact (Z.le_trans _ _ _ OP0 OPPC)).
    destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MCc ltac:(lia))
      as (CTX & REL0 & WFentry).
    pose proof REL0 as (_ & _ & EPC & _ & EFE & _).
    set (slot := znth (d_prog d) (d_pc d)) in SlotInRange, DEAD.
    assert (KB : USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c) = slot).
    { rewrite EPC. exact (A_vop_libA.zbyte_at_to_bytesSA (d_prog d) (d_pc d)
                            (vw_prog d WFentry) PC0). }
    assert (KR : 0 <= slot < 256) by (rewrite <- KB; apply USpTac.zbyte_at_range).
    pose proof (obj_fifth_negativeSAU F K SPE RNG d st m c s sv FR fc x1 x5 x6 x7 x13 x14 x15 x16 x17
       x20 x22 x24 x28 x29 x30 x31 SP FP MCc SPR SINV DC ltac:(rewrite EFE,EPC; exact AVAIL)) as WALK.
    cbv beta zeta in WALK. rewrite KB, EPC in WALK.
    destruct (obj_slot_rel_check F d c slot REL0 WFentry ltac:(lia)) as (ptr & n & ROW & _).
    rewrite DEAD in ROW.
    apply A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut; [exact WALK|].
    intros ret (_ & _ & _ & NEXT & _). eapply ExecF.evtF_cut; [exact (NEXT ptr n ltac:(lia) ROW)|].
    intros ms [(m2 & j5 & j6 & j7 & j13 & j14 & j15 & j16 & j17 & j20 & j22 & j24 & j28 & j29 & j30 & j31 & -> & MCn & SPRn & PRn & _) _].
    apply ExecF.evtF_done.
    set (cn := set_pc c (d_pc d + 14)) in MCn.
    set (dn := sd_pc d (d_pc d + 14)) in MCn.
    assert (DCn : dconstSAU K dn) by exact DC.
    assert (OBn : d_out_bytes dn + 239 < 2^63) by exact OB.
    assert (NFn : d_n_fail dn + 2 < 2^63) by (change (d_n_fail d + 2 < 2^63); lia).
  assert (UL : forall v, (List.length (DslBytes.udecZ v) <= 24)%nat).
  { assert (UA : forall f v, (List.length (DslBytes.udigits_aux v f) <= f)%nat).
    { induction f as [|f IH]; intros v; cbn [DslBytes.udigits_aux List.length]; [lia|].
      destruct (v =? 0); cbn [List.length]; [lia|]. rewrite length_app. cbn [List.length]. specialize (IH (v / 10)). lia. }
    intro v. unfold DslBytes.udecZ, DslBytes.dec_fuel. destruct (v =? 0); [cbn;lia|apply UA]. }
  set (Qmid := fun (r : bool * DS) st' R' ms' => dconstSAU K (snd r) /\
         SAU_Vchk_lib.chk_midSAU librep hp AI F SPE RNG s sv m r st' R' ms').
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d st Qmid).
  2:{ intros v d' st' R' ms' (DC' & MID). eapply SAU_Vchk_lib.chk_finishSAU with (K:=K); eassumption. }
    pose proof (obj_dead_evalSAU d st AVAIL SlotInRange DEAD) as MODEL.
    lazymatch goal with |- implMDA _ _ _ ?Q ?msn =>
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA at 1; rewrite MODEL;
      change (implMDA RNG (DslMonad.bindD (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz
         ((DslBytes.s "expect obj slot="%string ++ DslBytes.udecZ slot) ++ DslBytes.s " dead FAIL"%string ++ [10]))
         (fun _ => DslMonad.retD false) dn) st Q msn) end.
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ dn st
               (fun r st1 R1 ms1 => Qmid (false,snd r) st1 R1 ms1)).
  - eapply (SAU_Vchk_lib.chk_note_to_midSAU librep hp AI) with (K:=K) (s:=s) (sv:=sv) (m0:=m)
       (c:=cn) (fmt:=PFm.FMT_expect_obj_dead) (args:=[PLm.PA_u slot]) (ok:=false); try eassumption.
    + vm_compute. reflexivity.
    + cbn [SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU app].
        split; [split; [lia | rewrite unsigned_lit by lia; apply Z.mod_small; lia] | exact I].
    + apply PLNm.line_expect_obj_dead; lia.
    + vm_compute; reflexivity.
    + pose proof (UL slot). unfold zlength. rewrite !length_app. cbn [List.length DslBytes.s]. lia.
    + change (KFm.bytes_ok (DslBytes.s "expect obj slot="%string ++ DslBytes.udecZ slot ++
                              DslBytes.s " dead FAIL"%string ++ [10])).
        repeat first [apply KFm.bytes_ok_app | apply KFm.bytes_ok_s | apply KFm.bytes_ok_udecZ |
                      apply KFm.bytes_ok_cons; [lia|] | apply KFm.bytes_ok_nil].
    + unfold SAU_Vchk_lib.chk_backSAU; intros Rr fr' fc' mb t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
      rewrite (ret_pc_even SAU_FAIL_TAIL) by (unfold SAU_FAIL_TAIL; vm_compute; first [split; congruence | reflexivity]).
      apply ExecF.evtF_done; do 19 eexists; reflexivity.
  - intros [] d' st' R' ms' OUT. apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. exact OUT.
Qed.

Local Open Scope Z_scope.
Local Lemma obj_mismatch_eval_check : forall (d : DS) (st : PStateA),
  let p := d_pc d in let slot := znth (d_prog d) p in
  let want := znth (d_prog d) (p+1) in let observed := h_kind (nthN (Z.to_N slot) (d_h d) h_empty) in
  14 <= d_fe d - p -> slot < 16 -> observed <> 0 -> DslRunD.kind_matches_u observed want = false ->
  vop_checkD psa_so set_so_psa TGT 6 d st =
  DslMonad.bindD (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz
    ((DslBytes.s "expect obj slot="%string ++ DslBytes.udecZ slot) ++ DslBytes.s " want kind="%string ++ DslBytes.udecZ want ++ DslBytes.s " got kind="%string ++ DslBytes.sdecZ observed ++ DslBytes.s " FAIL"%string ++ [10])) (fun _ => DslMonad.retD false) (sd_pc d (p+14)) st.
Proof.
  intros d st p slot want observed AV INB Live Wrong.
  refine (eq_trans (ObjectModelAU.v_obj_check_evalSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd d st) _).
  cbv beta zeta. fold p.
  assert (NS : (d_fe d - p <? 14) = false) by (apply Z.ltb_ge; lia).
  rewrite NS. assert (FIRST : A_vop_libA.u8DSA d = (slot,sd_pc d (p+1))).
  { unfold A_vop_libA.u8DSA. fold p. rewrite (proj2 (Z.leb_gt (d_fe d) p) ltac:(lia)). reflexivity. }
  assert (BYTE : forall q, p <= q < p+14 -> A_vop_libA.u8DSA (sd_pc d q) =
                    (znth (d_prog d) q,sd_pc d (q+1))).
  { intros q B. unfold A_vop_libA.u8DSA. rewrite A_vop_libA.d_fe_sd_pcSA, A_vop_libA.d_pc_sd_pcSA.
    rewrite (proj2 (Z.leb_gt (d_fe d) q) ltac:(lia)). rewrite A_vop_libA.d_prog_sd_pcSA, A_vop_libA.sd_pc_sd_pcSA. reflexivity. }
  rewrite FIRST. cbv beta iota. unfold A_vop_libA.u64DSA, A_vop_libA.u32DSA, A_vop_libA.u16DSA.
  repeat (rewrite BYTE by lia; cbv beta iota).
  change (Z.of_N (DSL_HANDLES (DslRunD.dtD_limits TGT))) with 16.
  rewrite (proj2 (Z.leb_gt 16 slot) INB).
  lazymatch goal with |- context [d_h (sd_pc d ?pos)] => change (d_h (sd_pc d pos)) with (d_h d) end.
  fold observed want. rewrite (proj2 (Z.eqb_neq observed 0) Live), Wrong. cbn [negb].
  lazymatch goal with |- _ _ (sd_pc d ?q) _ = _ => replace q with (p+14) by lia end. reflexivity.
Qed.
Local Lemma obj_mismatch_fullSAU :
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
           (s : trslotsSAU) (sv : svregsSAU)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSAU F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE s sv m -> slots_invSAU F K s ->
      dconstSAU K d -> dinv d -> aroomSAU d -> frm0 fc ->
      1 <= d_pc d -> znth (d_prog d) (d_pc d - 1) = 6 ->
      x10 = wz (SAU_V_ENTRY 6) -> x11 = wz SAU_VOP_TABLE -> x12 = wz 6 ->
      14 <= d_fe d - d_pc d -> znth (d_prog d) (d_pc d) < 16 ->
      h_kind (nthN (Z.to_N (znth (d_prog d) (d_pc d))) (d_h d) h_empty) <> 0 ->
      DslRunD.kind_matches_u (h_kind (nthN (Z.to_N (znth (d_prog d) (d_pc d))) (d_h d) h_empty)) (znth (d_prog d) (d_pc d+1)) = false ->
      implMDA RNG ((ok <- vop_checkD psa_so set_so_psa TGT 6 ;; if ok then ret tt else chk_fail) d) st
        (vpostSAU librep hp AI F SPE RNG s sv m)
        (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
            FR (wz (SAU_V_ENTRY 6)) fc None m (seg_rom psegsAUS)).
Proof.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
      x20 x22 x24 x28 x29 x30 x31 FR fc SP FP (c & MCc) SPR SINV DC DI (NF & ROOM & NC)
      FRM PC SUB X10 X11 X12 AVAIL SlotInRange Live Wrong.
    subst x10 x11 x12. change (SAU_V_ENTRY 6) with SAU_V_OBJ.
    assert (OB : d_out_bytes d + 239 < 2^63) by lia.
    pose proof MCc as MC. apply MemInvAc_iff in MC. destruct MC as (LA0 & LBL0 & errv0 & MO0).
    pose proof MO0 as (_ & _ & WF0 & _).
    pose proof (vw_cur _ WF0) as ((OP0 & OPPC) & PCFE & FEPROG).
    assert (PC0 : 0 <= d_pc d) by (exact (Z.le_trans _ _ _ OP0 OPPC)).
    destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MCc ltac:(lia))
      as (CTX & REL0 & WFentry).
    pose proof REL0 as (_ & _ & EPC & _ & EFE & _).
    set (slot := znth (d_prog d) (d_pc d)) in SlotInRange,Live,Wrong.
    set (observed := h_kind (nthN (Z.to_N slot) (d_h d) h_empty)) in Live,Wrong.
    set (want := znth (d_prog d) (d_pc d+1)) in Wrong.
    assert (KB : USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c) = slot).
    { rewrite EPC. exact (A_vop_libA.zbyte_at_to_bytesSA (d_prog d) (d_pc d)
                            (vw_prog d WFentry) PC0). }
    assert (KR : 0 <= slot < 256) by (rewrite <- KB; apply USpTac.zbyte_at_range).
    assert (KK : USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c+1) = want).
    { rewrite EPC. unfold want. apply A_vop_libA.zbyte_at_to_bytesSA; [exact (vw_prog d WFentry)|lia]. }
    assert (KWant : 0 <= want < 256) by (rewrite <- KK; apply USpTac.zbyte_at_range).
    pose proof (obj_fifth_negativeSAU F K SPE RNG d st m c s sv FR fc x1 x5 x6 x7 x13 x14 x15 x16 x17
       x20 x22 x24 x28 x29 x30 x31 SP FP MCc SPR SINV DC ltac:(rewrite EFE,EPC; exact AVAIL)) as WALK.
    cbv beta zeta in WALK. rewrite KB,KK,EPC in WALK.
    destruct (obj_slot_rel_check F d c slot REL0 WFentry ltac:(lia)) as (ptr & n & ROW & HPRow & PtrBounds & NRow & HKRange).
    fold observed in ROW, HKRange.
    apply A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut; [exact WALK|].
    intros ret (_ & _ & _ & _ & NEXT). eapply ExecF.evtF_cut; [exact (NEXT observed ptr n ltac:(lia) ROW Live Wrong)|].
    intros ms [(m2 & nr & j5 & j6 & j7 & j15 & j16 & j17 & j20 & j22 & j24 & j28 & j29 & j30 & j31 & -> & Resume & MCn & SPRn & PRn & _) _].
    apply ExecF.evtF_done.
    set (cn := set_pc c (d_pc d + 14)) in MCn.
    set (dn := sd_pc d (d_pc d + 14)) in MCn.
    assert (DCn : dconstSAU K dn) by exact DC.
    assert (OBn : d_out_bytes dn + 239 < 2^63) by exact OB.
    assert (NFn : d_n_fail dn + 2 < 2^63) by (change (d_n_fail d + 2 < 2^63); lia).
  assert (UL : forall v, (List.length (DslBytes.udecZ v) <= 24)%nat).
  { assert (UA : forall f v, (List.length (DslBytes.udigits_aux v f) <= f)%nat).
    { induction f as [|f IH]; intros v; cbn [DslBytes.udigits_aux List.length]; [lia|].
      destruct (v =? 0); cbn [List.length]; [lia|]. rewrite length_app. cbn [List.length]. specialize (IH (v / 10)). lia. }
    intro v. unfold DslBytes.udecZ, DslBytes.dec_fuel. destruct (v =? 0); [cbn;lia|apply UA]. }
  set (Qmid := fun (r : bool * DS) st' R' ms' => dconstSAU K (snd r) /\
         SAU_Vchk_lib.chk_midSAU librep hp AI F SPE RNG s sv m r st' R' ms').
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d st Qmid).
  2:{ intros v d' st' R' ms' (DC' & MID). eapply SAU_Vchk_lib.chk_finishSAU with (K:=K); eassumption. }
    pose proof (obj_mismatch_eval_check d st AVAIL SlotInRange Live Wrong) as MODEL.
    lazymatch goal with |- implMDA _ _ _ ?Q ?msn =>
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA at 1; rewrite MODEL;
      change (implMDA RNG (DslMonad.bindD (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz
         ((DslBytes.s "expect obj slot="%string ++ DslBytes.udecZ slot) ++ DslBytes.s " want kind="%string ++ DslBytes.udecZ want ++ DslBytes.s " got kind="%string ++ DslBytes.sdecZ observed ++ DslBytes.s " FAIL"%string ++ [10]))
         (fun _ => DslMonad.retD false) dn) st Q msn) end.
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ dn st
               (fun r st1 R1 ms1 => Qmid (false,snd r) st1 R1 ms1)).
  - eapply (SAU_Vchk_lib.chk_note_to_midSAU librep hp AI) with (K:=K) (s:=s) (sv:=sv) (m0:=m)
       (c:=cn) (fmt:=PFm.FMT_expect_obj_kind) (args:=[PLm.PA_u slot; PLm.PA_u want; PLm.PA_i observed]) (ok:=false); try eassumption.
    + vm_compute. reflexivity.
    + cbn [SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU app].
        split; [split; [lia | rewrite unsigned_lit by lia; apply Z.mod_small; lia]|].
        split; [split; [lia | rewrite unsigned_lit by lia; apply Z.mod_small; lia]|].
        split; [split; [lia | rewrite unsigned_lit by lia; reflexivity]|exact I].
    + apply PLNm.line_expect_obj_kind; lia.
    + vm_compute; reflexivity.
    + pose proof (UL slot). pose proof (UL want). pose proof (UL observed).
        unfold DslBytes.sdecZ. rewrite (proj2 (Z.ltb_ge observed 0) ltac:(lia)).
        unfold zlength. rewrite !length_app. cbn [List.length DslBytes.s]. lia.
    + change (KFm.bytes_ok ((DslBytes.s "expect obj slot="%string ++ DslBytes.udecZ slot) ++ DslBytes.s " want kind="%string ++ DslBytes.udecZ want ++ DslBytes.s " got kind="%string ++ DslBytes.sdecZ observed ++ DslBytes.s " FAIL"%string ++ [10])).
        repeat first [apply KFm.bytes_ok_app | apply KFm.bytes_ok_s | apply KFm.bytes_ok_udecZ | apply KFm.bytes_ok_sdecZ |
                      apply KFm.bytes_ok_cons; [lia|] | apply KFm.bytes_ok_nil].
    + unfold SAU_Vchk_lib.chk_backSAU; intros Rr fr' fc' mb t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
      eapply ExecF.evtF_cut.
      { exact (Resume Rr fr' fc' mb (wz nr) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6). }
      intros failstate (b1 & b5 & b6 & b7 & b10 & b11 & b12 & b13 & b14 & b15 & b16 & b17 & b28 & b29 & b30 & b31 & ->).
      apply ExecF.evtF_done.
      exists b1,b5,b6,b7,b10,b11,b12,b13,b14,b15,b16,b17,j20,j22,j24,b28,b29,b30,b31.
      reflexivity.
  - intros [] d' st' R' ms' OUT. apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. exact OUT.
Qed.

End ObjShortClose.
