(* v2 (                    , SUPERSEDES v1         , ADDITIVE: the v1 Section below is unchanged; the v2 Section
   ArmTopHelpersA follows it, see its note) *)
(*                      (                       ;                      message         ,       ): D17b/DUAU/Tr2/Sp/ArmTopKitA.v,
   the arm-level steps shared by the AU arms that call sites (note_siteA_r2, report_siteGP_r2, ...). New r2 text (no 11-15
              AU's pscratchA is RE-DESIGN r4). Image-free: no address literal; ArmStmtA / ASpFrame names only.
   - pscratchA_keepA / pslotsA_keepA: the frame's scratch runs (pscratchA, 14 parts) and slot runs (pslotsA) across
     presFA AI F (winVA F) m m', the window every AU site post and the arm's own re-framings give (A_minvA.presF_armA):
     every part lies in aclientA F (winVA F) (the stack at/above sp, target_run's fake frame ac_fr (in ac_fk) outside V,
     and their shadow), so byte keeps (ASpKitE0.cells_keepA / shz0_keepA / shw_keepA, free_keepA's style) carry it.
   - s1_top47A: the slot area below 2^47 (AMalloc_iface.AI_layout's al_top bound), the premise both lemmas take. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame ShadowA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitE0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.
Module KE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module SH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.
Module RH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.
Module AMI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module FKI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.

Section ArmTopKitA.
  Context {rc : runConstT}.
  Variable AI : AMI.AMallocIface.

  (** presFA's kept bytes are rd_keep (ASpKitE0.kpA for presFA) *)
  Lemma rdk_presFA : forall F W m m' a, presFA AI F W m m' -> 0 <= a < 2^64 -> aclientA AI F W a -> RH.rd_keep psegs m m' a.
  Proof.
    intros F W m m' a P Ha HC. destruct (P a Ha HC) as [E Wv].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E; reflexivity| exact Wv].
  Qed.

  (** V (in target_run's fake frame, below ATOP) lies below the run's floor *)
  Lemma v_below_spA : forall F, actx_okA F -> V_A F + A_V_SIZE <= ac_sp F
    /\ AB.ab_addr (AB.mkABlock (AB.ABFake 0) (ac_fr F) 0) = ac_fr F.
  Proof.
    intros F AOK. split; [| reflexivity].
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOPA & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    pose proof (FKA _ INF) as VBK. cbn [AB.ab_addr AB.ab_size] in VBK.
    unfold AB.ablk, AB.KLS, AB.AIMG_HI in VBK. unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *. lia.
  Qed.

  (** the keeps across presFA AI F (winVA F): the stack at/above sp, target_run's locals band, and their shadow *)
  Lemma keeps_presFA : forall F m m', actx_okA F -> presFA AI F (winVA F) m m' ->
    (forall x, ac_sp F <= x < 2^47 -> RH.rd_keep psegs m m' x)
    /\ (forall x, ac_fr F + 32 <= x < ac_fr F + 480 -> RH.rd_keep psegs m m' x)
    /\ (forall a', (ac_sp F <= a' < 2^47 \/ ac_fr F + 32 <= a' < ac_fr F + 480) -> RH.rd_keep psegs m m' (SH.shadow_of a')).
  Proof.
    intros F m m' AOK PR.
    pose proof (proj1 (v_below_spA F AOK)) as VB.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOPA & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    pose proof (FKA _ INF) as VBK. cbn [AB.ab_addr AB.ab_size] in VBK.
    unfold AB.ablk, AB.KLS, AB.AIMG_HI in VBK. unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *.
    split; [| split].
    - intros x Hx. apply (rdk_presFA F _ m m' x PR); [lia|]. left. split; [lia|]. unfold winVA, V_A, A_V_OFF, A_V_SIZE. lia.
    - intros x Hx. apply (rdk_presFA F _ m m' x PR); [lia|]. right. right. left.
      exists (AB.mkABlock (AB.ABFake cf) (ac_fr F) (FKI.fk_fsize cf)). split; [exact INF|].
      cbn [AB.ab_addr AB.ab_size]. split; [lia|]. unfold winVA, V_A, A_V_OFF. lia.
    - intros a' Ha'. apply (rdk_presFA F _ m m' _ PR).
      + unfold SH.shadow_of, SH.SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        clear - Ha' VBK VSZ AR ALO ALS AB47 AAB. Z.div_mod_to_equations. lia.
      + right. right. right. right. exists a'.
        split; [| split; [unfold winVA, V_A, A_V_OFF, A_V_SIZE; lia| reflexivity]].
        destruct Ha' as [Ha'|Ha']; [left; lia|].
        right. exists (AB.mkABlock (AB.ABFake cf) (ac_fr F) (FKI.fk_fsize cf)). split; [exact INF|].
        cbn [AB.ab_addr AB.ab_size]. lia.
  Qed.

  (** the slot area below 2^47: the stack top's bound of the heap interface (AI_layout) *)
  Lemma s1_top47A : forall F RNG st LB m, AMI.AHEAP AI (ac_L F) RNG st LB m ->
    ac_s1 F + 536 <= AB.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47.
  Proof. intros F RNG st LB m HP T. pose proof (AMI.AI_layout AI _ _ _ _ _ HP) as (_ & _ & T47 & _). lia. Qed.

  (** pscratchA across presFA AI F (winVA F) *)
  Lemma pscratchA_keepA : forall F m m',
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (winVA F) m m' -> pscratchA F m -> pscratchA F m'.
  Proof.
    intros F m m' AOK ES T47 PR
      ((j1 & C1) & (j2 & C2) & (j3 & C3) & (j4 & C4) & (j5 & C5) & C6 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    destruct (keeps_presFA F m m' AOK PR) as (KS & KF & KSH).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR. unfold ARM_STACK_A in *.
    unfold pscratchA. unfold AF.A_SCR1, AF.A_SCR2, AF.A_SCR3, AF.A_SCR4, AF.A_TR_LOCALS in *.
    split; [exists j1; eapply KE.cells_keepA; [exact C1| rewrite KE.szCB_E0; intros x Hx; apply KS; change (Z.of_nat 64) with 64 in Hx; lia]|].
    split; [exists j2; eapply KE.cells_keepA; [exact C2| rewrite KE.szCB_E0; intros x Hx; apply KS; change (Z.of_nat 8) with 8 in Hx; lia]|].
    split; [exists j3; eapply KE.cells_keepA; [exact C3| rewrite KE.szCB_E0; intros x Hx; apply KS; change (Z.of_nat 8) with 8 in Hx; lia]|].
    split; [exists j4; eapply KE.cells_keepA; [exact C4| rewrite KE.szCB_E0; intros x Hx; apply KS; change (Z.of_nat 32) with 32 in Hx; lia]|].
    split; [exists j5; eapply KE.cells_keepA; [exact C5| rewrite KE.szCB_E0; intros x Hx; apply KF; change (Z.of_nat 448) with 448 in Hx; lia]|].
    split.
    { eapply KE.cells_keepA; [exact C6|].
      assert (SZ6 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size AF.fkband_cells) = 56) by (vm_compute; reflexivity).
      rewrite SZ6. intros x Hx.
      unfold SH.shadow_of in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
      assert (E : SH.shadow_of (8 * (x - SH.SHB)) = x).
      { unfold SH.shadow_of. rewrite Z.shiftr_div_pow2 by (clear - Hx; unfold SH.SHB in *; Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8. rewrite Z.mul_comm, Z.div_mul by lia. lia. }
      rewrite <- E. apply KSH. right. clear - Hx FR32. unfold SH.SHB in *. Z.div_mod_to_equations. lia. }
    split; [eapply KE.shz0_keepA; [exact Z1| lia| lia| intros a' Ha'; apply KSH; left; lia]|].
    split; [eapply KE.shw_keepA; [exact W1| lia| lia| intros a' Ha'; apply KSH; left; lia]|].
    split; [eapply KE.shz0_keepA; [exact Z2| lia| lia| intros a' Ha'; apply KSH; left; lia]|].
    split; [eapply KE.shw_keepA; [exact W2| lia| lia| intros a' Ha'; apply KSH; left; lia]|].
    split; [eapply KE.shz0_keepA; [exact Z3| lia| lia| intros a' Ha'; apply KSH; left; lia]|].
    split; [eapply KE.shw_keepA; [exact W3| lia| lia| intros a' Ha'; apply KSH; left; lia]|].
    split; [eapply KE.shz0_keepA; [exact Z4| lia| lia| intros a' Ha'; apply KSH; left; lia]|].
    eapply KE.shw_keepA; [exact W4| lia| lia| intros a' Ha'; apply KSH; left; lia].
  Qed.

  (** pslotsA across presFA AI F (winVA F) (the four runs at s1 + 0 / 176 / 240 / 368, inside [s1, s1 + 536)) *)
  Lemma pslotsA_keepA : forall F m m',
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (winVA F) m m' -> pslotsA F m -> pslotsA F m'.
  Proof.
    intros F m m' AOK ES T47 PR (s & SC & R1 & R2 & R3 & R4).
    destruct (keeps_presFA F m m' AOK PR) as (KS & _ & _).
    pose proof (AF.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
    unfold pslotsA. exists s. split; [exact SC|].
    unfold AF.A_SLOT_RUN1, AF.A_SLOT_RUN2, AF.A_SLOT_RUN3, AF.A_SLOT_RUN4 in *.
    split; [eapply KE.cells_keepA; [exact R1| rewrite Z1; intros x Hx; apply KS; cbv delta [AF.A_SLOT_RUN1 AF.A_SLOT_RUN2 AF.A_SLOT_RUN3 AF.A_SLOT_RUN4] in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; lia]|].
    split; [eapply KE.cells_keepA; [exact R2| rewrite Z2; intros x Hx; apply KS; cbv delta [AF.A_SLOT_RUN1 AF.A_SLOT_RUN2 AF.A_SLOT_RUN3 AF.A_SLOT_RUN4] in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; lia]|].
    split; [eapply KE.cells_keepA; [exact R3| rewrite Z3; intros x Hx; apply KS; cbv delta [AF.A_SLOT_RUN1 AF.A_SLOT_RUN2 AF.A_SLOT_RUN3 AF.A_SLOT_RUN4] in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; lia]|].
    eapply KE.cells_keepA; [exact R4| rewrite Z4; intros x Hx; apply KS; cbv delta [AF.A_SLOT_RUN1 AF.A_SLOT_RUN2 AF.A_SLOT_RUN3 AF.A_SLOT_RUN4] in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; lia].
  Qed.
End ArmTopKitA.

(* ===================================================================== *)
(** ** v2 (                  ;           agreed       ):          's arm-level helpers of AU_A25_top (its cut
                                               md5         ,                     ; credit          ), word for word from
    its line 3 on, under its own imports, with ONE change: EXIT25 is generalized to exit_genA over (k : N) (Z.of_N k for
    25; the proof never computes with 25). pslotsA_presF / pscratchA_presF stay (weaker premises than v1's _keepA:
    actx_siteA / no actx; same facts). Section binders: librep hp AI glob_shzA, Hypotheses LR_FRAMEc, LR_VM (A_minvA's
    LR_FRAME / LR_VM texts) and LAWS : AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA. *)
(* ===================================================================== *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.   (* u8_val_range (11-15 A_endA's import) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2.   (* r2 home of 11-15 H_flag's flag_val / flag_vmc *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA ArmFrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA ArmReadA A_zallocA PenvKeepA RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_flag_specA_r2 dsl_flag_specA_r2_proof dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 dsl_hclear_segA_r2 acct_tailK_r2 acct_tailK_r2_proof AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL.   (* account_funA, fl_relA, accountD_eqA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require PSpFrame.   (* acct_vmc, acct_digest (the tail's V record) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require P_fr_core.   (* norm_rc_small, fnv_fold2_acct *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require P_aflag.   (* flag_wf, flag_pre_next *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpPres ShadowKitA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ArmKit25A.   (* dvcbn, vm_rel_from *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST of the vocabulary *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import AFpkTacA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Section ArmTopHelpersA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.

  (* ====================================================================== *)
  (** ** arm-level helpers (AU inlined arm; no 11-15 twin: 11-15's arm ran in dsl_step's frame).
      A step that keeps the client addresses outside V (presFA F (winVA F)) keeps target_run's slots and scratch; a step
      writing only V and the stack window closes MemInvAc (closeVS); the accounting tail's continuation gives arm_postA
      (exit_genA; EXIT25 of AU_A25 = exit_genA 25). *)
  (* ====================================================================== *)
  Lemma bytes_at_presF : forall F W (m m' : mem) A bs, presFA AI F W m m' -> Mem.bytes_at psegs m A bs ->
    (forall a, A <= a < A + Z.of_nat (length bs) -> aclientA AI F W a) -> Mem.bytes_at psegs m' A bs.
  Proof.
    intros F W m m' A bs PR (H0 & H1 & HB) CL. split; [exact H0|]. split; [exact H1|]. intros i Hi.
    rewrite <- (HB i Hi). unfold Mem.mrd.
    rewrite (proj1 (PR (A + Z.of_nat i) ltac:(lia) (CL (A + Z.of_nat i) ltac:(lia)))). reflexivity.
  Qed.

  Lemma wr_at_presF : forall F W (m m' : mem) A n, presFA AI F W m m' -> Mem.wr_at psegs m A n ->
    (forall a, A <= a < A + n -> aclientA AI F W a) -> Mem.wr_at psegs m' A n.
  Proof.
    intros F W m m' A n PR (H0 & H1 & HW) CL. split; [exact H0|]. split; [exact H1|]. intros i Hi.
    apply (proj2 (PR (A + i) ltac:(lia) (CL (A + i) ltac:(lia)))). apply HW. exact Hi.
  Qed.

  Lemma rw_cells_presF : forall F W (m m' : mem) A cs, presFA AI F W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A cs ->
    (forall a, A <= a < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) -> aclientA AI F W a) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' A cs.
  Proof.
    intros F W m m' A cs PR RC CL. pose proof RC as [[Hwf (H0 & H1 & _)] _].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length cs Hwf) as CLn. rewrite CLn in H1.
    eapply A_hsiteA.rw_cells_agreeA; [exact RC|]. intros a Ha. exact (proj1 (PR a ltac:(lia) (CL a Ha))).
  Qed.

  Lemma shz0_presF : forall F W (m m' : mem) P len, presFA AI F W m m' -> shz0 psegs m P len ->
    (forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) -> aclientA AI F W a) -> shz0 psegs m' P len.
  Proof.
    intros F W m m' P len PR H CL. unfold shz0, u8ro in *. eapply bytes_at_presF; [exact PR| exact H|].
    rewrite repeat_length. exact CL.
  Qed.

  Lemma shw_presF : forall F W (m m' : mem) P len, presFA AI F W m m' -> ShadowWrA.shw psegs m P len ->
    (forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) -> aclientA AI F W a) -> ShadowWrA.shw psegs m' P len.
  Proof. intros F W m m' P len PR H CL. unfold ShadowWrA.shw in *. eapply wr_at_presF; [exact PR| exact H| exact CL]. Qed.

  (** the shadow of an 8-aligned client range is client (aclientA's last clause) *)
  Lemma client_shA : forall F W P len a, 0 <= P -> P mod 8 = 0 -> 0 < len ->
    (forall a', P <= a' < P + len -> ((ac_sp F <= a' < 2^47)
        \/ (exists b, In b (ac_fk F) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= a'
                      < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                        + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b)) /\ ~ W a') ->
    shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) -> aclientA AI F W a.
  Proof.
    intros F W P len a P0 P8 L0 H Ha. rewrite A_minvA.nshz_val in Ha by lia.
    assert (EQ : forall k, 0 <= k -> shadow_of (P + 8 * k) = shadow_of P + k)
      by (intros k Hk; unfold shadow_of; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shr3_add by lia; lia).
    assert (B : P + 8 * (a - shadow_of P) < P + len) by (clear - Ha P8 P0 L0; Z.div_mod_to_equations; lia).
    destruct (H (P + 8 * (a - shadow_of P)) ltac:(lia)) as [HC NW].
    unfold aclientA. right; right; right; right. exists (P + 8 * (a - shadow_of P)). split; [exact HC|]. split; [exact NW|].
    rewrite EQ by lia. lia.
  Qed.

  (** target_run's slots (at s1 = sp, above V) across a step that keeps the client addresses outside V *)
  Lemma pslotsA_presF : forall F (m m' : mem), 0 <= ac_sp F -> ac_sp F <= ac_s1 F -> ac_s1 F + 536 <= 2^47 ->
    V_A F + A_V_SIZE <= ac_sp F -> presFA AI F (winVA F) m m' -> pslotsA F m -> pslotsA F m'.
  Proof.
    intros F m m' L0 L1 L2 L3 PR (sl & SC & R1 & R2 & R3 & R4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size sl) as (Z1 & Z2 & Z3 & Z4).
    assert (CL : forall a, ac_s1 F <= a < ac_s1 F + 536 -> aclientA AI F (winVA F) a)
      by (intros a Ha; unfold aclientA; left; split; [lia| unfold winVA; lia]).
    exists sl. split; [exact SC|]. unfold slots_cellsA.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
    split; [| split; [| split]]; (eapply rw_cells_presF; [exact PR| eassumption|]); intros a Ha; apply CL;
      rewrite ?Z1, ?Z2, ?Z3, ?Z4 in Ha; lia.
  Qed.

  (** target_run's scratch (r4: with the runs' shadow) across a step that keeps the client addresses outside V *)
  Lemma pscratchA_presF : forall F (m m' : mem), actx_siteA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (winVA F) m m' -> pscratchA F m -> pscratchA F m'.
  Proof.
    intros F m m' AS S1 L2 PR ((j1 & C1) & (j2 & C2) & (j3 & C3) & (j4 & C4) & (j5 & C5) & FB & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    pose proof AS as (A32 & ALO & ALS & _ & _ & FR32 & _ & _ & _ & FKA & (cf & INF & VSZ) & _ & _ & _ & VIM & _ & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (FKA _ INF) as FK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (IH0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (F0 : 0 <= ac_fr F) by lia.
    assert (VT : V_A F + A_V_SIZE <= ac_sp F) by (unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia).
    assert (SS0 : 0 <= ac_s1 F) by (unfold ARM_STACK_A in *; lia).
    assert (S8 : forall k, k mod 8 = 0 -> (ac_s1 F + k) mod 8 = 0)
      by (intros k Hk; rewrite S1; clear - A32 Hk; Z.div_mod_to_equations; lia).
    assert (CL1 : forall a, ac_s1 F + 112 <= a < ac_s1 F + 536 -> aclientA AI F (winVA F) a)
      by (intros a Ha; unfold aclientA; left; split; [lia| unfold winVA; lia]).
    assert (INB : forall a', ac_fr F + 32 <= a' < ac_fr F + 480 -> exists b, In b (ac_fk F)
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= a'
                     < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b).
    { intros a' Ha'. eexists. split; [exact INF|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]. lia. }
    assert (CLL : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> aclientA AI F (winVA F) a).
    { intros a Ha. unfold aclientA. right; right; left. destruct (INB a Ha) as (b & Hb & Hr). exists b.
      split; [exact Hb|]. split; [exact Hr| unfold winVA, V_A, A_V_OFF; lia]. }
    assert (CLS : forall k len, k mod 8 = 0 -> 112 <= k -> k + len <= 536 -> 0 < len ->
       forall a, shadow_of (ac_s1 F + k) <= a < shadow_of (ac_s1 F + k) + Z.of_nat (nshz (ac_s1 F + k) len) -> aclientA AI F (winVA F) a).
    { intros k len K8 K1 K2 K3 a Ha. eapply (client_shA F (winVA F) (ac_s1 F + k) len a); [lia| apply S8; exact K8| exact K3| | exact Ha].
      intros a' Ha'. split; [left; lia| unfold winVA; lia]. }
    assert (FB' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (shadow_of (ac_fr F) + 4) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells).
    { eapply rw_cells_presF; [exact PR| exact FB|]. intros a Ha.
      assert (FBS : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) = 56)
        by (vm_compute; reflexivity).
      rewrite FBS in Ha.
      assert (SH4 : shadow_of (ac_fr F + 32) = shadow_of (ac_fr F) + 4).
      { replace (ac_fr F + 32) with (ac_fr F + 8 * 4) by lia. unfold shadow_of.
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shr3_add by (clear - FR32 F0; Z.div_mod_to_equations; lia). lia. }
      assert (NS : Z.of_nat (nshz (ac_fr F + 32) 448) = 56)
        by (rewrite A_minvA.nshz_val by lia; clear - FR32 F0; Z.div_mod_to_equations; lia).
      eapply (client_shA F (winVA F) (ac_fr F + 32) 448 a); [lia| clear - FR32 F0; Z.div_mod_to_equations; lia| lia| | rewrite SH4, NS; lia].
      intros a' Ha'. split; [right; exact (INB a' ltac:(lia))| unfold winVA, V_A, A_V_OFF; lia]. }
    unfold pscratchA.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS in *.
    split; [exists j1; eapply rw_cells_presF; [exact PR| exact C1|]; intros a Ha; apply CL1;
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
    split; [exists j2; eapply rw_cells_presF; [exact PR| exact C2|]; intros a Ha; apply CL1;
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
    split; [exists j3; eapply rw_cells_presF; [exact PR| exact C3|]; intros a Ha; apply CL1;
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
    split; [exists j4; eapply rw_cells_presF; [exact PR| exact C4|]; intros a Ha; apply CL1;
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
    split; [exists j5; eapply rw_cells_presF; [exact PR| exact C5|]; intros a Ha; apply CLL;
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
    split; [exact FB'|].
    split; [eapply shz0_presF; [exact PR| exact Z1| apply CLS; first [reflexivity| lia]]|].
    split; [eapply shw_presF; [exact PR| exact W1| apply CLS; first [reflexivity| lia]]|].
    split; [eapply shz0_presF; [exact PR| exact Z2| apply CLS; first [reflexivity| lia]]|].
    split; [eapply shw_presF; [exact PR| exact W2| apply CLS; first [reflexivity| lia]]|].
    split; [eapply shz0_presF; [exact PR| exact Z3| apply CLS; first [reflexivity| lia]]|].
    split; [eapply shw_presF; [exact PR| exact W3| apply CLS; first [reflexivity| lia]]|].
    split; [eapply shz0_presF; [exact PR| exact Z4| apply CLS; first [reflexivity| lia]]|].
    eapply shw_presF; [exact PR| exact W4| apply CLS; first [reflexivity| lia]].
  Qed.

  (** a write window of the stack below sp (above the run's floor page) and V *)
  Definition VSw (F : actxA) (iv : Z * Z) : Prop :=
    (ac_lo F + 4096 <= fst iv /\ snd iv <= ac_sp F) \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE).

  Lemma dj_VS : forall F W A n, Forall (VSw F) W ->
    (A + n <= ac_lo F + 4096 \/ ac_sp F <= A) -> (A + n <= V_A F \/ V_A F + A_V_SIZE <= A) -> disjoint_from W A n.
  Proof.
    intros F W A n HW H1 H2. induction HW as [|[l h] W' X _ IH]; cbn [disjoint_from]; [exact I|].
    split; [unfold VSw in X; cbn [fst snd] in X; lia| exact IH].
  Qed.

  Lemma VS_warm : forall F W, Forall (VSw F) W -> A_minvA.warmA F W [].
  Proof. intros F W HW. eapply Forall_impl; [| exact HW]. intros iv [X|X]; [left| right; right; left]; exact X. Qed.

  (** MemInvAc after a step that wrote only V and the stack window (A_minvA.minvc_close_armA, its frame facts here) *)
  Lemma closeVS : forall F RNG (d d' : DS) s (m m' : mem) W (c c' : vmc) LA LBL errv,
    A_minvA.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> Forall (VSw F) W ->
    Mem.mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAc librep hp AI glob_shzA F RNG d' s m' c'.
  Proof.
    intros F RNG d d' s m m' W c c' LA LBL errv MO AS MU WM HW MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN.
    pose proof LAWS as [_ _ GSF ACIF ACIB _ _ _ _ _ _ _ _].
    pose proof MO as (_ & _ & _ & _ & SCR & HP & _ & _ & SO & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _).
    fold (A_minvA.LBa F LA LBL) in HP.
    pose proof AS as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _ & _ & _ & VIM & VAB & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (FKA _ INF) as FK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (VT : V_A F + A_V_SIZE <= ATOP) by (unfold V_A, A_V_OFF, A_V_SIZE; lia).
    assert (IMG : forall A n, A + n <= AddrAU.img_hi -> disjoint_from W A n).
    { intros A n H. apply (dj_VS F); [exact HW| left| left]; unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia. }
    assert (SHI : shadow_of (ac_sp F - ARM_STACK_A) + Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A) <= 17594333495296
                  /\ 2147450880 <= shadow_of (ac_sp F - ARM_STACK_A)).
    { rewrite A_minvA.nshz_val by (unfold ARM_STACK_A in *; lia). rewrite A_minvA.shadow_of_div. unfold SHB, ARM_STACK_A in *.
      clear - ALS AAB AB47 ALO AL. Z.div_mod_to_equations. lia. }
    assert (DSH : disjoint_from W (shadow_of (ac_sp F - ARM_STACK_A)) (Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A))).
    { apply (dj_VS F); [exact HW| left; unfold ARM_STACK_A in *; lia|].
      destruct FK as [[K1 K2]|[K1 K2]]; [right| left]; unfold V_A, A_V_OFF, A_V_SIZE in *; lia. }
    assert (SO' : StdioFilesA.stdout_file m' (psa_so s)).
    { eapply (A_hsiteA.stdout_file_munchA W m m'); [exact SO| exact MU| exact WM| apply IMG| apply IMG];
        apply Z.leb_le; vm_compute; reflexivity. }
    assert (SCR' : scratch_okA m' d' LA).
    { eapply (A_hsiteA.scratch_okA_munchA W m m' d d' LA); [exact SCR| exact ET| exact MU| exact WM| | | | |].
      1-4: apply IMG; apply Z.leb_le; vm_compute; reflexivity.
      intros [[p A0] k] Hb.
      assert (HbL : In (p, A0, k) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (A_minvA.blkA_range AI _ _ _ F LA LBL m _ HP HbL) as (BK & BS & BT).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (A_minvA.In_LBa_l _ _ _ _ HbL) (A_minvA.In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DJ.
      cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
      unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
      apply (dj_VS F); [exact HW| left; unfold ARM_STACK_A in *; lia| unfold V_A, A_V_OFF, A_V_SIZE in *; lia]. }
    assert (SZ' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0, shz0, u8ro in *.
      eapply Frame.bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length. exact DSH. }
    eapply (A_minvA.minvc_close_armA librep hp AI glob_shzA LR_FRAMEc LR_VM GSF ACIF ACIB F RNG d d' s s m m' W [] c c' LA LBL errv
              MO AS MU WM (VS_warm F W HW));
      first [ exact MI' | exact ST' | exact SO' | exact SZ' | exact SCR' | exact V' | exact REL' | exact WF'
            | exact EAR | exact EHV | exact EA | exact EH | exact ET | exact EB | exact EP | exact EC | exact ES | exact EN
            | reflexivity | intros iv [] ].
  Qed.

  (** the accounting block keeps what the invariant's frame reads *)
  Lemma account_keepA : forall (d : DS) opn r, let d' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA opn r d in
    d_arena d' = d_arena d /\ d_h d' = d_h d /\ d_t d' = d_t d /\ d_blocks d' = d_blocks d /\ d_prog d' = d_prog d
    /\ d_cfg d' = d_cfg d /\ d_sched32 d' = d_sched32 d /\ d_alloc_n d' = d_alloc_n d.
  Proof.
    intros d opn r. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA. cbv zeta.
    destruct (norm_rc r =? DSL_OK); [| destruct (norm_rc r =? DSL_LIBERR)]; destruct d; cbn; repeat split; reflexivity.
  Qed.

  (** the join: the accounting tail's continuation (acct_tailK_r2.tailKA) gives the arm's post. The arm's own steps keep
      the client addresses outside V from the entry memory m0 on (PR04), so the slots and the scratch come from m0 *)
  Lemma exit_genA : forall (k : N) (F : actxA) RNG RNG4 (d d4 : DS) s4 (m0 m4 : mem) c4 (rcv : Z)
      (ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> 0 <= rcv <= 2 ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    AFpZone.fpk (ac_L F) RNG RNG4 ->
    MemInvAc librep hp AI glob_shzA F RNG4 d4 s4 m4 c4 -> pslotsA F m0 -> pscratchA F m0 ->
    presFA AI F (winVA F) m0 m4 -> dinv d4 -> arm_frame d d4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tailKA
      (fun ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG4
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N k) rcv d4) s4
                    (fun r1 s1 R1 ms1 => AFpZone.fpk (ac_L F) RNG R1 /\ arm_postA librep hp AI glob_shzA F k d m0 gp tp s0 r1 s1 R1 ms1) ms')
      F RNG4 c4 FR fc m4 (Z.of_N k) rcv ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6.
  Proof.
    intros k F RNG RNG4 d d4 s4 m0 m4 c4 rcv ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc
           AOK S1SP SLT FRM RCB NOK NLE NSK FK4 MC4 PSL0 PSC0 PR04 DI4 AF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tailKA.
    intros m5 y10 y11 y12 V5 MU5 WM5 MI5.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
    apply (A_hsiteA.implMDA_run RNG4 _ (fun d0 => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N k) rcv d0)));
      [intros st0; reflexivity|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    split; [exact FK4|].
    pose proof (actx_okA_site F AOK) as AS.
    destruct (proj1 (A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG4 d4 s4 m4 c4) MC4) as (LA & LBL & errv & MO).
    pose proof MO as (V4 & REL4 & WF4 & _ & _ & HP4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST4 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _ & _ & _ & _ & VIM & VAB & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (FKA _ INF) as FK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (VT : V_A F + A_V_SIZE <= ac_sp F) by (unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia).
    set (c5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_vmc c4 (Z.of_N k) rcv) in *.
    set (d5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N k) rcv d4).
    assert (HW : Forall (VSw F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA, VSw.
      constructor; [right; cbn [fst snd]; unfold A_V_SIZE; lia|]. constructor; [right; cbn [fst snd]; unfold A_V_SIZE; lia| constructor]. }
    assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)).
    { eapply Frame.stk_transport_disjoint; [exact ST4| exact MU5| exact WM5|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA. cbn [disjoint_from].
      unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *. repeat split; try lia. }
    pose proof (account_keepA d4 (Z.of_N k) rcv) as (EA & EH & ET & EB & EP & EC & ES & EN). fold d5 in EA, EH, ET, EB, EP, EC, ES, EN.
    assert (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5).
    { unfold c5, d5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_vmc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_core.norm_rc_small rcv) by exact RCB.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_core.fnv_fold2_acct. unfold DSL_OK, DSL_LIBERR.
      destruct (Z.eqb_spec rcv 0); [subst rcv| destruct (Z.eqb_spec rcv 1); [subst rcv|]]; cbn [orb Z.eqb]; vm_rel_from REL4. }
    assert (WF5 : vm_wf d5).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_digest_range (d_digest d4) (Z.of_N k) rcv) as DR0.
      unfold d5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_core.norm_rc_small rcv) by exact RCB.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_core.fnv_fold2_acct. unfold DSL_OK, DSL_LIBERR.
      pose proof (af_n_ok _ _ AF) as AN1. pose proof (af_n_liberr _ _ AF) as AN2. pose proof (af_n_skip _ _ AF) as AN3.
      pose proof (af_budget _ _ AF) as AB0.
      destruct WF4; destruct (Z.eqb_spec rcv 0); [subst rcv| destruct (Z.eqb_spec rcv 1); [subst rcv|]]; constructor; dvcbn;
        try assumption; try lia. }
    assert (MC5 : MemInvAc librep hp AI glob_shzA F RNG4 d5 s4 m5 c5).
    { eapply (closeVS F RNG4 d4 d5 s4 m4 m5 _ c4 c5 LA LBL errv MO AS MU5 WM5 HW MI5 ST5 V5 REL5 WF5);
        first [reflexivity| assumption]. }
    assert (PR45 : presFA AI F (winVA F) m4 m5).
    { apply (A_minvA.presF_armA AI F RNG4 s4 LA LBL m4 m5 _ [] HP4 AS MU5 WM5 (VS_warm F _ HW)). intros iv []. }
    assert (PR05 : presFA AI F (winVA F) m0 m5) by (eapply (ASpPres.presFA_trans AI); [exact PR04| exact PR45]).
    unfold arm_postA. cbv beta iota.
    exists ra, t0, t1, t2, y10, y11, y12, a3, a4, a5, a6, a7, s2, s3, (wz rcv), (wz (Z.of_N k)), s9, t3, t4, t5, t6, FR, fc, m5.
    split; [reflexivity|]. split; [exact FRM|].
    split; [exists c5; exact MC5|].
    split; [eapply (pslotsA_presF F m0 m5); [unfold ARM_STACK_A in *; lia| lia| exact SLT| exact VT| exact PR05| exact PSL0]|].
    split; [eapply (pscratchA_presF F m0 m5); [exact AS| exact S1SP| exact SLT| exact PR05| exact PSC0]|].
    split; [eapply (ASpPres.presFA_weaken AI F (winVA F) (winArmA F) m0 m5 PR05); intros a Ha; left; exact Ha|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.fl_relA. exists rcv, d4.
    split; [exact RCB|]. split; [exact DI4|]. split; [exact AF| reflexivity].
  Qed.

  (** at an arm's entry (sp = ac_sp F, V = V_A F, P = to_bytes (d_prog d)): the premises the AU byte-read sites
      (Sites.dsl_u8_specA_r2 / dsl_flag_specA_r2) take, from arm_stmtA's actx_okA / fpA and the opened invariant *)
  Lemma entry_sitesA : forall F RNG (d : DS) s (m : mem) c,
    actx_okA F -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d s m c -> 0 < Z.of_nat (length (d_prog d)) ->
    let P := to_bytes (d_prog d) in
    VAT psegs m (V_A F) c /\ u8ro psegs m (mv_prog c) P /\ Mem.mem_inv psegs m /\ u8_pre (V_A F) c P /\ flag_ok c
    /\ stk psegs m (ac_lo F) (ac_sp F) /\ ac_lo F + 4096 <= ac_sp F /\ ATOP <= ac_lo F /\ V_A F + VSIZE <= ac_lo F
    /\ mv_prog c + mv_prog_len c <= ac_lo F /\ 0 < mv_prog_len c
    /\ shbase_ok psegs m /\ shz0 psegs m (V_A F) VSIZE /\ shz psegs m (mv_prog c) (mv_prog_len c)
    /\ amem_rng (V_A F) VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c) /\ AddrAU.img_hi <= V_A F
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_lo F) (ac_sp F - ac_lo F)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (V_A F) VSIZE
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (mv_prog c) (mv_prog_len c)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))).
  Proof.
    intros F RNG d s m c AOK FP MC PLP P.
    pose proof (actx_okA_site F AOK) as ASITE.
    destruct (proj1 (A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _ & _ & HP & _ & _ & _ & _ & _ & IB1 & IB2 & IB3 & _ & _ & MI & STK & _).
    fold (A_minvA.LBa F LA LBL) in HP.
    pose proof (@ATOP_lo rc) as AL.
    pose proof FP as (FSTK & _ & FIMG & _ & _ & FV & FVS & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c ASITE MC PLP)
      as (WFC & PRE & PB1 & SHB1 & SZV1 & SZP1 & RV1 & RP1 & VIM1 & PL1).
    pose proof REL as (E1 & E2 & _).
    assert (FOK : flag_ok c).
    { unfold flag_ok. pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
      rewrite EB, ENB. split; [exact (vw_bits _ WF)| exact (vw_nbits _ WF)]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (A_minvA.In_LBa_fk _ _ _ _ INF))
      as (VB0 & _ & VBB).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VB0, VBB.
    pose proof (A_minvA.blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                     (A_minvA.LBa F LA LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply A_minvA.In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL) as RPG.
    rewrite E1, E2 in RPG. unfold zlength in *.
    split; [exact V|]. split; [exact PB1|]. split; [exact MI|]. split; [exact PRE|]. split; [exact FOK|]. split; [exact STK|].
    split; [unfold ARM_STACK_A in *; lia|]. split; [lia|].
    split; [unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *; lia|].
    split; [rewrite E1, E2; lia|]. split; [exact PL1|].
    split; [exact SHB1|]. split; [exact SZV1|]. split; [exact SZP1|]. split; [exact RV1|]. split; [exact RP1|]. split; [exact VIM1|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    split; [exact FIMG|]. split; [exact FV|]. split; [exact FVS|].
    split; rewrite E1, E2; apply RPG; lia.
  Qed.

End ArmTopHelpersA.
