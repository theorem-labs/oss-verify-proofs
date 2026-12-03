(*                          (                ,    ): THE r2 PROOF of frag_RE_stmtA (                            , placed
   in       at                           ), the end of a repeat at target_run+0x62ec.                 11-15 ASan
   D17b/DUA/Sp/A_fr_RE.v (       , replay-free;           's relabelled base relabel/e5, 0 replay lines; its header follows).
   WHAT DIFFERS FROM THE 11-15 PROOF (r2 has ONE flag word,        /                  ):
   - the statement: no [status] argument, no status bound, no x19 (s3 = 8208 and s4 = config_len are fixed in the r2 file);
     flags_slotsA T af is the one equation at_f256 T = zb af;
   - the walk is my r2 Tr2/Sp/A_tr_RE (one flag cell at s1 + 256, config[0] & 3 at s1 + 368, rep at s1 + 480; r2 lregs0 of
     A_tr_J takes the fake frame base FB, not its shadow);
   - the flag store's window is [s1 + 256, s1 + 264) (11-15: [s1 + 248, s1 + 264)); the frame words after it by            's
     r2 ASpKitB.slots_set_flagsA (one argument set_flagsA T af), read by ASpKitB.slots_reA (256 / 368 / 480);
   - imports: the r2 statement module Tr2/Seg/A_S10_SRE replaces the 11-15 ASpFrags; A_SegBase (spctx_okA, sprivXA, the cut
     points). Everything else keeps the 11-15 route and lemma names. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 DRAFT over the
   mover's twin of           's                (frag_RE, the end of a repeat), PORTED TO THE ORIGINAL. [...] the frame
   predicate is [sprivXA]: the contract's frame with the flag words replaced (ASpKitB.slots_set_flagsA on the low words,
   the rest untouched), [sprestA] by ASpKitS.sprestA_eqonA, the arms' locals by a local [afkA_eqonA]. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitB ASpKitS A_tr_J A_tr_RE ASpKitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmReadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_S10_SRE.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

Section FrRE.
  Context {rc : runConstT}.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.

  (** the arms' locals in the fake frame across a step that keeps their bytes and their shadow (11-15, unchanged:
      r2 A_FK_LOC = 32, A_FK_LOCSZ = 448, fkloc_shcells 56 bytes) *)
  Lemma afkA_eqonA : forall F m m', afkA F m ->
    (forall a, (ac_fr F + 32 <= a < ac_fr F + 480) \/ (shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60) -> eqon m m' a) ->
    afkA F m'.
  Proof.
    intros F m m' ((bs & HB) & HS) K. split.
    - exists bs. eapply rw_cells_eqon; [exact HB|]. intros a Ha. cbn [cells_size csize] in Ha.
      unfold A_FK_LOC, A_FK_LOCSZ in Ha. rewrite Nat.add_0_r in Ha. change (Z.of_nat 448) with 448 in Ha. apply K. left. lia.
    - eapply rw_cells_eqon; [exact HS|]. intros a Ha. rewrite fkloc_shcells_size in Ha. change (Z.of_nat 56) with 56 in Ha.
      apply K. right. lia.
  Qed.

  Lemma frag_RE_proofA : frag_RE_stmtA hp AI glob_shzA.
  Proof.
    unfold frag_RE_stmtA.
    intros F K SPE RNG d st m T sv rep any_failed x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 FR fc
      SP FP SUM SPR SLI FLG ERP DC REPB.
    destruct SUM as ((c & V & REL & WF & AR & HP & ST0 & SHZV & BASE & VHU) & DAR & DLV).
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & KR & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19
                       & E20 & _).
    pose proof BASE as (errv & _ & _ & _ & _ & IB1 & IB2 & IB3 & _ & _ & MEMI & STK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    destruct (frame_ctxA _ _ _ _ SP FP) as (S1L & S1H & RS1).
    pose proof SLI as (_ & _ & _ & _ & _ & RL & _).
    destruct (sprivXA_open _ _ _ _ _ SPR) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & FSZ & AF0 & SR0 & AK0).
    pose proof (aframe_loA _ _ _ _ _ _ _ _ _ AF0) as P1.
    destruct (slots_reA _ _ _ _ _ P1) as (SLF & SLL & SLR).
    (* V's record is well formed *)
    assert (WFC : vmc_wf c).
    { pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F [] [] m (ac_buf F) ltac:(unfold LBa; rewrite !app_nil_r; exact HP)
                    ltac:(apply in_or_app; left; exact INB)) as (BK & _ & BB).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BK.
      pose proof (vw_prog_len _ WF). pose proof (vw_cfg_len _ WF).
      eapply (ArmReadA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF); try exact AR;
        [unfold Prelim.zlength in *; lia..| exact (proj1 (ArmReadA.VAT_lengthsA (fun _ _ _ _ _ => True) glob_shzA _ _ _ V))]. }
    rewrite ERP in SLR.
    (* r2: one flag word *)
    set (af' := if mv_failed c =? 0 then at_f256 T else 1).
    change (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 8208) (Z_to_bv 64 (zlength (k_cfg K))) x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 8208) (Z_to_bv 64 (zlength (k_cfg K))) x28 x29 x30 x31).
    change (Z_to_bv 64 A_TR_RE) with (Z_to_bv 64 A_TR_RE0).
    apply (A_tr_RE RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (at_f256 T) (at_c03 T) rep c m FR fc
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 8208) (Z_to_bv 64 (zlength (k_cfg K))) x28 x29 x30 x31).
    1: exact VIM.
    1: unfold VSIZE, A_V_SIZE, ARM_STACK_A in *; lia.
    1: exact V.
    1: exact WFC.
    1: exact FP6.
    1: exact MEMI.
    1, 2: unfold ARM_STACK_A in *; lia.
    1: exact RS1.
    1: exact SLF.
    1: exact SLL.
    1: exact SLR.
    1: rewrite FLG; destruct any_failed; cbn; lia.
    1: rewrite RL; lia.
    1: lia.
    intros m' y11 y12 V' SLN MU WM MI'. apply ExecF.evtF_done.
    exists y11, y12, m', (set_flagsA T af').
    assert (WRF : win_rf (ac_s1 F + 256) (ac_s1 F + 264) [(ac_s1 F + 256, ac_s1 F + 264)]).
    { constructor; [cbn; lia| constructor]. }
    assert (HA : win_amem [(ac_s1 F + 256, ac_s1 F + 264)]).
    { eapply win_rf_amem; [exact WRF| unfold HIGHMEM_LO, ARM_STACK_A in *; lia| lia]. }
    assert (DB : forall A k, A + k <= ac_s1 F + 256 -> disjoint_from [(ac_s1 F + 256, ac_s1 F + 264)] A k).
    { intros A k HAk. cbn. split; [lia| exact I]. }
    assert (DA : forall A k, ac_s1 F + 264 <= A -> disjoint_from [(ac_s1 F + 256, ac_s1 F + 264)] A k).
    { intros A k HAk. cbn. split; [lia| exact I]. }
    (* a byte outside the flag word is kept *)
    assert (EQO : forall a, 0 <= a < 2^64 -> (a < ac_s1 F + 256 \/ ac_s1 F + 264 <= a) -> eqon m m' a).
    { intros a Ha Hx. apply (eqon_munchA [(ac_s1 F + 256, ac_s1 F + 264)]); [exact MU| exact WM| exact Ha|].
      cbn [outside]. split; [lia| exact I]. }
    (* the stack up to the frame's top at the new memory: around the stored word *)
    assert (STK' : stk psegs m' (ac_lo F) (ac_sp F)).
    { pose proof (stk_split _ _ _ (ac_s1 F + 256) _ STK ltac:(unfold ARM_STACK_A in *; lia)) as (ZA & ZB).
      pose proof (stk_split _ _ _ (ac_s1 F + 264) _ ZB ltac:(lia)) as (_ & ZC).
      eapply stk_merge; [eapply stk_munchA; [exact ZA| exact MU| exact WM| apply DB; lia]| | unfold ARM_STACK_A in *; lia].
      eapply stk_merge; [| eapply stk_munchA; [exact ZC| exact MU| exact WM| apply DA; lia]| lia].
      pose proof (stk_of_rw_cells _ _ _ _ SLN) as SN. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SN.
      replace (ac_s1 F + 256 + 8) with (ac_s1 F + 264) in SN by lia. exact SN. }
    split.
    { replace (rep =? at_c03 T) with (rep + 1 =? k_repeats K)
        by (rewrite RL; destruct (Z.eqb_spec rep (k_repeats K - 1)); destruct (Z.eqb_spec (rep + 1) (k_repeats K)); lia).
      reflexivity. }
    split.
    { split; [exists (vcells c); split; [exact V'| apply Nat2Z.inj; rewrite vcells_size; reflexivity]|].
      split; [eapply shz0_munch_band; [exact SHZV| exact MU| exact HA| | |]; unfold V_A, A_V_OFF, A_V_SIZE in *; lia|].
      split; [eapply statics0A_munch_rf; [exact ST0| exact MU| exact WRF| unfold ARM_STACK_A in *; lia]|].
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
        constructor; [| constructor]. cbn [fst snd]. left. left. unfold ARM_STACK_A in *. lia. }
      pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F [] [] m (ac_buf F) ltac:(unfold LBa; rewrite !app_nil_r; exact HP)
                    ltac:(apply in_or_app; left; exact INB)) as (BK & _ & BB).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
      split; [| eapply vhull_okA_mono; [exact VHU| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl]].
      eapply (BaseA_munch_rfI AI glob_shzA GS_FRAME); [exact BASE| exact MU| exact WM| exact MI'| exact WRF| | | | | | | | | | | exact STK'].
      all: first [exact AB47| exact ALO| exact IB3| exact BB| (unfold ARM_STACK_A in *; lia)]. }
    split.
    { eapply (sprivXA_close F SPE (set_flagsA T af') X0 hv0 sn0 sw0 h20 fsv0 sv m' FSZ).
      - apply aframe_ofA.
        + eapply slots_set_flagsA; [exact P1| exact MU| | exact SLN]. constructor; [cbn; lia| constructor].
        + eapply rw_cells_munchD; [exact (aframe_hiA _ _ _ _ _ _ _ _ _ AF0)| exact MU| apply DA; lia].
      - pose proof (div8_bounds (ac_fr F)). pose proof (div8_bounds (ac_sp F)). pose proof (div8_bounds SPE).
        eapply sprestA_eqonA; [exact SR0| | | |].
        (*      (a4: 2.001 s u for one `apply EQO; ...; lia` sentence): the unfold, the apply and each lia are sentences *)
        + intros a Ha. unfold ARM_STACK_A in *. apply EQO.
          * lia.
          * lia.
        + intros a Ha. unfold ARM_STACK_A in *. apply EQO.
          * lia.
          * lia.
        + intros a Ha. rewrite shadow_of_div in Ha. unfold SHB, HIGHMEM_LO, ARM_STACK_A in *. apply EQO.
          * lia.
          * lia.
        + intros a Ha. unfold nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
          rewrite shadow_of_div in Ha.
          unfold SHB, HIGHMEM_LO, ARM_STACK_A in *. apply EQO.
          * Z.div_mod_to_equations; lia.
          * Z.div_mod_to_equations; lia.
      - pose proof (div8_bounds (ac_fr F)).
        eapply afkA_eqonA; [exact AK0|]. intros a Ha. rewrite shadow_of_div in Ha.
        unfold SHB, HIGHMEM_LO, ARM_STACK_A in *. apply EQO.
        + lia.
        + lia. }
    split; [exact SLI|].
    split.
    { unfold flags_slotsA. cbn [at_f256 set_flagsA]. unfold af'. rewrite E20, FLG.
      destruct (d_failed d), any_failed; cbn; reflexivity. }
    split; [cbn; exact ERP|].
    eapply (presFA_rf AI F SPE m m' _ (ac_s1 F + 256) (ac_s1 F + 264) RNG (psa_m st) (ac_lb F) HP (incl_refl _) MU WM WRF);
      try exact FKA; unfold HIGHMEM_LO, ARM_STACK_A in *; lia.
  Qed.
End FrRE.
