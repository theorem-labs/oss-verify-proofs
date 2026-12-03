(*                           (                 ): D17b/DUAU/Tr2/Sp/A_fr_RE.v = frag_RE's proof on the r2 ASan+UBSan pin, after
   the 11-15 both text D17b/Both/DUA/Sp/A_fr_RE.v (                     , md5         , replay 0): a composition (no
   machine step) that applies the AU walk D17b/DUAU/Tr2/Sp/A_tr_RE.A_tr_RE, from SummedA to the repeat head's RepHeadA.
   r2 changes, forced by the AU code and the AU vocabulary (ASpInv c72e506e, ASpFrame 58220c28, ASpFrags b6b21b0c):
   - one flag (any_failed at s1 + 240, the first word of slot run 3); r2 has no status word, so frag_RE_stmtA has no
     status argument and flags_slotsA one flag;
   - the slot lemmas the 11-15 kit had (ASpKitB set_flagsA / slots_reA / slots_set_flagsA, over 11-15's single slot
     block) are DROPPED from the AU kit (                  , option (a): "the holder of AU_S10_SRE states the AU form
     inside the row"): their AU form is set_anyfA / slots_reAU / slots_set_anyfAU below, over ASpFrame's four slot runs;
   - the AU sprivA (four slot runs, the 16 bytes at s1 + 480, F's second copy at s1 + 496, pscratchA, the saves, fkprivA,
     the real frame's stack and shadow) is carried across the flag's window [s1 + 240, s1 + 248) piece by piece;
   - the register file is r2's (A_tr_J.lregs0; free words x18 x19 x20 x22 x25). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_tr_J A_tr_RE.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).

(** ** The slots record with the any_failed word (s1 + 240, run 3's first) replaced (AU form of 11-15 set_flagsA) *)
Definition set_anyfA (s : trslotsA) (af : Z) : trslotsA :=
  TRSA (ta_vp96 s) (ta_nvh s) (ta_c8 s) (ta_c s) (ta_fr s) (ta_shv s) (ta_fkr s) (ta_slen38 s) (ta_far s) (ta_st s) (ta_dlen s)
       (ta_kff80 s) (ta_bits496 s) (ta_pend495 s)
       (ta_dlen37 s) (ta_pend360 s) (ta_pbits s) (ta_bits s) (ta_pend s) (ta_dlen699 s) (ta_kfffff s)
       af (ta_fmt4 s) (ta_vpc s) (ta_step_max s) (ta_terse s) (ta_repeats s) (ta_cfg s) (ta_pay s) (ta_pay_len s) (ta_rng s)
       (ta_rep_last s) (ta_cfg_len s) (ta_ihdr s) (ta_vp104 s) (ta_vp88 s)
       (ta_dlen223 s) (ta_line s) (ta_fmt3 s) (ta_shoff s) (ta_varena s) (ta_scw s) (ta_scd s) (ta_sco s) (ta_rep s) (ta_sci s)
       (ta_vp80 s) (ta_vh s) (ta_fnvp s) (ta_fnvb s).

Section Slots.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  #[local] Ltac slcbn H := cbn [wcells slotsA_run3 slotsA_run4 firstn skipn map cells_size csize Nat.add Z.of_nat
                                 Pos.of_succ_nat Pos.succ] in H.

  (** the slots the repeat end reads: any_failed (240), rep_last (320), rep (432) (AU form of 11-15 slots_reA) *)
  Lemma slots_reAU : forall F s m, slots_cellsA F s m ->
    rw_cells psegs m (ac_s1 F + 240) [C8 (Z_to_bv 64 (ta_any_failed s))]
    /\ rw_cells psegs m (ac_s1 F + 320) [C8 (Z_to_bv 64 (ta_rep_last s))]
    /\ rw_cells psegs m (ac_s1 F + 432) [C8 (Z_to_bv 64 (ta_rep s))].
  Proof.
    intros F s m (_ & _ & R3 & R4). unfold A_SLOT_RUN3, A_SLOT_RUN4 in R3, R4. split; [| split].
    - pose proof (rw_cells_takeB _ _ _ 1 R3) as H1. slcbn H1. exact H1.
    - pose proof (rw_cells_takeB _ _ _ 1 (rw_cells_skipB _ _ _ 10 R3)) as H1. slcbn H1.
      replace (ac_s1 F + 240 + 80) with (ac_s1 F + 320) in H1 by lia. exact H1.
    - pose proof (rw_cells_takeB _ _ _ 1 (rw_cells_skipB _ _ _ 8 R4)) as H1. slcbn H1.
      replace (ac_s1 F + 368 + 64) with (ac_s1 F + 432) in H1 by lia. exact H1.
  Qed.

  (** the slots after the any_failed store (AU form of 11-15 slots_set_flagsA) *)
  Lemma slots_set_anyfAU : forall F m m' s af W,
    slots_cellsA F s m -> munch W m m' -> win_in (ac_s1 F + 240) (ac_s1 F + 248) W ->
    rw_cells psegs m' (ac_s1 F + 240) [C8 (Z_to_bv 64 af)] ->
    slots_cellsA F (set_anyfA s af) m'.
  Proof.
    intros F m m' s af W (R1 & R2 & R3 & R4) MU HW HN.
    unfold slots_cellsA. unfold A_SLOT_RUN1, A_SLOT_RUN2, A_SLOT_RUN3, A_SLOT_RUN4 in *.
    pose proof (slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
    split; [| split; [| split]].
    - change (wcells (slotsA_run1 (set_anyfA s af))) with (wcells (slotsA_run1 s)).
      eapply rw_cells_munchD; [exact R1| exact MU|]. eapply disjoint_from_in; [exact HW|]. rewrite Z1. lia.
    - change (wcells (slotsA_run2 (set_anyfA s af))) with (wcells (slotsA_run2 s)).
      eapply rw_cells_munchD; [exact R2| exact MU|]. eapply disjoint_from_in; [exact HW|]. rewrite Z2. lia.
    - pose proof (rw_cells_skipB _ _ _ 1 R3) as HPOST.
      change (Z.of_nat (cells_size (firstn 1 (wcells (slotsA_run3 s))))) with 8 in HPOST.
      change (wcells (slotsA_run3 (set_anyfA s af))) with ([C8 (Z_to_bv 64 af)] ++ skipn 1 (wcells (slotsA_run3 s))).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app. split; [exact HN|].
      change (Z.of_nat (cells_size [C8 (Z_to_bv 64 af)])) with 8.
      eapply rw_cells_munchD; [exact HPOST| exact MU|]. eapply disjoint_from_in; [exact HW|].
      change (Z.of_nat (cells_size (skipn 1 (wcells (slotsA_run3 s))))) with 112. lia.
    - change (wcells (slotsA_run4 (set_anyfA s af))) with (wcells (slotsA_run4 s)).
      eapply rw_cells_munchD; [exact R4| exact MU|]. eapply disjoint_from_in; [exact HW|]. rewrite Z4. lia.
  Qed.
End Slots.

Section FrRE.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m'.

  Lemma frag_RE_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_RE_stmtA hp AI glob_shzA.
  Proof.
    unfold frag_RE_stmtA.
    intros F K SPE RNG d st m s sv rep any_failed x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31
      FR fc SP FP SUM SPR SLI FLG ERP DC REPB.
    destruct SUM as ((c & V & REL & WF & AR & HP & ST0 & SHZV & BASE & VHU) & DAR & DLV).
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & KR & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19
                       & E20 & _).
    pose proof BASE as (errv & _ & _ & _ & _ & IB1 & IB2 & IB3 & _ & _ & MEMI & STK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    (* slots_invA: ta_rep_last is its fifth conjunct *)
    pose proof SLI as (_ & _ & _ & _ & RL & _).
    pose proof SPR as (P1 & _).
    destruct (slots_reAU _ _ _ P1) as (SLF & SLL & SLR).
    rewrite ERP in SLR.
    (* V's record is well formed *)
    assert (WFC : vmc_wf c).
    { pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F [] [] m (ac_buf F) ltac:(unfold LBa; rewrite !app_nil_r; exact HP)
                    ltac:(apply in_or_app; left; exact INB)) as (BK & _ & BB).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
      pose proof (vw_prog_len _ WF). pose proof (vw_cfg_len _ WF).
      eapply (ArmReadA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF); try exact AR;
        [unfold Prelim.zlength in *; lia..| exact (proj1 (ArmReadA.VAT_lengthsA (fun _ _ _ _ _ => True) glob_shzA _ _ _ V))]. }
    assert (TOP2 : ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top, page_round_up_Z.
      rewrite <- SP0. Z.div_mod_to_equations. lia. }
    pose proof FLG as FA. unfold flags_slotsA in FA.
    set (af' := if mv_failed c =? 0 then ta_any_failed s else 1).
    change (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
      with (lregs0 (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31).
    change (Z_to_bv 64 A_TR_RE) with (Z_to_bv 64 A_TR_RE0).
    apply (A_tr_RE.A_tr_RE RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
             (ta_any_failed s) (ta_rep_last s) rep c m FR fc
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31).
    1: exact VIM.
    1: unfold VSIZE, A_V_SIZE, ARM_STACK_A in *; lia.
    1: exact V.
    1: exact WFC.
    1: exact FP6.
    1: exact MEMI.
    1, 2: unfold ARM_STACK_A in *; lia.
    1: eapply ExecF.rng_sub'; [exact FP1| unfold ARM_STACK_A in *; lia].
    1: exact SLF.
    1: exact SLL.
    1: exact SLR.
    1: rewrite FA; destruct any_failed; cbn; lia.
    1: rewrite RL; lia.
    1: lia.
    intros m' y11 y12 V' SLN MU WM MI'. apply ExecF.evtF_done.
    exists y11, y12, m', (set_anyfA s af').
    assert (WRF : win_rf (ac_s1 F + 240) (ac_s1 F + 248) [(ac_s1 F + 240, ac_s1 F + 248)]).
    { constructor; [cbn; lia| constructor]. }
    assert (HA : win_amem [(ac_s1 F + 240, ac_s1 F + 248)]).
    { eapply win_rf_amem; [exact WRF| unfold HIGHMEM_LO, ARM_STACK_A in *; lia| lia]. }
    assert (DB : forall A k, A + k <= ac_s1 F + 240 -> disjoint_from [(ac_s1 F + 240, ac_s1 F + 248)] A k).
    { intros A k HAk. cbn. split; [lia| exact I]. }
    assert (DA : forall A k, ac_s1 F + 248 <= A -> disjoint_from [(ac_s1 F + 240, ac_s1 F + 248)] A k).
    { intros A k HAk. cbn. split; [lia| exact I]. }
    split.
    { replace (rep =? ta_rep_last s) with (rep + 1 =? k_repeats K)
        by (rewrite RL; destruct (Z.eqb_spec rep (k_repeats K - 1)); destruct (Z.eqb_spec (rep + 1) (k_repeats K)); lia).
      reflexivity. }
    split.
    { split; [exists (vcells c); split; [exact V'| apply Nat2Z.inj; rewrite vcells_size; reflexivity]|].
      split; [eapply shz0_munch_band; [exact SHZV| exact MU| exact HA| | |]; unfold V_A, A_V_OFF, A_V_SIZE in *; lia|].
      split; [eapply statics0A_munch_rf; [exact ST0| exact MU| exact WRF| unfold ARM_STACK_A in *; lia]|].
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
        constructor; [| constructor]. cbn [fst snd]. left. left. unfold ARM_STACK_A in *. lia. }
      pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F [] [] m (ac_buf F) ltac:(unfold LBa; rewrite !app_nil_r; exact HP)
                    ltac:(apply in_or_app; left; exact INB)) as (BK & _ & BB).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      split; [| eapply vhull_okA_mono; [exact VHU| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]].
      eapply (BaseA_munch_rf AI glob_shzA GS_FRAME); [exact BASE| exact MU| exact WM| exact MI'| exact WRF| | | | | | | | | ].
      all: first [exact AB47| exact ALO| exact IB3| exact BB| (unfold ARM_STACK_A in *; lia)]. }
    split.
    { destruct SPR as (P1o & (j1 & P2) & P3 & PS & P5 & FK & Z1 & Z2 & SW).
      destruct PS as ((k1 & Q1) & (k2 & Q2) & (k3 & Q3) & (k4 & Q4) & (k5 & Q5) & Q6 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
      destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j3 & K4) & K5 & K6 & K7).
      pose proof (shadow_band (ac_fr F) ltac:(lia)) as (B1 & B2). rewrite shadow_of_div in B1, B2.
      pose proof (div8_bounds (ac_fr F)).
      unfold sprivA, fkprivA, pscratchA.
      unfold A_TR_LINE, A_TR_SLOT_FR2, A_TR_SAVES, A_TR_LOCALS, A_SCR1, A_SCR2, A_SCR3, A_SCR4 in *. unfold ARM_STACK_A in ALS.
      split; [eapply slots_set_anyfAU; [exact P1o| exact MU| | exact SLN]; constructor; [cbn; lia| constructor]|].
      split; [exists j1; eapply rw_cells_munchD; [exact P2| exact MU| apply DA; lia]|].
      split; [eapply rw_cells_munchD; [exact P3| exact MU| apply DA; lia]|].
      split.
      { split; [exists k1; eapply rw_cells_munchD; [exact Q1| exact MU| apply DB; cbn; lia]|].
        split; [exists k2; eapply rw_cells_munchD; [exact Q2| exact MU| apply DB; cbn; lia]|].
        split; [exists k3; eapply rw_cells_munchD; [exact Q3| exact MU| apply DA; lia]|].
        split; [exists k4; eapply rw_cells_munchD; [exact Q4| exact MU| apply DA; lia]|].
        split; [exists k5; eapply rw_cells_munchD; [exact Q5| exact MU| apply DB; cbn; lia]|].
        split; [eapply rw_cells_munchD; [exact Q6| exact MU| apply DB]|].
        { rewrite shadow_of_div. cbn [cells_size csize fkband_cells fkband_sh concat map repeat app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
          unfold SHB, ARM_STACK_A in *; lia. }
        (*      the eight scratch-run shadow facts one sentence each (a `repeat first [..]` over them was 1.86 s u) *)
        unfold shw in H2, H4, H6, H8 |- *.
        split; [eapply shz0_munch_band; [exact H1| exact MU| exact HA| lia| lia| lia]|].
        split; [eapply wr_at_transport; [exact H2| exact WM]|].
        split; [eapply shz0_munch_band; [exact H3| exact MU| exact HA| lia| lia| lia]|].
        split; [eapply wr_at_transport; [exact H4| exact WM]|].
        split; [eapply shz0_munch_band; [exact H5| exact MU| exact HA| lia| lia| lia]|].
        split; [eapply wr_at_transport; [exact H6| exact WM]|].
        split; [eapply shz0_munch_band; [exact H7| exact MU| exact HA| lia| lia| lia]|].
        eapply wr_at_transport; [exact H8| exact WM]. }
      split; [eapply rw_cells_munchD; [exact P5| exact MU| apply DA; lia]|].
      split.
      { split; [eapply rw_cells_munchD; [exact K1| exact MU| apply DB; cbn; lia]|].
        split; [exists j2; eapply rw_cells_munchD; [exact K2| exact MU| apply DB; cbn; lia]|].
        split; [exists ln; eapply rw_cells_munchD; [exact K3| exact MU| apply DB; cbn; lia]|].
        split; [exists j3; eapply rw_cells_munchD; [exact K4| exact MU| apply DB; cbn; lia]|].
        split; [eapply rw_cells_munchD; [exact K5| exact MU| apply DB; cbn; lia]|].
        split; [eapply rw_cells_munchD; [exact K6| exact MU| apply DB]| eapply rw_cells_munchD; [exact K7| exact MU| apply DB]];
          rewrite shadow_of_div; cbn [cells_size csize map repeat app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
          unfold SHB, ARM_STACK_A in *; lia. }
      split; [eapply shz0_munch_band; [exact Z1| exact MU| exact HA| lia| lia| lia]|].
      split.
      { pose proof (stk_split _ _ _ (ac_s1 F + 240) _ Z2 ltac:(lia)) as (ZA & ZB).
        pose proof (stk_split _ _ _ (ac_s1 F + 248) _ ZB ltac:(lia)) as (_ & ZC).
        eapply stk_merge; [eapply stk_munchA; [exact ZA| exact MU| exact WM| apply DB; lia]| | lia].
        eapply stk_merge; [| eapply stk_munchA; [exact ZC| exact MU| exact WM| apply DA; lia]| lia].
        pose proof (stk_of_rw_cells _ _ _ _ SLN) as SN. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SN.
        replace (ac_s1 F + 240 + 8) with (ac_s1 F + 248) in SN by lia. rewrite ES1 in SN |- *. exact SN. }
      unfold shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [exact SLI|].
    split.
    { unfold flags_slotsA. cbn [ta_any_failed set_anyfA]. unfold af'. rewrite E20, FA.
      destruct (d_failed d), any_failed; cbn; reflexivity. }
    split; [cbn; exact ERP|].
    eapply (presFA_rf AI F SPE m m' _ (ac_s1 F + 240) (ac_s1 F + 248) RNG (psa_m st) (ac_lb F) HP (incl_refl _) MU WM WRF);
      try exact FKA; unfold HIGHMEM_LO, ARM_STACK_A in *; lia.
  Qed.
End FrRE.
