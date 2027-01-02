(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA ArmReadLemA A_minvA ASpKitSA ASpKitFSA ASpCloseSA ASpKitBSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J SA_tr_RE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_S10_SRE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_S10_SREK.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size.


Section REKProof.
Context {rc : runConstT}.
Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.


 
Lemma frag_RE_keep_proofSA : frag_RE_keep_stmtSA hp AI.
Proof.
  unfold frag_RE_keep_stmtSA.
  intros F K SPE RNG d st m k s sv rep any_failed x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 FR fc
         SP FP SUM SPR SLI FLG ERP DC REPB.
  destruct SUM as ((c & V & REL & WF & AR & HP & ST0 & SHZV & BASE & VHU) & DAR & DLV).
  close_ctxSA F K SPE SP. unfold SA_V_SIZE in VLO.
  pose proof SP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & KR & _).
  pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
  pose proof BASE as (_ & _ & _ & _ & IB1 & IB2 & IB3 & _ & _ & MEMI & STK & _).
  destruct (frame_ctxSA F K SPE RNG SP FP) as (_ & _ & RS1).
  pose proof SLI as (_ & _ & _ & _ & _ & RPT & _). unfold cfg_repeats in RPT.
  assert (RL : Z.land (pk_c0 k) 3 = k_repeats K - 1) by lia.
  unfold flags_slotsSA in FLG.
  pose proof SPR as ((X & sh & sn & stw & pad & S1) & _).
  destruct (slots_reSA _ _ _ _ _ _ _ _ _ _ _ _ _ S1) as (SLF & SLL & SLR).
  rewrite RL in SLL. rewrite ERP in SLR.
   
  assert (WFC : vmc_wf c).
  { pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F [] [] m (ac_buf F) ltac:(unfold LBa; rewrite !app_nil_r; exact HP)
                  ltac:(apply in_or_app; left; exact INB)) as (BK & _ & BB).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in BK.
    pose proof (vw_prog_len _ WF). pose proof (vw_cfg_len _ WF).
    eapply (vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF); try exact AR;
      [unfold Prelim.zlength in *; lia..| exact (proj1 (VAT_lengthsA _ _ _ V))]. }
  set (af' := if mv_failed c =? 0 then ps_af s else 1).
  change (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 (Z_to_bv 64 (pk_cfg_len k)) x28 x29 x30 x31)
    with (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
            x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 (Z_to_bv 64 (pk_cfg_len k)) x28 x29 x30 x31).
  apply (SA_tr_RE RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (ps_af s) (k_repeats K - 1) rep c m FR fc
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 (Z_to_bv 64 (pk_cfg_len k)) x28 x29 x30 x31).
  1: exact VIM.
  1: unfold VSIZE, ARM_STACK_A in *; lia.
  1: exact V.
  1: exact WFC.
  1: exact FP6.
  1: exact MEMI.
  1, 2: unfold ARM_STACK_A in *; lia.
  1: eapply ExecF.rng_sub'; [exact RS1| lia].
  1: exact SLF.
  1: exact SLL.
  1: exact SLR.
  1: rewrite FLG; destruct any_failed; cbn; lia.
  1: lia.
  1: lia.
  intros m' V' SLN MU WM MI'. apply ExecF.evtF_done.
  exists m', (PSLSA af' (ps_rep s)).
  assert (WRF : win_in (ac_sp F + 112) (ac_sp F + 120) [(ac_sp F + 112, ac_sp F + 120)]).
  { constructor; [cbn; lia| constructor]. }
  assert (HA : win_amem [(ac_sp F + 112, ac_sp F + 120)]).
  { constructor; [cbn [fst snd]; unfold amem_rng, HIGHMEM_LO; unfold ARM_STACK_A in ALS; lia| constructor]. }
  split.
  { replace (rep =? k_repeats K - 1) with (rep + 1 =? k_repeats K)
      by (destruct (Z.eqb_spec rep (k_repeats K - 1)); destruct (Z.eqb_spec (rep + 1) (k_repeats K)); lia).
    reflexivity. }
  split.
  { split; [exists (vcells c); split; [exact V'| apply Nat2Z.inj; rewrite vcells_size; reflexivity]|].
    split.
    { eapply shz0_munch_band; [exact SHZV| exact MU| exact HA| | |].
      - unfold V_A, SA_V_OFF. lia.
      - unfold SA_V_SIZE. lia.
      - unfold SA_V_SIZE. unfold ARM_STACK_A in ALS. lia. }
    split; [eapply statics0SA_munch_rf; [exact SP| exact ST0| exact MU| exact WRF| lia]|].
    split; [eapply AHEAP_munch_rf; first [exact SP| exact HP| exact MU| exact WM| exact WRF| lia| eassumption]|].
    split; [| eapply vhull_okA_mono; [exact VHU| exact WM| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl]].
    eapply BaseSA_munch_rf; first [exact SP| exact HP| exact BASE| exact MU| exact WM| exact MI'| exact WRF| lia| eassumption]. }
  split.
  { eapply sprivSA_set_afSA; [exact SP| exact SPR| exact MU| exact WM| exact WRF| exact SLN]. }
  split; [exact SLI|].
  split.
  { unfold flags_slotsSA. cbn [ps_af]. unfold af'.
    pose proof REL as RELF. unfold vm_rel in RELF. decompose [and] RELF.
    match goal with H : mv_failed c = _ |- _ => rewrite H end.
    rewrite FLG. destruct (d_failed d), any_failed; cbn; reflexivity. }
  split; [cbn [ps_rep]; exact ERP|].
  split; [eapply presFA_rfSA; first [exact SP| exact HP| exact MU| exact WM| exact WRF| lia]|].
   
  intros (sa & CK & AOKK). exists sa. split; [| exact AOKK].
  assert (AIK : AddrAS.d_sc_astr + 40001 <= AddrAS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (GT : AddrAS.img_hi <= ac_lo F) by (clear - AL ALO; lia).
  assert (SZ : Z.of_nat (cells_size [CB 40001 sa]) = 40001) by (vm_compute; reflexivity).
  eapply rw_cells_transport; [exact CK| exact MU| exact WM|]. rewrite SZ.
  set (SA := AddrAS.d_sc_astr) in *. clearbody SA. cbn.
  clear - AIK GT ALS. unfold ARM_STACK_A in ALS. lia.
Qed.
End REKProof.
