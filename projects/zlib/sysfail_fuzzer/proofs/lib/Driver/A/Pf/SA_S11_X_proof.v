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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameA Callee6a FrameFreeOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA ArmReadLemA A_minvA ASpKitSA ASpKitFSA ASpCloseSA ASpKitBSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J SA_tr_X SA_tr_X1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_S11_X.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size.

#[local] Abbreviation KS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK.
#[local] Abbreviation fflagX := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fflag.
#[local] Abbreviation fk_fsizeX := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize.
#[local] Abbreviation mkABlockX := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock.
#[local] Abbreviation ABFakeX := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake.
#[local] Abbreviation ABHeapX := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap.

 
Lemma stk_cast_xSA : forall (m : mem) a b a' b', stk psegsAS m a b -> a = a' -> b = b' -> stk psegsAS m a' b'.
Proof. intros m a b a' b' H E1 E2. subst. exact H. Qed.

 
Lemma stk_wmono_xSA : forall (m m' : mem) lo hi,
  stk psegsAS m lo hi -> AddrAS.img_hi <= lo -> wmono psegsAS m m' -> stk psegsAS m' lo hi.
Proof.
  intros m m' lo hi (S0 & S1 & S2) HI WM. split; [exact S0|]. split; [exact S1|]. intros a Ha.
  destruct (S2 a Ha) as (W0 & _). pose proof (WM _ W0) as W1. split; [exact W1|].
  assert (A0 : bv_unsigned (Mem.wa a) = a) by (apply Mem.wa_unsigned; lia).
  rewrite ref_wview_overlay in W1 by lia. rewrite ref_mrd_overlay by lia.
  destruct (m' (Mem.wa a)) as [b|]; [exists b; reflexivity| contradiction].
Qed.



Lemma shz0_join3_xSA : forall W (m m' : mem) S1 TOP A k,
  0 < k -> k mod 8 = 0 -> S1 mod 8 = 0 -> A mod 8 = 0 -> k < A -> A <= S1 -> S1 < TOP -> TOP <= 2^47 ->
  shz0 psegsAS m (S1 - A) A -> shz0 psegsAS m S1 (TOP - S1) -> munch W m m' ->
  disjoint_from W (shadow_of (S1 - A)) (Z.of_nat (nshz (S1 - A) (A - k))) ->
  disjoint_from W (shadow_of S1) (Z.of_nat (nshz S1 (TOP - S1))) ->
  shz0 psegsAS m' (S1 - k) k -> shz0 psegsAS m' (S1 - A) (A + (TOP - S1)).
Proof.
  intros W m m' S1 TOP A k K0 K8 S8 A8 KA AS LT T47 Z0 ZF MU DJ1 DJ2 Z1.
  assert (P1 : shz0 psegsAS m' (S1 - A) (A - k)).
  { eapply shz0_munchA; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub; [| | | | | exact Z0]| exact MU| exact DJ1]; lia. }
  assert (P3 : shz0 psegsAS m' S1 (TOP - S1)) by (eapply shz0_munchA; [exact ZF| exact MU| exact DJ2]).
  assert (P12 : shz0 psegsAS m' (S1 - A) ((A - k) + k)).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_app;
      [lia| lia| lia| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia| exact P1|].
    replace (S1 - A + (A - k)) with (S1 - k) by lia. exact Z1. }
  assert (E : shz0 psegsAS m' (S1 - A) (((A - k) + k) + (TOP - S1))).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_app;
      [lia| lia| lia| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia| exact P12|].
    replace (S1 - A + (A - k + k)) with S1 by lia. exact P3. }
  replace (A - k + k + (TOP - S1)) with (A + (TOP - S1)) in E by lia. exact E.
Qed.

Section XProof.
Context {rc : runConstT}.
Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
#[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).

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
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.FrameFlagA.fake_flag_a AI.
  Hypothesis FAL64 : forall L RNG st LB m c F N, AHEAPa L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake c) F N) LB -> F mod 64 = 0.
  Hypothesis FSHM : forall L RNG st LB m c F N, AHEAPa L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake c) F N) LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (shadow_of F) (N / 8).
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.rt_real_memset m.
  Hypothesis SFREE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameFreeOccA.stack_free_occ6a AHEAPa 5.

#[local] Ltac abnumsX H := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in H.
#[local] Ltac imgsideX := first [ lia | (cbn [cells_size csize Nat.add]; lia)
                                | (let XX := fresh "XX" in intro XX; vm_compute in XX; discriminate XX) ].



Lemma frag_X_proofSA : frag_X_stmtSA AI.
Proof.
  unfold frag_X_stmtSA.
  intros F K SPE RNG d st m k s sv rep af LF x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 FR fc
         SP FP RH SPR SLI RLS FLG EFK FRM.
  destruct RH as ((vjunk & VJ & VJS) & SZV & ST0 & HP & BASE & VHU).
  pose proof BASE as (AEF & SO & _ & _ & _ & _ & _ & ERR & _ & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PENV & SYS & SBUF).
  close_ctxSA F K SPE SP. unfold SA_V_SIZE in VLO.
  pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
  destruct (frame_ctxSA F K SPE RNG SP FP) as (_ & _ & RS1).
  pose proof (al_top_speSA F K SPE SP) as ATS.
  unfold flags_slotsSA in FLG.
  pose proof SPR as ((X & sh & sn & stw & pad & SLOTS) & (padc & EPAD & SVC) & FKP & SHZF & SHWF).
  pose proof FKP as (K1 & _ & _ & _ & _ & K6 & _ & _).
  unfold SA_TR_FRAME in EPAD.
  assert (CSR : SPE - 528 <= ac_sp F <= SPE - 512) by lia.
  clear CS.
  unfold ARM_STACK_A in ALS.
   
  assert (SX1 : rw_cells psegsAS m (ac_sp F + 64)
                  [C8 (Z_to_bv 64 (shadow_of (ac_fr F) + 4)); C8 (Z_to_bv 64 (ac_fr F)); C8 (Z_to_bv 64 (ac_fr F))]).
  { pose proof (rw_cells_takeSA _ _ _ 3 (rw_cells_skipSA _ _ _ 8 SLOTS)) as H1. unfold sa_tr_slot_cells in H1.
    cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1. exact H1. }
  assert (SX2 : rw_cells psegsAS m (ac_sp F + SA_TR_SLOT_AF) [C8 (Z_to_bv 64 (if af then 1 else 0))]).
  { pose proof (rw_cells_takeSA _ _ _ 1 (rw_cells_skipSA _ _ _ 14 SLOTS)) as H1. unfold sa_tr_slot_cells in H1.
    cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1. rewrite FLG in H1.
    destruct af; exact H1. }
   
  assert (SAV : rw_cells psegsAS m (SPE - 104)
                  (sa_saves_cells (sv27 sv) (sv26 sv) (sv25 sv) (sv24 sv) (sv23 sv) (sv22 sv) (sv21 sv) (sv20 sv)
                     (sv19 sv) (sv18 sv) (sv9 sv) (sv8 sv) (sv1 sv))).
  { pose proof SVC as SV0. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app in SV0. destruct SV0 as (_ & SV).
    rewrite EPAD in SV. unfold SA_TR_FRAME, SA_TR_SAVES in SV.
    replace (ac_sp F + (512 - 104) + (SPE - 512 - ac_sp F)) with (SPE - 104) in SV by lia. exact SV. }
   
  assert (STKF : stk psegsAS m (ac_sp F) SPE).
  { pose proof (sa_tr_slot_cells_size (ac_fr F) (shadow_of (ac_fr F)) (ac_fr F) k (ps_af s) (ps_rep s) X sh sn stw pad) as E1.
    pose proof (sa_saves_cells_size (sv27 sv) (sv26 sv) (sv25 sv) (sv24 sv) (sv23 sv) (sv22 sv) (sv21 sv) (sv20 sv)
                  (sv19 sv) (sv18 sv) (sv9 sv) (sv8 sv) (sv1 sv)) as E2.
    pose proof (stk_of_rw_cells _ _ _ _ SLOTS) as T1. pose proof (stk_of_rw_cells _ _ _ _ SVC) as T2.
    rewrite cells_size_app, Nat2Z.inj_add in T2. unfold sv_cellsSA in T2. unfold SA_TR_FRAME, SA_TR_SAVES in T2, E1, E2.
    eapply stk_merge with (mid := ac_sp F + 408);
      [eapply stk_cast_xSA; [exact T1| lia| lia] | eapply stk_cast_xSA; [exact T2| lia| lia] | lia]. }
   
  set (LB := map to_ablock (ac_lb F) ++ LF).
  assert (HP' : AHEAPa (ac_L F) RNG (psa_m st) (LB ++ [mkABlockX (ABFakeX 5) (ac_fr F) (fk_fsizeX 5)]) m)
    by (unfold LB; rewrite <- app_assoc; change 5 with SA_TR_FKC; rewrite <- EFK; exact HP).
  assert (INF5 : In (mkABlockX (ABFakeX 5) (ac_fr F) (fk_fsizeX 5)) (LB ++ [mkABlockX (ABFakeX 5) (ac_fr F) (fk_fsizeX 5)]))
    by (apply in_or_app; right; left; reflexivity).
  destruct (FFLAG _ _ _ _ _ 5 (ac_fr F) (fk_fsizeX 5) HP' INF5) as (_ & _ & FLK0 & FLT & FLB & _ & FLL & FLF & FLE).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
    as (_ & _ & _ & _ & _ & _ & FKL1 & FKL2).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKL1.
  abnumsX FLK0. abnumsX FKR. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ in FKR.
  pose proof (FSHM _ _ _ _ _ _ _ _ HP' INF5) as MPF.
  change (fk_fsizeX 5 / 8) with 256 in MPF.
  assert (MP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (shadow_of (ac_fr F) + 4) 81).
  { intros xx Hxx. apply MPF. lia. }
  pose proof (RTMS _ _ _ _ _ HP) as RTM.
  assert (IH : AddrAS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (intro XX; vm_compute in XX; discriminate XX).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in IH.
   
  pose proof (div8_bounds (ac_fr F)). pose proof (div8_bounds (ac_sp F)). pose proof (div8_bounds SPE).
  pose proof (div8_bounds (ac_sp F - KS)). pose proof (div8_bounds (ac_sp F - ARM_STACK_A)).
  assert (FRH : ac_fr F + fk_fsizeX SA_TR_FKC <= ac_sp F - KS) by (rewrite fk_fsize_trSA; unfold KS; lia).
  assert (FL1 : 0 <= fflagX (ac_L F) 5 (ac_fr F) /\ fflagX (ac_L F) 5 (ac_fr F) + 1 <= ac_fr F) by lia.
  assert (SHF0 : SHB <= shadow_of (ac_fr F)) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
  assert (SHF1 : shadow_of (ac_fr F) + 256 <= shadow_of (ac_sp F - KS)).
  { rewrite fk_fsize_trSA in FRH. unfold KS in *. rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
  assert (SHW : shadow_of (ac_sp F - KS) + Z.of_nat (nshz (ac_sp F - KS) KS) <= shadow_of (ac_sp F)).
  { unfold KS in *. rewrite nshz_val by lia. rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
  assert (SHS : shadow_of (ac_sp F) <= HIGHMEM_LO /\ shadow_of (ac_sp F) + 1 <= ac_sp F - KS)
    by (unfold KS in *; rewrite shadow_of_div; unfold SHB, HIGHMEM_LO; Z.div_mod_to_equations; lia).
  assert (SHM : shadow_of (ac_sp F) + Z.of_nat (nshz (ac_sp F) (SPE - ac_sp F)) <= ac_sp F - KS
                /\ shadow_of (ac_sp F) + Z.of_nat (nshz (ac_sp F) (SPE - ac_sp F)) <= HIGHMEM_LO).
  { unfold KS in *. rewrite nshz_val by lia. rewrite !shadow_of_div. unfold SHB, HIGHMEM_LO. Z.div_mod_to_equations. lia. }
  assert (SHA : shadow_of (ac_sp F - ARM_STACK_A) + Z.of_nat (nshz (ac_sp F - ARM_STACK_A) (ARM_STACK_A - KS))
                <= shadow_of (ac_sp F - KS)
                /\ shadow_of (ac_fr F) + 256 <= shadow_of (ac_sp F - ARM_STACK_A)).
  { rewrite fk_fsize_trSA in FRH. unfold KS, ARM_STACK_A in *. rewrite nshz_val by lia. rewrite !shadow_of_div.
    Z.div_mod_to_equations. lia. }
  assert (FSEP : ac_fr F + fk_fsizeX SA_TR_FKC <= SHB \/ HIGHMEM_LO <= ac_fr F)
    by (rewrite fk_fsize_trSA; unfold SHB, HIGHMEM_LO; lia).
  assert (GSEP : fflagX (ac_L F) 5 (ac_fr F) + 1 <= SHB \/ HIGHMEM_LO <= fflagX (ac_L F) 5 (ac_fr F))
    by (unfold SHB, HIGHMEM_LO; lia).
  rewrite fk_fsize_trSA in FRH, FSEP.
  unfold SHB, HIGHMEM_LO in SHF0, SHS, SHM, FSEP, GSEP.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK, ARM_STACK_A in FRH, SHF1, SHW, SHS, SHM, SHA.
  lazymatch type of FSEP with ?T => change (id T) in FSEP end. lazymatch type of GSEP with ?T => change (id T) in GSEP end.
  lazymatch type of FKF with ?T => change (id T) in FKF end. lazymatch type of FKR with ?T => change (id T) in FKR end.
  lazymatch type of FLK0 with ?T => change (id T) in FLK0 end.
   
  change (hregsSA F SPE k (rep + 1) x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31)
    with (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
            x1 x5 x6 x7 (Z_to_bv 64 (rep + 1)) x11 x12 x13 x14 x15 x16 x17 x19 x20 (Z_to_bv 64 (pk_cfg_len k)) x28 x29 x30 x31).
  apply (SA_tr_X RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) af m FR fc
           x1 x5 x6 x7 (Z_to_bv 64 (rep + 1)) x11 x12 x13 x14 x15 x16 x17 x19 x20 (Z_to_bv 64 (pk_cfg_len k)) x28 x29 x30 x31).
  { exact SX2. }
  { eapply ExecF.rng_sub'; [exact RS1| lia]. }
  intros y10.
   
  eapply (SA_tr_X1 AI SFREE RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (if af then 3 else 0)
            (shadow_of (ac_fr F) + 4) (ac_fr F) (ac_L F) (psa_m st) LB _
            (sv27 sv) (sv26 sv) (sv25 sv) (sv24 sv) (sv23 sv) (sv22 sv) (sv21 sv) (sv20 sv) (sv19 sv) (sv18 sv)
            (sv9 sv) (sv8 sv) (sv1 sv) m FR fc
            x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17 x19 x20 (Z_to_bv 64 (pk_cfg_len k)) x28 x29 x30 x31).
  all: try (lazymatch goal with
            | |- @eq Z _ _ => first [reflexivity | assumption | lia]
            | |- Z.le _ _ => lia
            | |- Z.lt _ _ => lia
            | |- _ /\ _ => lia
            | |- _ \/ _ => (unfold id in FSEP; lia)
            end).
  - exact SX1.
  - exact (rw_cells_takeSA _ _ _ 1 K1).
  - lazymatch goal with |- rw_cells _ _ ?A _ => lazymatch type of K6 with rw_cells _ _ ?B _ =>
      replace A with B by (rewrite fk_fsize_trSA; lia) end end. exact K6.
  - exact SAV.
  - exact MP.
  - exact RTM.
  - exact MEMI.
  - exact HP'.
  - unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0];
      unfold ARM_STACK_A; lia.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.stk_mapped; [exact STK| lia| lia| lia].
  - exact FP3.
  - eapply ExecF.rng_sub'; [exact FP9| lia].
  - exact FP5.
  - eapply ExecF.rng_sub'; [exact FP1| lia].
  - eapply ExecF.rng_sub'; [exact RS1| lia].
  - exact FP8.
  - eapply ExecF.rng_sub'; [exact RLS| lia].
  -  
    intros m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MU WM MI' SZ' HP2 U5 HD'.
    apply ExecF.evtF_done.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc, m'. eexists. eexists.
    split; [reflexivity|]. split; [exact FRM|]. split; [exact MI'|].
    set (W := sa_x_ws (ac_L F) (shadow_of (ac_fr F) + 4) (ac_fr F) (ac_sp F)) in MU.
     
    assert (DX : forall A n, 0 <= n -> A + n <= AddrAS.img_hi -> 0 <= A -> disjoint_from W A n).
    { intros A n N0 N1 N2. subst W. unfold sa_x_ws. cbn [disjoint_from]. unfold id in FKF, FLK0.
      clear - N0 N1 N2 IH SHF0 SHF1 FKF FLK0 FL1 FRH. repeat split; lia. }
    assert (DHI : forall A n, ac_sp F <= A -> 0 <= n -> disjoint_from W A n).
    { intros A n N0 N1. subst W. unfold sa_x_ws. cbn [disjoint_from].
      clear - N0 N1 SHF1 SHW SHS FRH FL1. repeat split; lia. }
    split.
    { eapply stk_wmono_xSA; [| | exact WM]; [eapply stk_merge; [exact STK| exact STKF| lia]| lia]. }
    split; [eapply rw_cells_munchD; [exact ERR| exact MU| apply DX; imgsideX]|].
    split.
    { destruct AUX as (av & avs & arb & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, avs, arb, rnd. split; [| split; [| split]].
      - eapply rw_cells_munchD; [exact C1| exact MU| apply DX; imgsideX].
      - eapply bytes_at_munchD; [exact B1| exact MU| apply DHI; lia].
      - eapply bytes_at_munchD; [exact B2| exact MU| apply DHI; lia].
      - repeat (split; [assumption|]). exact XS. }
    split; [exact HP2|].
    split; [eapply stdout_file_munchA; [exact SO| exact MU| apply DX; imgsideX| apply DX; imgsideX]|].
    split.
    { destruct AEF as (_ & AE2 & _). eapply rw_cells_munchD; [exact AE2| exact MU| apply DX; imgsideX]. }
     
    assert (ZJ : shz0 psegsAS m' (ac_sp F - ARM_STACK_A) (ARM_STACK_A + (SPE - ac_sp F))).
    { unfold stk_shz0 in SZ0, SZ'.
      eapply (shz0_join3_xSA W m m' (ac_sp F) SPE ARM_STACK_A KS);
        [| | | | | | | | exact SZ0| exact SHZF| exact MU| | | exact SZ'].
      1-8: unfold KS, ARM_STACK_A; clear - Q1 ALO ALS AL CSR S47; first [lia | (Z.div_mod_to_equations; lia)].
      - subst W. unfold sa_x_ws, KS, ARM_STACK_A. cbn [disjoint_from]. unfold id in FSEP, GSEP.
        clear - SHA SHF0 SHF1 SHW SHS FSEP GSEP FL1 FRH. repeat split; lia.
      - subst W. unfold sa_x_ws. cbn [disjoint_from]. unfold id in FSEP, GSEP.
        clear - SHM SHF0 SHF1 SHW SHS FSEP GSEP FL1 FRH. repeat split; lia. }
    split.
    { unfold stk_shz0, SA_TR_FRAME. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub; [| | | | | exact ZJ];
        unfold ARM_STACK_A; lia. }
    split.
    { unfold stk_shw, SA_TR_FRAME in *.
      assert (WAC : shw psegsAS m (ac_sp F - ARM_STACK_A) (ARM_STACK_A + (SPE - ac_sp F))).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shw_app; [| | | | | | exact SW |].
        1-6: unfold ARM_STACK_A; clear - Q1 ALO ALS AL CSR S47; first [lia | (Z.div_mod_to_equations; lia)].
        replace (ac_sp F - ARM_STACK_A + ARM_STACK_A) with (ac_sp F) by lia. exact SHWF. }
      unfold shw in *. eapply wr_at_transport; [| exact WM].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shw_sub; [| | | | | exact WAC]; unfold ARM_STACK_A; lia. }
     
    assert (GL' : glob_shzSA m').
    { apply (GS_FRAME m m' GLOB). intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI1.
      assert (SA : SHB <= shadow_of a < shadow_of (ac_fr F)).
      { rewrite !shadow_of_div. unfold SHB. unfold id in FKF. clear - Hr HI0 HI1 IH FKF FR32. Z.div_mod_to_equations. lia. }
      unfold SHB in SA.
      split; [| apply WM]. apply MU.
      rewrite Mem.wa_unsigned by (clear - SA SHF1 SHW SHS; lia).
      subst W. unfold sa_x_ws. cbn [outside]. unfold id in FSEP, GSEP.
      clear - SA SHF1 SHW SHS FSEP GSEP FRH FL1. repeat split; lia. }
    split; [| split; [exact GL'| eapply sys_cells_imgSA; [exact SYS| exact MU| apply DX; imgsideX]]].
     
    intros a Ha HC. split; [| apply WM]. apply MU. rewrite Mem.wa_unsigned by lia.
    subst W. unfold sa_x_ws. cbn [outside].
    destruct HC as [(HC1 & HW)|[(b & Hb & Hr)|[(b & Hb & Hr & HW)|[((iv & Hiv & Hr) & HNL)|(a' & HA' & HW & ->)]]]].
    + clear - HC1 SHF1 SHW SHS FRH FL1. repeat split; lia.
    + destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (INb : In (mkABlockX (ABHeapX q) A0 n0) (map to_ablock (ac_lb F) ++ ac_fk F))
        by (apply in_or_app; left; change (mkABlockX (ABHeapX q) A0 n0) with (to_ablock (q, A0, n0)); apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP INb)
        as (_ & (BK0 & _) & _).
      abnumsX BK0.
      assert (FKin : In (mkABlockX (ABFakeX SA_TR_FKC) (ac_fr F) (fk_fsizeX SA_TR_FKC)) (map to_ablock (ac_lb F) ++ ac_fk F))
        by (apply in_or_app; right; exact FK5).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb FKin
                    ltac:(discriminate)) as DJF.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in DJF.
      rewrite fk_fsize_trSA in DJF.
      assert (INb' : In (mkABlockX (ABHeapX q) A0 n0) (LB ++ [mkABlockX (ABFakeX 5) (ac_fr F) (fk_fsizeX 5)]))
        by (unfold LB; rewrite <- app_assoc; change 5 with SA_TR_FKC; rewrite <- EFK; exact INb).
      pose proof (FLB _ INb') as DJG.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in DJG.
      clear - Hr BK0 DJF DJG SHF0 SHF1 SHW SHS ALO ALS AL. repeat split; lia.
    + assert (HbL : In b (LB ++ [mkABlockX (ABFakeX 5) (ac_fr F) (fk_fsizeX 5)]))
        by (unfold LB; rewrite <- app_assoc; change 5 with SA_TR_FKC; rewrite <- EFK; apply in_or_app; right; exact Hb).
      pose proof (FLB _ HbL) as DJG. pose proof (FKA _ Hb) as BKb. abnumsX BKb.
      unfold winFSA in HW. rewrite fk_fsize_trSA in HW.
      clear - Hr BKb DJG HW SHF0 SHF1 SHW SHS ALO ALS AL. repeat split; lia.
    + pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI1. unfold id in FKF.
      clear - Hr HI1 HI0 FKF FLL FKL1 SHF0 SHF1 SHW SHS ALO ALS AL. repeat split; lia.
    + unfold winFSA in HW. rewrite fk_fsize_trSA in HW.
      assert (A'B : 0 <= a' < 2^47 /\ (ac_sp F <= a' \/ a' + 1 <= ATOP)).
      { destruct HA' as [XX|(b & Hb & Hr)]; [lia|]. pose proof (FKA _ Hb) as BKb. abnumsX BKb. clear - Hr BKb AL AH. lia. }
      clear HA'.
      assert (S5 : (shadow_of a' < shadow_of (ac_fr F) \/ shadow_of (ac_fr F) + 256 <= shadow_of a')
                   /\ (shadow_of a' < shadow_of (ac_sp F - KS) \/ shadow_of (ac_sp F) <= shadow_of a')
                   /\ SHB <= shadow_of a' <= HIGHMEM_LO - 1).
      { clear - HW A'B FR32 Q1 ALO ALS AL CSR. pose proof (div8_bounds a'). rewrite !shadow_of_div. unfold SHB, HIGHMEM_LO, KS.
        Z.div_mod_to_equations. lia. }
      unfold SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK in S5.
      unfold id in FSEP, GSEP.
      clear - S5 FSEP GSEP SHF0 SHF1 SHW SHS AL ALO ALS. repeat split; lia.
Qed.
End XProof.
