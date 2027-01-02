(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitBSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerContextAU.

Section SerEntryKit.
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

  #[local] Ltac cszgK :=
    repeat match goal with
           | |- context [cells_size ?cs] => let n := eval vm_compute in (cells_size cs) in change (cells_size cs) with n
           end.
  #[local] Ltac zcK c := let v := eval vm_compute in c in change c with v in *.

  Lemma spriv_ser_entrySAU : forall (F : actxA) (K : spconstSAU) (SPE : Z) (s : trslotsSAU) (sv : svregsSAU) (m m' : mem),
    spctx_okSAU F K SPE -> sprivSAU F SPE s sv m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(ac_sp F - 16, ac_sp F + 24); (ac_sp F + SAU_S_OFF, ac_sp F + SAU_S_OFF + 24)] m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
    sprivSAU F SPE s sv m'.
  Proof.
    intros F K SPE s sv m m' SP ((j1 & S1) & S2 & (j3 & S3) & S4 & (j5 & S5) & S6 & FK & SZ & ST & SW) MU WM.
    close_ctxSAU F K SPE SP. unfold SAU_V_SIZE in VLO. unfold ARM_STACK_A in ALS.
    pose proof fk_fsize_trSAU as EFS. pose proof (div8_bounds (ac_fr F)) as DF.
    destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j4 & K4) & K5 & K6 & K7).
    pose proof (sv_cellsSAU_size sv) as E6. pose proof (slotsSAU_cells_size s) as E1.
    unfold sprivSAU, fkprivSAU. unfold V_A in *.
    zcK SAU_SLOT_OFF. zcK SAU_GAP_OFF. zcK SAU_SLOT_FR2. zcK SAU_S_OFF. zcK SAU_TR_SAVES. zcK SAU_TR_FRAME.
    zcK SAU_V_OFF. zcK SAU_TR_MID. zcK SAU_TR_LINE. zcK SAU_TR_RZ. zcK SAU_TR_FLAGW.
    assert (HA : win_amem [(ac_sp F - 16, ac_sp F + 24); (ac_sp F + 320, ac_sp F + 320 + 24)]).
    { unfold win_amem. constructor; [cbn [fst snd]; unfold amem_rng, SHB, HIGHMEM_LO in *; lia|].
      constructor; [cbn [fst snd]; unfold amem_rng, SHB, HIGHMEM_LO in *; lia|constructor]. }
    assert (DB : forall A n, A + n <= ac_sp F - 16 ->
              disjoint_from [(ac_sp F - 16, ac_sp F + 24); (ac_sp F + 320, ac_sp F + 320 + 24)] A n).
    { intros A n H. cbn [disjoint_from fst snd]. lia. }
    assert (DM : forall A n, ac_sp F + 24 <= A -> A + n <= ac_sp F + 320 ->
              disjoint_from [(ac_sp F - 16, ac_sp F + 24); (ac_sp F + 320, ac_sp F + 320 + 24)] A n).
    { intros A n H1 H2. cbn [disjoint_from fst snd]. lia. }
    assert (DA : forall A n, ac_sp F + 320 + 24 <= A ->
              disjoint_from [(ac_sp F - 16, ac_sp F + 24); (ac_sp F + 320, ac_sp F + 320 + 24)] A n).
    { intros A n H. cbn [disjoint_from fst snd]. lia. }
    assert (T : forall A cs, rw_cells psegsAUS m A cs ->
                disjoint_from [(ac_sp F - 16, ac_sp F + 24); (ac_sp F + 320, ac_sp F + 320 + 24)] A (Z.of_nat (cells_size cs)) ->
                rw_cells psegsAUS m' A cs).
    { intros A cs H D. eapply rw_cells_munchD; [exact H| exact MU| exact D]. }

    assert (SFn : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m' (ac_sp F) SPE)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA; [exact ST| lia| exact WM]).
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_split psegsAUS m' (ac_sp F) (ac_sp F + 24) SPE SFn ltac:(lia))) as ST24.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_carve psegsAUS m' (ac_sp F) (ac_sp F + 24) 24 ST24 ltac:(cbn; lia)) as [_ [junk Rj]].
    replace (ac_sp F + 24 - Z.of_nat 24) with (ac_sp F) in Rj by lia.
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_split psegsAUS m' (ac_sp F) (ac_sp F + 320 + 24) SPE SFn ltac:(lia))) as STS.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_carve psegsAUS m' (ac_sp F) (ac_sp F + 320 + 24) 24 STS ltac:(cbn; lia)) as [_ [junkS RjS]].
    replace (ac_sp F + 320 + 24 - Z.of_nat 24) with (ac_sp F + 320) in RjS by lia.
    split; [exists junk; exact Rj|].
    split; [apply (T _ _ S2); apply DM; cszgK; lia|].
    split; [exists j3; apply (T _ _ S3); apply DM; cszgK; lia|].
    split; [apply (T _ _ S4); apply DM; cszgK; lia|].
    split; [exists junkS; exact RjS|].
    split; [apply (T _ _ S6); apply DA; lia|].
    split.
    { split; [apply (T _ _ K1); apply DB; cszgK; lia|].
      split; [exists j2; apply (T _ _ K2); apply DB; cszgK; lia|].
      split; [exists ln; apply (T _ _ K3); apply DB; cszgK; lia|].
      split; [exists j4; apply (T _ _ K4); apply DB; cszgK; lia|].
      split; [apply (T _ _ K5); apply DB; cszgK; lia|].
      split; [apply (T _ _ K6); apply disjoint_from_band; [exact HA| |]; rewrite ?shadow_of_div; cszgK;
              unfold SHB, HIGHMEM_LO; lia|].
      apply (T _ _ K7). apply disjoint_from_band; [exact HA| |]; rewrite ?shadow_of_div; cszgK;
        unfold SAU_TR_SH_TAIL_OFF, SHB, HIGHMEM_LO; lia. }
    split; [eapply shz0_munch_band; [exact SZ| exact MU| exact HA| lia| lia| lia]|].
    split; [exact SFn|].
    unfold shw in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wr_at_transport; [exact SW| exact WM].
  Qed.

  Lemma aclient_ser352SAU : forall F K SPE a, spctx_okSAU F K SPE -> aclientA AI F (winFSAU F SPE) a ->
    aclientA AI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU F) (winVA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU F)) a.
  Proof.
    intros F K SPE a SP HC. close_ctxSAU F K SPE SP. unfold SAU_V_SIZE in VLO.
    unfold aclientA in *. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU. cbn [ac_sp ac_lb ac_fk].
    destruct HC as [[H1 H2]|[H|[(b & Hb & Hr & NW)|[H|(a' & Ha' & NW & E)]]]].
    - left. unfold winFSAU in H2. split; [lia|]. unfold winVA, V_A, SAU_V_SIZE in *. cbn [ac_fr]. unfold ARM_STACK_A in ALS. lia.
    - right. left. exact H.
    - right. right. left. exists b. split; [exact Hb|]. split; [exact Hr|].
      intros WV. exact (NW (winVA_winFSAU F SPE a WV)).
    - right. right. right. left. exact H.
    - right. right. right. right. exists a'. split; [| split; [| exact E]].
      + destruct Ha' as [X|X]; [left| right; exact X]. unfold winFSAU in NW. lia.
      + intros WV. exact (NW (winVA_winFSAU F SPE a' WV)).
  Qed.

  Lemma ser_scratch_keepSAU : forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (d : DS) (st : PStateA) (m m' : mem) (c : vmc) (s : trslotsSAU) (sv : svregsSAU),
    spctx_okSAU F K SPE -> fpA F RNG ->
    MemInvAc librep hp AI F RNG d st m c -> sprivSAU F SPE s sv m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(ac_sp F - 16, ac_sp F + 24); (ac_sp F + SAU_S_OFF, ac_sp F + SAU_S_OFF + 24)] m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m' ->
    MemInvAc librep hp AI F RNG d st m' c /\ sprivSAU F SPE s sv m' /\ presFA AI F (winFSAU F SPE) m m'.
  Proof.
    intros F K SPE RNG d st m mn c s sv SP FP MC PR MU WM MI.
    pose proof (spriv_ser_entrySAU F K SPE s sv m mn SP PR MU WM) as PRn.
    pose proof MC as M0. apply MemInvAc_iff in M0. destruct M0 as (LA & LBL & errv & MO).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.minvc_to_runSAU librep hp AI F K SPE s sv RNG d st m c SP PR MC) as UP.
    apply MemInvAc_iff in UP. destruct UP as (lA & lB & er & UO).
    pose proof UO as (UV & UR & UW & UCH & USCR & UH & ULR & UC & USO & UPAY & UCFG & I1 & I2 & I3 & UERR & UCEL & UMI & UST & UAUX & URT & USZ & USW & UVZ & UG & UVH & UPEN & UEV & USYS & USB & UGZ).
    pose proof MO as (MV & MR & MW & MCH & MSCR & MHP & MLR & MAE & MSO & MPAY & MCFG & MB1 & MB2 & MB3 & MERR & MCEL & MMI & ST0 & MAUX & MRT & SZ0 & SW0 & MT).
    close_ctxSAU F K SPE SP.
    zcK SAU_S_OFF.
    assert (WIN : win_amem [(ac_sp F - 16, ac_sp F + 24); (ac_sp F + 320, ac_sp F + 320 + 24)]).
    { unfold win_amem. constructor; [cbn [fst snd]; unfold amem_rng, HIGHMEM_LO, ARM_STACK_A in *; lia|].
      constructor; [cbn [fst snd]; unfold amem_rng, HIGHMEM_LO, ARM_STACK_A in *; lia|constructor]. }
    assert (DJS : forall a k, a + k <= ac_sp F - 16 ->
              disjoint_from [(ac_sp F - 16, ac_sp F + 24); (ac_sp F + 320, ac_sp F + 320 + 24)] a k).
    { intros a k B. cbn [disjoint_from fst snd]. lia. }
    assert (DJI : forall a k, a + k <= V_A F ->
              disjoint_from [(ac_sp F - 16, ac_sp F + 24); (ac_sp F + 320, ac_sp F + 320 + 24)] a k).
    { intros a k B. apply DJS. unfold SAU_V_SIZE, ARM_STACK_A in *. lia. }
    assert (S0 : scr_ivsA lA []) by (intros iv []).
    assert (WA : warmA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU F) [(ac_sp F - 16, ac_sp F + 24); (ac_sp F + 320, ac_sp F + 320 + 24)] []).
    { assert (Lo : ac_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU F) = ac_sp F + 352 - ARM_STACK_A) by reflexivity.
      assert (Hi : ac_sp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU F) = ac_sp F + 352) by reflexivity.
      apply warmA_cons_stk; rewrite ?Lo, ?Hi; try solve [cbv delta [ARM_STACK_A]; lia].
      apply warmA_cons_stk; rewrite ?Lo, ?Hi; try solve [cbv delta [ARM_STACK_A]; lia].
      apply warmA_nil. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctx_siteSAU F K SPE SP) as Usite.
    assert (STn : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS mn (ac_lo F) (ac_sp F)).
    { eapply A_dkitF.stk_wmonoA; [exact ST0|lia|exact WM]. }
    assert (STu : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS mn (ac_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU F)) (ac_sp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU F))).
    { eapply A_dkitF.stk_wmonoA; [exact UST|cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU ac_lo]; lia|exact WM]. }
    assert (SZn : stk_shz0 psegsAUS mn (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *. eapply shz0_munch_band; [exact SZ0|exact MU|exact WIN| | | ]; unfold ARM_STACK_A in *; lia. }
    assert (SWn : stk_shw psegsAUS mn (ac_sp F) ARM_STACK_A).
    { unfold stk_shw, shw in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wr_at_transport; eassumption. }
    assert (SZU : stk_shz0 psegsAUS mn (ac_sp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU F)) ARM_STACK_A).
    { unfold stk_shz0 in *. eapply shz0_munch_band; [exact USZ|exact MU|exact WIN| | | ]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU ac_sp]; unfold ARM_STACK_A in *; lia. }
    assert (VN : VAT psegsAUS mn (V_A F) c).
    { eapply rw_cells_munchD; [exact MV|exact MU|rewrite vcells_size].
      apply DJS. unfold VSIZE, SAU_V_SIZE, ARM_STACK_A in *. lia. }
    assert (Un : MemInvAc librep hp AI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU F) RNG d st mn c).
    { eapply (minvc_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU F) RNG d d st st m mn
                [(ac_sp F - 16, ac_sp F + 24); (ac_sp F + 320, ac_sp F + 320 + 24)] [] c c lA lB er UO Usite MU WM WA S0 MI STu);
        try reflexivity; try exact SZU; try exact VN; try exact MR; try exact MW; try exact UR; try exact UW; try exact UGZ.

      all: first
        [ solve [eapply stdout_file_munchA; [exact USO|exact MU|apply DJI|apply DJI]; unfold V_A, SAU_V_OFF; lia]
        | solve [eapply sys_cells_imgSAU; [exact USYS|exact MU|apply DJI; lia]]
        | solve [eapply sbufs_cellsA_img; [exact USB|exact MU|apply DJI; lia]]
        | solve [eapply scratch_okA_munchD; [exact USCR|reflexivity|exact MU|apply DJI|apply DJI|apply DJI|apply DJI|];
                 try (unfold V_A, SAU_V_OFF; lia);
                 intros b Hb;
                 assert (HbL : In b (ac_lb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU F) ++ lA ++ lB)) by (apply in_or_app; right; apply in_or_app; left; exact Hb);
                 pose proof (V_apart_blk AI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU F) 0 RNG st lA lB m UH Usite b HbL) as HB;
                 pose proof (blkA_range AI (ac_L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU F)) RNG (psa_m st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU F) lA lB m b UH HbL) as (_ & _ & BA);
                 apply DJS; first [lia | cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU ac_lo ac_L ac_sp] in *; unfold ARM_STACK_A in *; lia]]
        | (idtac; match goal with |- ?G => idtac G end; fail 1) ]. }
    split.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.minvc_from_runSAU librep hp AI F K SPE RNG d st mn mn c (ac_sp F));
        first [assumption|lia|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl]. }
    split; [exact PRn|].
    pose proof (presF_armA AI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerContextAU.SerializerContextAU.run_ctxSAU F) RNG st lA lB m mn
                  [(ac_sp F - 16, ac_sp F + 24); (ac_sp F + 320, ac_sp F + 320 + 24)] [] UH Usite MU WM WA S0) as HH.
    intros a HAL HA. apply HH; [exact HAL|exact (aclient_ser352SAU F K SPE a SP HA)].
  Qed.
  Lemma ser_entry_keepSAU : forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (d : DS) (st : PStateA) (m m' : mem) (c : vmc) (s : trslotsSAU) (sv : svregsSAU),
    spctx_okSAU F K SPE -> fpA F RNG ->
    MemInvAc librep hp AI F RNG d st m c -> sprivSAU F SPE s sv m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(ac_sp F, ac_sp F + 24); (ac_sp F + SAU_S_OFF, ac_sp F + SAU_S_OFF + 24)] m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m' ->
    MemInvAc librep hp AI F RNG d st m' c /\ sprivSAU F SPE s sv m' /\ presFA AI F (winFSAU F SPE) m m'.
  Proof.
    intros F K SPE RNG d st m mn c s sv SP FP MC PR MU WM MI.
    eapply ser_scratch_keepSAU; try eassumption.
    eapply munch_weaken; [|exact MU].
    unfold sub_fp. intros a. cbn [outside fst snd]. lia.
  Qed.
  Lemma ser_push_keepSAU : forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (d : DS) (st : PStateA) (m m' : mem) (c : vmc) (s : trslotsSAU) (sv : svregsSAU),
    spctx_okSAU F K SPE -> fpA F RNG ->
    MemInvAc librep hp AI F RNG d st m c -> sprivSAU F SPE s sv m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(ac_sp F - 16, ac_sp F); (ac_sp F + SAU_S_OFF, ac_sp F + SAU_S_OFF + 24)] m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m' ->
    MemInvAc librep hp AI F RNG d st m' c /\ sprivSAU F SPE s sv m' /\ presFA AI F (winFSAU F SPE) m m'.
  Proof.
    intros F K SPE RNG d st m mn c s sv SP FP MC PR MU WM MI.
    eapply ser_scratch_keepSAU; try eassumption.
    eapply munch_weaken; [|exact MU].
    unfold sub_fp. intros a. cbn [outside fst snd]. lia.
  Qed.
End SerEntryKit.
