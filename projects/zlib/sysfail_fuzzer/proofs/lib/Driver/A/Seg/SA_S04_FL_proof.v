(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame ArmStmtSA SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DispatchSA ArmBudLemSA D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA ASpPresSA A_minvA ASpKitSA ASpKitFSA ASpCloseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require KillKeepSA AFpZoneSA ASpKitSSA EntryKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA DinvLiftA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD SysOkKeep59A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_S04_FL_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_S04_FL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section FLProofSA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.

  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).

   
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

   
  Hypothesis DCALL : forall k, (k < 59)%N ->
    DispatchSA.dsl_step_call_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA k.
   
  Hypothesis DKEEP : DinvLiftA.dinv_keep59A RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd.
   
  Hypothesis EKK : DispatchSA.EXIT_KIT_KEEP_lawA AI exit_kitA.
   
  Hypothesis DPREM : forall F RNG (d : DS) st m, MemInvA librep hp AI F RNG d st m -> ArmSpecSA.dinv d -> DinvLiftA.DPREA d.
   
  Hypothesis AKEEP : SysOkKeep59A.sysok_keep59A RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd.

   
  Lemma rw_cells_slotSA : forall m A L n k, rw_cells psegsAS m A L ->
    rw_cells psegsAS m (A + Z.of_nat (cells_size (firstn n L))) (firstn k (skipn n L)).
  Proof using Type.
    intros m A L n k H. rewrite <- (firstn_skipn n L) in H. apply EntryKitA.rw_cells_app in H. destruct H as [_ H].
    rewrite <- (firstn_skipn k (skipn n L)) in H. apply EntryKitA.rw_cells_app in H. destruct H as [H _]. exact H.
  Qed.

   
  Lemma account_keepSA : forall opn r (d : DS), 0 <= r <= 2 ->
    d_h (SpinePureSA.account_fun opn r d) = d_h d /\ d_steps (SpinePureSA.account_fun opn r d) = d_steps d
    /\ d_t (SpinePureSA.account_fun opn r d) = d_t d /\ d_blocks (SpinePureSA.account_fun opn r d) = d_blocks d
    /\ d_arena (SpinePureSA.account_fun opn r d) = d_arena d /\ d_prog (SpinePureSA.account_fun opn r d) = d_prog d
    /\ d_cfg (SpinePureSA.account_fun opn r d) = d_cfg d /\ d_sched32 (SpinePureSA.account_fun opn r d) = d_sched32 d
    /\ d_alloc_n (SpinePureSA.account_fun opn r d) = d_alloc_n d.
  Proof using Type.
    intros opn r d Hr. assert (Hc : r = 0 \/ r = 1 \/ r = 2) by lia.
    destruct Hc as [ E | [ E | E ] ]; subst r; destruct d; repeat split; reflexivity.
  Qed.

  Lemma frag_FLx_for (arm_ready : actxA -> word -> mem -> DS -> Prop)
    (frame_ready : actxA -> Z -> svregsSA -> DS -> Prop)
    (absent : forall F SPE sv d, frame_ready F SPE sv d -> SysAbsentOk.sys_absent_ok (zt_sys (d_t d)))
    (prepare : forall F K SPE k s sv m d, spctx_okSA F K SPE -> sprivSA F SPE k s sv m ->
       frame_ready F SPE sv d -> arm_ready F (Z_to_bv 64 SPE) m (sd_steps d (d_steps d + 1)))
    (call : forall k, (k < 59)%N -> DispatchSA.dsl_step_call_stmtSA_for RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA arm_ready k) :
    SA_S04_FL.frag_FLx_stmtSA_for RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA frame_ready.
  Proof.
    unfold SA_S04_FL.frag_FLx_stmtSA_for.
    intros F K SPE RNG d st m k s sv raw x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
           SP FP MI SPR DC RB RNE SB NOK NLE NSK NB DINV ROOM FRM EKX ARV input.
    pose proof (absent _ _ _ _ input) as SABS.
    destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    close_ctxSA F K SPE SP.
    pose proof (minv_wfcA librep hp AI _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & MO12 & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
     
    eapply (KillKeepSA.implMDA_bindDS RNG _ _ d st
              (fun p s' R' ms' => p = (tt, sd_steps d (d_steps d + 1)) /\ s' = st /\ R' = RNG /\ ms' =
                 MS (lregsSA F SPE x1 x5 x6 x7 (Z_to_bv 64 raw) x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                    FR (Z_to_bv 64 SA_DISPATCH) fc None m (seg_rom psegsAS))).
    { unfold DslPrimD.modify, DslMonad.modifyD. apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. repeat split. }
    intros [] d1 s1 R1 ms1 (E1 & E2 & E3 & E4). injection E1 as E1. subst d1 s1 R1 ms1.
    cbv zeta.
     
    assert (OPS : dtD_ops TGT = 59%N) by reflexivity.
    assert (KLT : (Z.to_N raw mod dtD_ops TGT < 59)%N) by (rewrite OPS; apply N.mod_lt; discriminate).
    assert (EOP : Z.of_N (Z.to_N raw mod dtD_ops TGT)%N = raw mod 59) by (rewrite OPS, N2Z.inj_mod, Z2N.id by lia; reflexivity).
     
    eapply (D_DISPATCH_proofSA.implMDA_evtFSA RNG _ st _
              (fun ms' => exists (m1 : mem) (y12 : word),
                 ms' = MS (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (Z_to_bv 64 SA_DRET) x5 x6 x7 (Z_to_bv 64 (V_A F))
                             (Z_to_bv 64 (raw mod 59)) y12 (Z_to_bv 64 59) x14 x15 x16 x17 x19 (Z_to_bv 64 (raw mod 59)) x21
                             x28 x29 x30 x31)
                          FR (Z_to_bv 64 SA_DENTRY) fc None m1 (seg_rom psegsAS)
                 /\ VAT psegsAS m1 (V_A F) (inc_stepsSA c) /\ munch [(V_A F + 80, V_A F + 88)] m m1
                 /\ wmono psegsAS m m1 /\ mem_inv psegsAS m1)).
    { change (lregsSA F SPE x1 x5 x6 x7 (Z_to_bv 64 raw) x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
        with (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
                x1 x5 x6 x7 (Z_to_bv 64 raw) x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31).
      eapply (tr_DCSA RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) raw c m FR fc
                x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31).
      - exact VIM.
      - unfold VSIZE, SA_V_SIZE, ARM_STACK_A in *. lia.
      - exact RB.
      - exact V.
      - exact WFC.
      - pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & _).
        pose proof (vw_budget _ WF) as VB. pose proof (vw_step_max _ WF) as VSM.
        rewrite E12. clear - SB VB VSM. lia.
      - exact MEMI.
      - exact FP6.
      - intros m1 y12 V1 MU1 WM1 MI1. apply ExecF.evtF_done. exists m1, y12.
        exact (conj eq_refl (conj V1 (conj MU1 (conj WM1 MI1)))). }
    intros ms1 (m1 & y12 & EMS & V1 & MU1 & WM1 & MI1). subst ms1.
     
    assert (ST1 : stk psegsAS m1 (ac_lo F) (ac_sp F))
      by (eapply stk_munchA; [exact STK| exact MU1| exact WM1| cbn; split; [unfold SA_V_SIZE in VLO; lia| exact I]]).
    assert (CL1 : MemInvA librep hp AI F RNG (sd_steps d (d_steps d + 1)) st m1 /\ sprivSA F SPE k s sv m1
                  /\ presFA AI F (winFSA F SPE) m m1).
    { eapply (frag_closeSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d (sd_steps d (d_steps d + 1)) st m m1
                k s sv c (inc_stepsSA c) LA LBL errv _ (ac_sp F - 16) SP MO SPR MU1 WM1 MI1 ST1).
      - constructor; [left; cbn; unfold SA_V_SIZE; lia| constructor].
      - unfold ARM_STACK_A in ALS; lia.
      - lia.
      - exact V1.
      - unfold inc_stepsSA. vm_rel_fromA REL.
      - destruct WF; constructor; dvcbnA; try assumption; lia.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - intros i g Hi Hg. cbn [d_h d_steps sd_steps] in Hg |- *.
        destruct (GZB i g Hi Hg) as [HL HS].
        assert (ES : d_steps (sd_steps d (d_steps d + 1)) = d_steps d + 1) by reflexivity.
        unfold GzBoundS.gz_runU. rewrite ?ES. split; [exact HL|]. unfold GzBoundS.GZ_STEP in *. lia. }
    destruct CL1 as (MI1' & SPR1 & PR1).
    pose proof SP as (_ & _ & _ & ESP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ESP0 & ES1).
     
    assert (GZR1 : gz_roomSA (sd_steps d (d_steps d + 1))).
    { split; [cbn; pose proof (vw_steps _ WF); lia|].
      intros i g Hi Hg. cbn [d_h d_steps sd_steps] in Hg |- *. replace (d_steps d + 1 - 1) with (d_steps d) by lia.
      exact (GZB i g Hi Hg). }
     
    assert (GL1 : glob_shzSA m1).
    { destruct MI1' as (c1 & MC1). apply MemInvAc_iff in MC1. destruct MC1 as (LA1 & LBL1 & errv1 & MO1).
      pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GLOB1 & _).
      exact GLOB1. }
    assert (EK1 : exit_kitA m1) by exact (EKK F (winFSA F SPE) m m1 EKX PR1 GL1).
     
    assert (PRE1 : DispatchSA.dsl_call_preA RESV librep hp AI exit_kitA F RNG (Z.to_N raw mod dtD_ops TGT)%N
                     (sd_steps d (d_steps d + 1)) st (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) fc m1).
    { unfold DispatchSA.dsl_call_preA.
      split; [exact KLT|]. split; [exact AOK|]. split; [exact ES1|]. split; [exact FP|]. split; [exact MI1'|].
      split; [exact DINV|]. split; [exact ROOM|]. split; [exact NB|]. split; [exact ARV|].
      split.
      { destruct (stk_carve psegsAS m1 (ac_lo F) (ac_sp F) 224 ST1 ltac:(unfold ARM_STACK_A in ALS; lia)) as [_ (junk & J)].
        exists junk. replace (ac_s1 F) with (ac_sp F - Z.of_nat 224) by (unfold SA_DS_FRAME in ES1; lia). exact J. }
      split; [reflexivity|]. split; [reflexivity|]. split; [exact FRM|]. split; [exact EK1|]. split; [exact GZR1|].
      pose proof (al_top_speSA F K SPE SP). lia. }
     
    rewrite <- EOP.
    eapply KillKeepSA.implMDA_bindDS.
    { eapply ArmBudLemSA.implMDA_tall_and; [eapply ArmBudLemSA.implMDA_tall_and|].
      - exact (call _ KLT F RNG _ st (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 (ac_sp F))
                 y12 (Z_to_bv 64 59) x14 x15 x16 x17 (Z_to_bv 64 SHB) x19
                 (Z_to_bv 64 (Z.of_N (Z.to_N raw mod dtD_ops TGT)%N)) x21 (Z_to_bv 64 SA_FNV_BASIS)
                 (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 (V_A F + 576)) (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (V_A F + 192))
                 (Z_to_bv 64 1) x28 x29 x30 x31 FR fc m1 PRE1 (prepare _ _ _ _ _ _ _ _ SP SPR1 input)).
      - exact (DKEEP _ KLT _ st DINV (proj1 ROOM) (DPREM F RNG _ st m1 MI1' DINV)).
      - pose proof (DPREM F RNG _ st m1 MI1' DINV) as DPR1.
        exact (AKEEP _ KLT _ st (conj (conj DINV (conj (proj1 ROOM) DPR1)) (conj (DinvLiftA.DPREA_sys _ DPR1) SABS))). }
    intros rcv d4 s' RNG' ms' [[HQ DI4] AB4]. cbn [fst snd] in DI4, AB4. cbv beta iota in HQ.
    destruct HQ as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & fr
                    & EMS & FRM' & RC & FPK & MI4 & FR224 & PR' & AF).
    subst ms'.
     
    rewrite SpinePureSA.accountD_eq. unfold DslPrimD.modify, DslMonad.modifyD. apply ImplAKit.implMDA_ret.
    set (opn := Z.of_N (Z.to_N raw mod dtD_ops TGT)%N) in *.
    assert (OPB : 0 <= opn < 59) by (subst opn; rewrite EOP; apply Z.mod_pos_bound; lia).
     
    pose proof MI4 as MI4'.
    destruct MI4 as (c4 & MC4). apply MemInvAc_iff in MC4. destruct MC4 as (LA4 & LBL4 & errv4 & MO4).
    pose proof (minv_wfcA librep hp AI _ _ _ _ _ c4 LA4 LBL4 errv4 AOK MO4) as WFC4.
    pose proof MO4 as (V4 & REL4 & WF4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI4 & STK4 & _ & _
                       & _ & _ & _ & _ & _ & _ & _ & _ & _ & GZB4 & _).
    pose proof REL4 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & _).
    pose proof (vw_n_ok _ WF4) as W1. pose proof (vw_n_liberr _ WF4) as W2. pose proof (vw_n_skip _ WF4) as W3.
    pose proof (vw_budget _ WF4) as W4. pose proof (vw_step_max _ WF4) as W5.
    pose proof (AFpZoneSA.fpA_fpk_minv AI librep hp F RNG RNG' RNG' d4 s' m' AOK MI4' FPK FP) as FP'.
    pose proof FP' as (FQ1 & FQ2 & FQ3 & FQ4 & FQ5 & FQ6 & FQ7 & FQ8 & FQ9).
     
    assert (SPR2 : sprivSA F SPE k s sv m')
      by exact (ASpKitSSA.sprivSA_presFA AI F K SPE (winVA F) k s sv m1 m' SP SPR1 PR' (ASpKitSSA.win_privSA_winVA F K SPE SP)).
    pose proof SPR2 as ((X & sh & sn & st0 & pad & SL) & _).
    pose proof (rw_cells_slotSA _ _ _ 30 2 SL) as CP. pose proof (rw_cells_slotSA _ _ _ 43 1 SL) as CF.
    cbn [firstn skipn sa_tr_slot_cells cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in CP, CF.
    change (Z.of_nat 240) with 240 in CP. change (Z.of_nat 344) with 344 in CF.
    replace (ac_fr F + 136) with (V_A F + 104) in CP by (unfold V_A, SA_V_OFF; lia).
    replace (ac_fr F + 120) with (V_A F + 88) in CP by (unfold V_A, SA_V_OFF; lia).
     
    change (mkR (Z_to_bv 64 SA_DRET) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) t0' t1' t2'
              (Z_to_bv 64 SPE) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 rcv) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 SHB) x19
              (Z_to_bv 64 opn) x21 (Z_to_bv 64 SA_FNV_BASIS) (Z_to_bv 64 (shadow_of (ac_fr F)))
              (Z_to_bv 64 (V_A F + 576)) (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (V_A F + 192)) (Z_to_bv 64 1) t3' t4' t5' t6')
      with (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (Z_to_bv 64 SA_DRET) t0' t1' t2' (Z_to_bv 64 rcv)
              a1' a2' a3' a4' a5' a6' a7' x19 (Z_to_bv 64 opn) x21 t3' t4' t5' t6').
    eapply (tr_ACSA RNG' _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) rcv opn c4 m' FR' fc'
              (Z_to_bv 64 SA_DRET) t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' x19 x21 t3' t4' t5' t6').
    - exact VIM.
    - unfold VSIZE, SA_V_SIZE, ARM_STACK_A in *. lia.
    - unfold VSIZE, SA_V_SIZE, ARM_STACK_A in *. lia.
    - unfold SA_TR_FRAME. lia.
    - exact RC.
    - exact OPB.
    - exact V4.
    - exact WFC4.
    - rewrite G13. clear - W1 W4 W5. lia.
    - rewrite G14. clear - W2 W4 W5. lia.
    - rewrite G15. clear - W3 W4 W5. lia.
    - exact MEMI4.
    - exact FQ6.
    -  
      eapply ExecF.rng_sub; [exact FQ1| ..]; pose proof (al_top_speSA F K SPE SP); unfold ARM_STACK_A in *; lia.
    -  
      left. unfold VSIZE, SA_V_SIZE, ARM_STACK_A in *. lia.
    - exact CP.
    - exact CF.
    - intros m2 y10 y11 y12' V2 MU2 WM2 MI2. apply ExecF.evtF_done. cbn [snd].
       
      assert (ST2 : stk psegsAS m2 (ac_lo F) (ac_sp F))
        by (eapply stk_munchA; [exact STK4| exact MU2| exact WM2|
              cbn; split; [unfold SA_V_SIZE in VLO; lia| split; [unfold SA_V_SIZE in VLO; lia| exact I]]]).
      pose proof (account_keepSA opn rcv d4 RC) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9).
      assert (DIA : dinv (SpinePureSA.account_fun opn rcv d4)).
      { apply SpinePureSA.dinv_account; [exact DI4| ..].
        - rewrite (af_n_ok _ _ AF), (af_budget _ _ AF). exact NOK.
        - rewrite (af_n_liberr _ _ AF), (af_budget _ _ AF). exact NLE.
        - rewrite (af_n_skip _ _ AF), (af_budget _ _ AF). exact NSK. }
      assert (CL2 : MemInvA librep hp AI F RNG' (SpinePureSA.account_fun opn rcv d4) s' m2 /\ sprivSA F SPE k s sv m2
                    /\ presFA AI F (winFSA F SPE) m' m2).
      { eapply (frag_closeSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG' d4
                  (SpinePureSA.account_fun opn rcv d4) s' m' m2 k s sv c4 (acct_vmcSA opn rcv c4) LA4 LBL4 errv4 _ (ac_sp F - 16)
                  SP MO4 SPR2 MU2 WM2 MI2 ST2).
        - constructor; [left; cbn; unfold SA_V_SIZE; lia| constructor; [left; cbn; unfold SA_V_SIZE; lia| constructor]].
        - unfold ARM_STACK_A in ALS; lia.
        - lia.
        - exact V2.
        - assert (Hc : rcv = 0 \/ rcv = 1 \/ rcv = 2) by lia.
          destruct Hc as [ E | [ E | E ] ]; subst rcv;
            unfold SpinePureSA.account_fun, norm_rc, DSL_OK, DSL_LIBERR, DSL_SKIP, acct_vmcSA; cbn [Z.eqb orb Pos.eqb];
            vm_rel_fromA REL4.
        - exact (di_wf _ DIA).
        - reflexivity.
        - reflexivity.
        - exact K5.
        - exact K1.
        - exact K3.
        - exact K4.
        - exact K6.
        - exact K7.
        - exact K8.
        - exact K9.
        - intros i g Hi Hg. rewrite K1 in Hg. rewrite K2. exact (GZB4 i g Hi Hg). }
      destruct CL2 as (MI2' & SPR3 & PR3).
      split; [exact FPK|].
      exists (Z_to_bv 64 SA_DRET), t0', t1', t2', y10, y11, y12', a3', a4', a5', a6', a7', x19, (Z_to_bv 64 opn), x21,
        (Z_to_bv 64 1), t3', t4', t5', t6', FR', fc', m2.
      split; [reflexivity|].
      split; [exact FRM'|]. split; [exact MI2'|]. split; [exact SPR3|].
      split.
      {  
        eapply presFA_trans; [exact PR1| eapply presFA_trans; [| exact PR3]].
        eapply presFA_weaken; [exact PR'| intros a Ha; apply winVA_winFSA; exact Ha]. }
      split.
      { exists rcv, d4. split; [exact RC|]. split; [exact DI4|]. split; [exact AF| reflexivity]. }
       
      first [rewrite K3; exact (SysOkD.sys_ok_absent _ AB4)
            | cbn [snd]; rewrite K3; exact (SysOkD.sys_ok_absent _ AB4)
            | idtac "FLABS"; match goal with |- ?G => idtac G end; fail 1].
  Qed.
  Lemma frag_FLx_proofSA :
    SA_S04_FL.frag_FLx_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA.
  Proof.
    eapply frag_FLx_for; [| |exact DCALL]; intros; assumption.
  Qed.
End FLProofSA.
