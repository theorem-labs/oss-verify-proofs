(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep VmCells DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec BudDef BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure BudLift.
From stdpp Require base.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvLift.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzInHeapS.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DispatchS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_S04_FL_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_S04_FL.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section FLProofS.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  #[local] Abbreviation TGT := (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation MINV := (MemInvS librep hp).

   
  Hypothesis LRF : LR_FRAME_lawS librep.
  Hypothesis LRV : LR_VM_lawS librep.
   
  Hypothesis DCALL : forall k, (k < 59)%N -> dsl_step_call_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp k.
   
  Hypothesis DKEEP : forall k, (k < 59)%N -> DinvLift.dinv_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd k.
   
  Hypothesis SKEEP : forall k, (k < 59)%N -> SysOkD.keeps_sysok (fun d : DS => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ SysOkD.sys_ok (DslZlibS.zt_sys (d_t d))) (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) k).
  

  Hypothesis LRB : LR_BLKS_lawS librep.
  Hypothesis LRK : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis GZOK : forall m L p g, GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    List.NoDup (GzStateS.gz_blks g) -> GzCloseRunS.gzclose_ok g.
  

  Hypothesis GZWQ : forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g.
  

  Hypothesis GZUI : forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI g.
   
  Hypothesis GZWB : forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB g.

   
  Lemma dpre_of_minvS : forall F (d : DS) st m c, MemInvSc librep hp F d st m c -> dinv d -> DinvLift.DPRE d.
  Proof using LRB LRK GZOK GZWQ GZUI GZWB.
    intros F d st m c HMC DI.
    pose proof HMC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SYS & _).
    destruct (LRB _ _ _ _ _ LR) as [PERM LBLR].
    apply DinvLift.DPRE_intro; [exact PERM| | exact (SysCellsP.sys_cells_wf _ _ _ _ SYS)| | |].
    2: {  
      intros i g Hg HR.
      assert (Hi : (i < 16)%N).
      { destruct (N.lt_ge_cases i 16) as [H|H]; [exact H|]. exfalso.
        rewrite KitFacts.nthN_nth, nth_overflow in Hg by (rewrite (vw_h_len _ WF); lia). discriminate. }
      exact (GZWQ _ _ _ _ (proj1 (proj2 (LRK _ _ _ _ _ LR)) i g Hi Hg) HR). }
    2: {  
      intros i g Hg HR.
      assert (Hi : (i < 16)%N).
      { destruct (N.lt_ge_cases i 16) as [H|H]; [exact H|]. exfalso.
        rewrite KitFacts.nthN_nth, nth_overflow in Hg by (rewrite (vw_h_len _ WF); lia). discriminate. }
      exact (GZUI _ _ _ _ (proj1 (proj2 (LRK _ _ _ _ _ LR)) i g Hi Hg) HR). }
    2: {  
      intros i g Hg HR.
      assert (Hi : (i < 16)%N).
      { destruct (N.lt_ge_cases i 16) as [H|H]; [exact H|]. exfalso.
        rewrite KitFacts.nthN_nth, nth_overflow in Hg by (rewrite (vw_h_len _ WF); lia). discriminate. }
      exact (GZWB _ _ _ _ (proj1 (proj2 (LRK _ _ _ _ _ LR)) i g Hi Hg) HR). }
    intros i g Hg.
    assert (Hi : (i < 16)%N).
    { destruct (N.lt_ge_cases i 16) as [H|H]; [exact H|]. exfalso.
      rewrite KitFacts.nthN_nth, nth_overflow in Hg by (rewrite (vw_h_len _ WF); lia). discriminate. }
    pose proof (proj1 (proj2 (LRK _ _ _ _ _ LR)) i g Hi Hg) as HINV.
    apply (GZOK _ _ _ _ HINV).
    assert (NDL : List.NoDup (map blk_id LBL)).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite !map_app in ND.
      destruct (GzInHeapS.nodup_app_split _ _ _ ND) as [_ ND2]. destruct (GzInHeapS.nodup_app_split _ _ _ ND2) as [_ ND3]. exact ND3. }
    pose proof (GzInHeapS.gz_in_heap_slotS d [] LBL i g Hg (proj2 (di_ids _ DI)) PERM LBLR NDL) as (ND & _).
    exact (proj1 (stdpp.base.NoDup_ListNoDup _) ND).
  Qed.

   
  Lemma op_indexS : forall raw, 0 <= raw < 256 ->
    Z.of_N (Z.to_N raw mod dtD_ops TGT)%N = raw mod 59 /\ (Z.to_N raw mod dtD_ops TGT < 59)%N.
  Proof using Type.
    intros raw RB. cbn [dtD_ops zlib_targetSP zlib_targetS zlib_targetS_e]. split.
    - rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
    - apply N.mod_lt. discriminate.
  Qed.

   
  Lemma account_keepS : forall opn r (d : DS), 0 <= r <= 2 ->
    d_h (SpinePure.account_fun opn r d) = d_h d /\ d_steps (SpinePure.account_fun opn r d) = d_steps d
    /\ d_t (SpinePure.account_fun opn r d) = d_t d /\ d_blocks (SpinePure.account_fun opn r d) = d_blocks d
    /\ d_arena (SpinePure.account_fun opn r d) = d_arena d /\ d_prog (SpinePure.account_fun opn r d) = d_prog d
    /\ d_cfg (SpinePure.account_fun opn r d) = d_cfg d /\ d_sched32 (SpinePure.account_fun opn r d) = d_sched32 d
    /\ d_alloc_n (SpinePure.account_fun opn r d) = d_alloc_n d.
  Proof using Type.
    intros opn r d Hr. assert (Hc : r = 0 \/ r = 1 \/ r = 2) by lia.
    destruct Hc as [ E | [ E | E ] ]; subst r; destruct d; repeat split; reflexivity.
  Qed.

   
  Lemma minv_acctS : forall F (d4 : DS) st m m' (c4 : vmc) W opn rcv,
    sactx_ok F -> MemInvSc librep hp F d4 st m c4 -> 0 <= rcv <= 2 -> dinv d4 ->
    d_n_ok d4 < d_budget d4 -> d_n_liberr d4 < d_budget d4 -> d_n_skip d4 < d_budget d4 ->
    munch W m m' -> wmono psegsS m m' -> wbelow W (ac_lo F) (ac_sp F + S_V_OFF + 648) -> mem_inv psegsS m' ->
    stk psegsS m' (ac_lo F) (ac_sp F) -> VAT psegsS m' (ac_sp F + S_V_OFF) (acct_vmcS opn rcv c4) ->
    MemInvSc librep hp F (SpinePure.account_fun opn rcv d4) st m' (acct_vmcS opn rcv c4).
  Proof using LRF LRV.
    intros F d4 st m m' c4 W opn rcv SA HMC RC DI B1 B2 B3 MU WM WB MI ST V'.
    pose proof HMC as (LA & LBL & V & REL & _).
    pose proof (account_keepS opn rcv d4 RC) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9).
    pose proof (di_wf _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.dinv_account d4 opn rcv DI B1 B2 B3)) as WF'.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PA_fr_lib.minvc_step librep hp LRF LRV F d4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.account_fun opn rcv d4) st m m' W c4 (acct_vmcS opn rcv c4)
              SA HMC MU WM WB MI ST V' _ WF' eq_refl eq_refl K5 K1 K3 K4 K6 K7 K8 K9
              ltac:(first [exact K2| exact (Z.eq_le_incl _ _ (eq_sym K2))])).
    assert (Hc : rcv = 0 \/ rcv = 1 \/ rcv = 2) by lia.
    destruct Hc as [ E | [ E | E ] ]; subst rcv;
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.account_fun, norm_rc, DSL_OK, DSL_LIBERR, DSL_SKIP, acct_vmcS; cbn [Z.eqb orb Pos.eqb]; vm_rel_from REL.
  Qed.

  

  Lemma gz_room_of_minvS : forall F (d : DS) st m c, MemInvSc librep hp F d st m c -> gz_roomS (sd_steps d (d_steps d + 1)).
  Proof using Type.
    intros F d st m c HMC.
    pose proof HMC as (LA & LBL & _ & _ & WF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & GZR & _).
    split; [cbn; pose proof (proj1 (vw_steps _ WF)); lia|].
    intros i g Hi Hg. cbn in Hg |- *. replace (d_steps d + 1 - 1) with (d_steps d) by lia. exact (GZR i g Hi Hg).
  Qed.

  Lemma frag_FLx_proof : frag_FLx_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LRF LRV DCALL DKEEP SKEEP LRB LRK GZOK GZWQ GZUI GZWB.
    unfold frag_FLx_stmtS.
    intros F K d st m s sv raw x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 FR fc
      SP MI SPR DC RB RNE SB NOK NLE NSK NB DINV ROOM FRM EKX BUD HSO.
    destruct MI as (c & HMC).
    pose proof HMC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                       & SYS & SB0 & MEMI & ST & AUX & GZR).
    pose proof (proj1 SP) as SA.
    pose proof SA as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in CE, ALO, AAB.
    pose proof (vw_steps _ WF) as VS. pose proof (vw_budget _ WF) as VB. pose proof (vw_step_max _ WF) as VSM.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia. exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & Erest).
    destruct (op_indexS raw RB) as [EOP KLT].
     
    apply implMD_modify_bind. cbv zeta.
     
    apply implM_prefix'.
    unfold lregsS.
    idtac "OPENED".
    eapply (tr_DCS _ (ac_sp F) raw c m FR fc x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31);
      [clear - AL CE ALO; lia| unfold S_TR_FRAME; clear - AAB AB47; lia| exact RB| exact V| exact WFC| idtac| exact MEMI| ].
    { rewrite E12. clear - SB VB VSM. lia. }
    intros m1 y12 V1 MU1 WM1 MI1.
    apply evt_done.
     
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; split; [lia| exact I]]).
    assert (HMC1 : MemInvSc librep hp F (sd_steps d (d_steps d + 1)) st m1 (inc_stepsS c)).
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PA_fr_lib.minvc_step librep hp LRF LRV F d (sd_steps d (d_steps d + 1)) st m m1 [(ac_sp F + 560, ac_sp F + 568)] c (inc_stepsS c) SA HMC MU1 WM1 _ MI1 ST1 V1 _ _
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl _).
      - constructor; [cbn; unfold S_V_OFF; lia| constructor].
      - unfold inc_stepsS. vm_rel_from REL.
      - destruct WF; constructor; dvcbn; try assumption; try lia.
      - cbn. lia. }
     
    assert (PRE1 : dsl_call_preS librep hp F (Z.to_N raw mod dtD_ops TGT)%N (sd_steps d (d_steps d + 1)) st (wz (ac_gp F)) (wz RATP) fc m1).
    { split; [exact KLT|]. split; [exact SA|]. split; [exists (inc_stepsS c); exact HMC1|].
      split; [exact DINV|]. split; [exact ROOM|]. split; [exact NB|].
      split.
      { destruct (stk_carve psegsS m1 (ac_lo F) (ac_sp F) 336 ST1 ltac:(lia)) as [_ (junk & J)].
        exists junk. replace (ac_sp F - S_DS_FRAME) with (ac_sp F - Z.of_nat 336) by (unfold S_DS_FRAME; lia). exact J. }
      split; [reflexivity|]. split; [reflexivity|]. split; [exact FRM|].
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.exit_kitP_munch; [exact MU1| exact WM1| | exact EKX].
        intros a Ha. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.exit_kit_cells_imgP a Ha) as (I1 & _).
        cbn. split; [| exact I]. clear - I1 AL CE ALO. lia. }
      exact BUD. }
    idtac "PRE1 DONE".
     
    eapply DslMonad.implMD_bind.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.implM_tall_and; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.implM_tall_and|].
      - rewrite <- (proj1 (op_indexS raw RB)).
        exact (DCALL _ KLT F _ st (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 (Z_to_bv 64 PDSL_STATICS) y12 (Z_to_bv 64 59) x14 x15 x16 x17
                 (Z_to_bv 64 (ac_sp F + S_VH_END)) (Z_to_bv 64 1) (Z_to_bv 64 (Z.of_N (Z.to_N raw mod dtD_ops TGT)%N)) (Z_to_bv 64 16)
                 (Z_to_bv 64 S_FNV_PRIME) (Z_to_bv 64 255) (Z_to_bv 64 S_FNV_BASIS) x25 x26 (Z_to_bv 64 (ac_sp F + S_VH_OFF))
                 x28 x29 x30 x31 FR fc m1 PRE1 (gz_room_of_minvS F d st m c HMC) (SysOkD.sys_ok_absent _ HSO)).
      - exact (DKEEP _ KLT _ st DINV ROOM (dpre_of_minvS F _ st m1 _ HMC1 DINV)).
      - exact (SKEEP _ KLT _ st (conj (conj DINV (conj ROOM (dpre_of_minvS F _ st m1 _ HMC1 DINV))) HSO)). }
    intros rcv d4 s' ms' [[HQ DI4] SO4]. cbn [fst snd] in DI4, SO4. cbv beta iota in HQ.
    destruct HQ as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & fr
                    & EMS & FRM' & RC & (c4 & HMC4) & FR336 & PR' & AF & BP).
    subst ms'.
     
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.accountD_eq. apply DslMonad.implMD_modify.
    rewrite EOP.
    pose proof HMC4 as (LA4 & LBL4 & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                        & MEMI4 & ST4 & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 ltac:(apply in_or_app; left; exact INB)) as (R1' & R2' & R3' & R4' & R5').
    pose proof (arena_head_range s' _ m' _ _ _ CH4 HP4 ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR4.
    pose proof AF as [AF1 AF2 AF3 AF4 AF5 AF6 AF7 AF8 AF9 AF10 AF11 AF12 AF13 AF14 AF15 AF16 AF17 AF18 AF19 AFrest].
    idtac "AF OPEN".
    assert (WFC4 : vmc_wf c4).
    { pose proof (vw_prog_len _ WF4) as P1. pose proof (vw_cfg_len _ WF4) as P2. pose proof (@ATOP_hi rc) as AH.
      apply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d4 c4 REL4 WF4).
      - clear - IB1 IB2 IB3 R1 R3 R4 AH. unfold zlength in *. lia.
      - clear - IB1 IB2 IB3 R1 R3 R4 AH. unfold zlength in *. lia.
      - clear - P1. lia.
      - clear - P2. lia.
      - exact HR4.
      - exact (proj1 (VAT_lengths _ _ _ V4)). }
    idtac "WFC4".
    pose proof REL4 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & Grest).
    pose proof (vw_n_ok _ WF4) as W1. pose proof (vw_n_liberr _ WF4) as W2. pose proof (vw_n_skip _ WF4) as W3.
    pose proof (vw_budget _ WF4) as W4. pose proof (vw_step_max _ WF4) as W5.
    assert (OPB : 0 <= raw mod 59 < 59) by (apply Z.mod_pos_bound; lia).
    eapply (tr_ACS _ (ac_sp F) rcv (raw mod 59) c4 m' FR' fc' (Z_to_bv 64 S_DRET) (wz (ac_gp F)) (wz RATP) t0' t1' t2' x8
              a1' a2' a3' a4' a5' a6' a7' x25 x26 t3' t4' t5' t6');
      [clear - AL CE ALO; lia| unfold S_TR_FRAME; clear - AAB AB47; lia| exact RC| exact OPB| exact V4| exact WFC4
      | rewrite G13; clear - W1 W4 W5; lia| rewrite G14; clear - W2 W4 W5; lia| rewrite G15; clear - W3 W4 W5; lia| exact MEMI4| ].
    idtac "ACS APPLIED".
    intros m2 y10 y11 V2 MU2 WM2 MI2.
    apply evt_done.
    exists (Z_to_bv 64 S_DRET), t0', t1', t2', x8, y10, y11, a2', a3', a4', a5', a6', a7', (Z_to_bv 64 (raw mod 59)), x25, x26,
      t3', t4', t5', t6', FR', fc', m2.
    cbn [snd].
    split; [reflexivity|].
    split; [exact FRM'|].
    split.
    {  
      assert (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F))
        by (eapply stk_transport_disjoint; [exact ST4| exact MU2| exact WM2| cbn; split; [clear - ALO; lia| split; [clear - ALO; lia| exact I]]]).
      exists (acct_vmcS (raw mod 59) rcv c4).
      eapply minv_acctS; [exact SA| exact HMC4| exact RC| exact DI4| | | | exact MU2| exact WM2| | exact MI2| exact ST2| exact V2].
      - rewrite AF10, AF8. exact NOK.
      - rewrite AF11, AF8. exact NLE.
      - rewrite AF12, AF8. exact NSK.
      - constructor; [cbn; unfold S_V_OFF; clear - ALO; lia| constructor; [cbn; unfold S_V_OFF; clear - ALO; lia| constructor]]. }
     
    assert (SPR1 : sprivS F s sv m1).
    { refine (sprivS_frame F s sv m m1 _ SPR MU1 WM1 _ _); unfold S_V_OFF, S_SAVES_OFF, S_TR_FRAME; cbn; (split; [clear; lia| exact I]). }
    assert (SPR2 : sprivS F s sv m').
    { refine (sprivS_presS F (fun a => winVS F a \/ winDFS F a) s sv m1 m' SPR1 PR' _ _ _);
        [| clear - AL CE ALO; lia| unfold S_TR_FRAME; clear - AAB AB47; lia].
      intros a [Ha|Ha]; [left; left; exact Ha| right; unfold winDFS, winTRS in *; clear - Ha; lia]. }
    split.
    { refine (sprivS_frame F s sv m' m2 _ SPR2 MU2 WM2 _ _); unfold S_V_OFF, S_SAVES_OFF, S_TR_FRAME; cbn;
        (split; [clear; lia| split; [clear; lia| exact I]]). }
    split.
    {  
      eapply presS_trans; [| eapply presS_trans].
      - eapply (presS_of_munch F st (LA ++ LBL)); [exact HP| exact CE| exact MU1| exact WM1|].
        constructor; [cbn; unfold S_TR_FRAME; clear - ALO; lia| constructor].
      - eapply presS_mono; [| exact PR']. intros a [Ha|Ha].
        + left. unfold winVS, winFS, S_V_OFF, S_TR_FRAME in *. clear - Ha. lia.
        + right. unfold winDFS, winTRS in *. clear - Ha. lia.
      - eapply (presS_of_munch F s' (LA4 ++ LBL4)); [exact HP4| exact CE| exact MU2| exact WM2|].
        constructor; [cbn; unfold S_TR_FRAME; clear - ALO; lia| constructor; [cbn; unfold S_TR_FRAME; clear - ALO; lia| constructor]]. }
    split.
    { exists rcv, d4. split; [exact RC|]. split; [exact DI4|]. split; [exact AF| reflexivity]. }
    split.
    { pose proof (account_keepS (raw mod 59) rcv d4 RC) as (K1 & K2 & _). destruct BP as [BP1 BP2]. unfold bud_post. rewrite K2.
      split; [eapply dbud_eqh; [exact BP1| exact K1]| eapply dblk_eqh; [exact BP2| exact K1]]. }
    {  
      pose proof (account_keepS (raw mod 59) rcv d4 RC) as (_ & _ & K3 & _). rewrite K3. exact SO4. }
  Qed.
End FLProofS.
