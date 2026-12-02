(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep VmCells DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec BudDef BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure BudLift.
From stdpp Require base.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvLift.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzInHeapS SysCellsP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres PA_fr_lib P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DispatchSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S04_FL_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpInv ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S04_FL.    

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section FLProofSU.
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
  #[local] Abbreviation MINV := (MemInvSU librep hp).

   
  Hypothesis LRF : LR_FRAME_lawSU librep.
  Hypothesis LRV : LR_VM_lawSU librep.
   
  Hypothesis DCALL : forall k, (k < 59)%N -> DispatchSU.dsl_step_call_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp k.
   
  Hypothesis DKEEP : forall k, (k < 59)%N -> DinvLift.dinv_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd k.
  

  Hypothesis SKEEP : forall k, (k < 59)%N -> SysOkD.keeps_sysok (fun d : DS => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ SysOkD.sys_ok (DslZlibS.zt_sys (d_t d))) (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) k).
   
  Hypothesis LRB : LR_BLKS_lawSU librep.
  Hypothesis LRK : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis GZOK : forall m L p g, GzStateP.gz_handle_inv psegsUS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    List.NoDup (GzStateS.gz_blks g) -> GzCloseRunS.gzclose_ok g.
  Hypothesis GZWQ : forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_handle_inv psegsUS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g.
  Hypothesis GZUI : forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_handle_inv psegsUS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI g.
  Hypothesis GZWB : forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_handle_inv psegsUS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB g.

   
  Lemma dpre_of_minvSU : forall F (d : DS) st m c, MemInvSUc librep hp F d st m c -> dinv d -> DinvLift.DPRE d.
  Proof using LRB LRK GZOK GZWQ GZUI GZWB.
    intros F d st m c HMC DI.
    pose proof HMC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SYS & _).
    destruct (LRB _ _ _ _ _ LR) as [PERM LBLR].
    apply DinvLift.DPRE_intro; [exact PERM| | exact (SysCellsP.sys_cells_wf _ _ _ _ SYS)| | |].
    2: { intros i g Hg HR.
      assert (Hi : (i < 16)%N).
      { destruct (N.lt_ge_cases i 16) as [H|H]; [exact H|]. exfalso.
        rewrite KitFacts.nthN_nth, nth_overflow in Hg by (rewrite (vw_h_len _ WF); lia). discriminate. }
      exact (GZWQ _ _ _ _ (proj1 (proj2 (LRK _ _ _ _ _ LR)) i g Hi Hg) HR). }
    2: { intros i g Hg HR.
      assert (Hi : (i < 16)%N).
      { destruct (N.lt_ge_cases i 16) as [H|H]; [exact H|]. exfalso.
        rewrite KitFacts.nthN_nth, nth_overflow in Hg by (rewrite (vw_h_len _ WF); lia). discriminate. }
      exact (GZUI _ _ _ _ (proj1 (proj2 (LRK _ _ _ _ _ LR)) i g Hi Hg) HR). }
    2: { intros i g Hg HR.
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
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite !map_app in ND.
      destruct (GzInHeapS.nodup_app_split _ _ _ ND) as [_ ND2]. destruct (GzInHeapS.nodup_app_split _ _ _ ND2) as [_ ND3]. exact ND3. }
    pose proof (GzInHeapS.gz_in_heap_slotS d [] LBL i g Hg (proj2 (di_ids _ DI)) PERM LBLR NDL) as (ND & _).
    exact (proj1 (stdpp.base.NoDup_ListNoDup _) ND).
  Qed.

   
  Lemma op_indexSU : forall raw, 0 <= raw < 256 ->
    Z.of_N (Z.to_N raw mod dtD_ops TGT)%N = raw mod 59 /\ (Z.to_N raw mod dtD_ops TGT < 59)%N.
  Proof using Type.
    intros raw RB. cbn [dtD_ops zlib_targetSP zlib_targetS zlib_targetS_e]. split.
    - rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
    - apply N.mod_lt. discriminate.
  Qed.

   
  Lemma account_keepSU : forall opn r (d : DS), 0 <= r <= 2 ->
    d_h (SpinePure.account_fun opn r d) = d_h d /\ d_steps (SpinePure.account_fun opn r d) = d_steps d
    /\ d_t (SpinePure.account_fun opn r d) = d_t d /\ d_blocks (SpinePure.account_fun opn r d) = d_blocks d
    /\ d_arena (SpinePure.account_fun opn r d) = d_arena d /\ d_prog (SpinePure.account_fun opn r d) = d_prog d
    /\ d_cfg (SpinePure.account_fun opn r d) = d_cfg d /\ d_sched32 (SpinePure.account_fun opn r d) = d_sched32 d
    /\ d_alloc_n (SpinePure.account_fun opn r d) = d_alloc_n d.
  Proof using Type.
    intros opn r d Hr. assert (Hc : r = 0 \/ r = 1 \/ r = 2) by lia.
    destruct Hc as [ E | [ E | E ] ]; subst r; destruct d; repeat split; reflexivity.
  Qed.

  

  Lemma minvc_reframe_stepsSU : forall F (d d' : DS) st m m' W (c c' : vmc) LA LBL,
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> librep m d (pws c) LA LBL ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> stdout_ptr_cells m -> prelro_cells0 m ->
    TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m ->
    rauxv_ok m (ac_ab F) ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) /\ astr_okSU m ->
    suactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
    munch W m m' -> wmono psegsUS m m' -> wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) -> mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d' = d_steps d + 1 ->
    MemInvSUc librep hp F d' st m' c'.
  Proof using LRF LRV.
    intros F d d' st m m' W c c' LA LBL V REL WF CH SCR HP CB LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX G23
           AOK PEND CEND ABO MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME in *.
    exists LA, LBL.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact ET| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split; [exact CB|].
    split. { unfold pws. rewrite EHV. apply (LRV m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (LRF m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { rewrite ET. unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split. { rewrite ET. eapply sys_cells_frame; [exact SYS| exact MU| exact WM| exact WB| lia]. }
    split; [eapply sbufs_cellsSU_frame; [exact SB| exact MU| exact WM| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    split. { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia. }
     
    destruct G23 as [G23 ASTRm].
    split.
    { rewrite EH, EST. intros i g Hi Hg. destruct (G23 i g Hi Hg) as [GL GS].
      split; [exact GL|]. unfold GzBoundS.GZ_STEP in *. lia. }
    destruct ASTRm as (saK & CK & AOKK). exists saK. split; [| exact AOKK].
    eapply rw_cells_transport; [exact CK| exact MU| exact WM| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_disjoint; [exact WB|]].
    replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity). unfold SU_SC_ASTR. cbn. lia.
  Qed.

   
  Lemma minvc_stepsSU : forall F (d d' : DS) st m m' W (c c' : vmc),
    suactx_ok F -> MemInvSUc librep hp F d st m c ->
    munch W m m' -> wmono psegsUS m m' -> wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) -> mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d' = d_steps d + 1 ->
    MemInvSUc librep hp F d' st m' c'.
  Proof using LRF LRV.
    intros F d d' st m m' W c c' AOK MC MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
    destruct MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23).
    eapply (minvc_reframe_stepsSU F d d' st m m' W c c' LA LBL);
      try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact CB| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                | exact ERR| exact UP| exact UR| exact SYS| exact SB| exact AUX| exact AOK| exact MU| exact WM| exact WB| exact MI'| exact ST'| exact V'| exact REL'| exact WF'
                | exact EAR| exact EHV| exact EA| exact EH| exact ET| exact EB| exact EP| exact EC| exact ES| exact EN| exact G23| exact EST].
    - unfold zlength in *. lia.
    - eapply arena_chain_blocks_of. exact CH.
  Qed.

   
  Lemma minv_acctSU : forall F (d4 : DS) st m m' (c4 : vmc) W opn rcv,
    suactx_ok F -> MemInvSUc librep hp F d4 st m c4 -> 0 <= rcv <= 2 -> dinv d4 ->
    d_n_ok d4 < d_budget d4 -> d_n_liberr d4 < d_budget d4 -> d_n_skip d4 < d_budget d4 ->
    munch W m m' -> wmono psegsUS m m' -> wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) -> mem_inv psegsUS m' ->
    stk psegsUS m' (ac_lo F) (ac_sp F) -> VAT psegsUS m' (ac_sp F + SU_V_OFF) (acct_vmcSU opn rcv c4) ->
    MemInvSUc librep hp F (SpinePure.account_fun opn rcv d4) st m' (acct_vmcSU opn rcv c4).
  Proof using LRF LRV.
    intros F d4 st m m' c4 W opn rcv SA HMC RC DI B1 B2 B3 MU WM WB MI ST V'.
    pose proof HMC as (LA & LBL & V & REL & _).
    pose proof (account_keepSU opn rcv d4 RC) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9).
    pose proof (di_wf _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.dinv_account d4 opn rcv DI B1 B2 B3)) as WF'.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LRF LRV F d4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.account_fun opn rcv d4) st m m' W c4 (acct_vmcSU opn rcv c4)
              SA HMC MU WM WB MI ST V' _ WF' eq_refl eq_refl K5 K1 K3 K4 K6 K7 K8 K9
              ltac:(first [exact K2| exact (Z.eq_le_incl _ _ (eq_sym K2))])).
    assert (Hc : rcv = 0 \/ rcv = 1 \/ rcv = 2) by lia.
    destruct Hc as [ E | [ E | E ] ]; subst rcv;
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.account_fun, norm_rc, DSL_OK, DSL_LIBERR, DSL_SKIP, acct_vmcSU; cbn [Z.eqb orb Pos.eqb]; vm_rel_from REL.
  Qed.

  Lemma frag_FLx_proofSU : frag_FLx_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LRF LRV DCALL DKEEP SKEEP LRB LRK GZOK GZWQ GZUI GZWB.
    unfold frag_FLx_stmtSU.
    intros F K d st m s sv rep raw x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc
      SP MI SPR DC RB RNE SB NOK NLE NSK NB DINV ROOM FRM EKX BUD HSO.
    destruct MI as (c & HMC).
    pose proof HMC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                       & SYS & SB0 & MEMI & ST & AUX & G23).
     
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm] | _ => idtac end.
    pose proof (proj1 SP) as SA.
    pose proof SA as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in CE, ALO, AAB.
    pose proof (vw_steps _ WF) as VS. pose proof (vw_budget _ WF) as VB. pose proof (vw_step_max _ WF) as VSM.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia. exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & Erest).
    destruct (op_indexSU raw RB) as [EOP KLT].
     
    apply implMD_modify_bind. cbv zeta.
     
    apply implM_prefix'.
    unfold lregsSU.
    eapply (tr_DCSU _ (ac_sp F) rep raw c m FR fc x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31);
      [clear - AL CE ALO; lia| unfold SU_TR_FRAME; clear - AAB AB47; lia| exact RB| exact V| exact WFC| idtac| exact MEMI| ].
    { rewrite E12. clear - SB VB VSM. lia. }
    intros m1 y12 V1 MU1 WM1 MI1.
    apply evt_done.
     
    assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; split; [lia| exact I]]).
    assert (HMC1 : MemInvSUc librep hp F (sd_steps d (d_steps d + 1)) st m1 (inc_stepsSU c)).
    { refine (minvc_stepsSU F d (sd_steps d (d_steps d + 1)) st m m1 [(ac_sp F + 512, ac_sp F + 520)] c (inc_stepsSU c) SA HMC MU1 WM1 _ MI1 ST1 V1 _ _
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      - constructor; [cbn; unfold SU_V_OFF; lia| constructor].
      - unfold inc_stepsSU. vm_rel_from REL.
      - destruct WF; constructor; dvcbn; try assumption; try lia. }
     
    assert (PRE1 : DispatchSU.dsl_call_preSU librep hp F (Z.to_N raw mod dtD_ops TGT)%N (sd_steps d (d_steps d + 1)) st (wz (ac_gp F)) (wz RATP) fc m1).
    { split; [exact KLT|]. split; [exact SA|]. split; [exists (inc_stepsSU c); exact HMC1|].
      split; [exact DINV|]. split; [exact ROOM|]. split; [exact NB|].
      split.
      { destruct (stk_carve psegsUS m1 (ac_lo F) (ac_sp F) 352 ST1 ltac:(lia)) as [_ (junk & J)].
        exists junk. replace (ac_sp F - SU_DS_FRAME) with (ac_sp F - Z.of_nat 352) by (unfold SU_DS_FRAME; lia). exact J. }
      split; [reflexivity|]. split; [reflexivity|]. split; [exact FRM|].
      split.
      { eapply ExitKitUS.exit_kitSU_munch; [exact MU1| exact WM1| | exact EKX].
        intros a Ha. pose proof (ExitKitUS.exit_kit_cells_imgSU a Ha) as (I1 & _).
        cbn. split; [| exact I]. clear - I1 AL CE ALO. lia. }
      exact BUD. }
                                                                                                                            
    assert (GZR1 : gz_roomSU (sd_steps d (d_steps d + 1))).
    { unfold gz_roomSU. dvcbn. split; [lia|].
      intros i g Hi Hg. replace (d_steps d + 1 - 1) with (d_steps d) by lia. exact (G23 i g Hi Hg). }
    

    pose proof (dpre_of_minvSU F _ st m1 _ HMC1 DINV) as DP1.
    assert (HSO1 : SysOkD.sys_ok (DslZlibS.zt_sys (d_t (sd_steps d (d_steps d + 1))))) by exact HSO.
    eapply DslMonad.implMD_bind.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.implM_tall_and.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.implM_tall_and.
        + rewrite <- (proj1 (op_indexSU raw RB)).
          exact (DCALL _ KLT F _ st (wz (ac_gp F)) (wz RATP) x5 x6 x7 (Z_to_bv 64 (ac_sp F + SU_VH_END)) (Z_to_bv 64 (ac_sp F + SU_VH_OFF))
                   y12 (Z_to_bv 64 59) x14 x15 x16 x17
                   (Z_to_bv 64 SU_FNV_BASIS) (Z_to_bv 64 255) (Z_to_bv 64 (Z.of_N (Z.to_N raw mod dtD_ops TGT)%N)) (Z_to_bv 64 16)
                   (Z_to_bv 64 SU_FNV_PRIME) (Z_to_bv 64 1) (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 rep) x27
                   x28 x29 x30 x31 FR fc m1 PRE1 GZR1 (SysOkD.sys_ok_absent _ HSO1)).
        + exact (DKEEP _ KLT _ st DINV ROOM DP1).
      - exact (SKEEP _ KLT _ st (conj (conj DINV (conj ROOM DP1)) HSO1)). }
    intros rcv d4 s' ms' [[HQ DI4] SO4]. cbn [fst snd] in DI4, SO4. cbv beta iota in HQ.
    destruct HQ as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & fr
                    & EMS & FRM' & RC & (c4 & HMC4) & FR352 & PR' & AF & BP).
    subst ms'.
     
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.accountD_eq. apply DslMonad.implMD_modify.
    rewrite EOP.
    pose proof HMC4 as (LA4 & LBL4 & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                        & MEMI4 & ST4 & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 ltac:(apply in_or_app; left; exact INB)) as (R1' & R2' & R3' & R4' & R5').
    pose proof (arena_head_range s' _ m' _ _ _ CH4 HP4 ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR4.
    pose proof AF as [AF1 AF2 AF3 AF4 AF5 AF6 AF7 AF8 AF9 AF10 AF11 AF12 AF13 AF14 AF15 AF16 AF17 AF18 AF19 AFrest].
    assert (WFC4 : vmc_wf c4).
    { pose proof (vw_prog_len _ WF4) as P1. pose proof (vw_cfg_len _ WF4) as P2. pose proof (@ATOP_hi rc) as AH.
      apply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d4 c4 REL4 WF4).
      - clear - IB1 IB2 IB3 R1 R3 R4 AH. unfold zlength in *. lia.
      - clear - IB1 IB2 IB3 R1 R3 R4 AH. unfold zlength in *. lia.
      - clear - P1. lia.
      - clear - P2. lia.
      - exact HR4.
      - exact (proj1 (VAT_lengths _ _ _ V4)). }
    pose proof REL4 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & Grest).
    pose proof (vw_n_ok _ WF4) as W1. pose proof (vw_n_liberr _ WF4) as W2. pose proof (vw_n_skip _ WF4) as W3.
    pose proof (vw_budget _ WF4) as W4. pose proof (vw_step_max _ WF4) as W5.
    assert (OPB : 0 <= raw mod 59 < 59) by (apply Z.mod_pos_bound; lia).
    eapply (tr_ACSU _ (ac_sp F) rep rcv (raw mod 59) c4 m' FR' fc' (Z_to_bv 64 SU_DRET) (wz (ac_gp F)) (wz RATP) t0' t1' t2'
              a1' a2' a3' a4' a5' a6' a7' x25 x27 t3' t4' t5' t6');
      [clear - AL CE ALO; lia| unfold SU_TR_FRAME; clear - AAB AB47; lia| exact RC| exact OPB| exact V4| exact WFC4
      | rewrite G13; clear - W1 W4 W5; lia| rewrite G14; clear - W2 W4 W5; lia| rewrite G15; clear - W3 W4 W5; lia| exact MEMI4| ].
    intros m2 y10 y11 V2 MU2 WM2 MI2.
    apply evt_done.
    exists (Z_to_bv 64 SU_DRET), t0', t1', t2', y10, y11, a2', a3', a4', a5', a6', a7', (Z_to_bv 64 (raw mod 59)), x25, x27,
      t3', t4', t5', t6', FR', fc', m2.
    cbn [snd].
    split; [reflexivity|].
    split; [exact FRM'|].
    split.
    {  
      assert (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F))
        by (eapply stk_transport_disjoint; [exact ST4| exact MU2| exact WM2| cbn; split; [clear - ALO; lia| split; [clear - ALO; lia| exact I]]]).
      exists (acct_vmcSU (raw mod 59) rcv c4).
      eapply minv_acctSU; [exact SA| exact HMC4| exact RC| exact DI4| | | | exact MU2| exact WM2| | exact MI2| exact ST2| exact V2].
      - rewrite AF10, AF8. exact NOK.
      - rewrite AF11, AF8. exact NLE.
      - rewrite AF12, AF8. exact NSK.
      - constructor; [cbn; unfold SU_V_OFF; clear - ALO; lia| constructor; [cbn; unfold SU_V_OFF; clear - ALO; lia| constructor]]. }
     
    assert (SPR1 : sprivSU F s sv m1).
    { refine (sprivSU_frame F s sv m m1 _ SPR MU1 WM1 _ _); unfold SU_V_OFF, SU_SAVES_OFF, SU_TR_FRAME; cbn; (split; [clear; lia| exact I]). }
    assert (SPR2 : sprivSU F s sv m').
    { refine (sprivSU_presSU F (fun a => winVSU F a \/ DispatchSU.winDFSU F a) s sv m1 m' SPR1 PR' _ _ _);
        [| clear - AL CE ALO; lia| unfold SU_TR_FRAME; clear - AAB AB47; lia].
      intros a [Ha|Ha]; [left; left; exact Ha| right; unfold DispatchSU.winDFSU, winTRSU in *; clear - Ha; lia]. }
    split.
    { refine (sprivSU_frame F s sv m' m2 _ SPR2 MU2 WM2 _ _); unfold SU_V_OFF, SU_SAVES_OFF, SU_TR_FRAME; cbn;
        (split; [clear; lia| split; [clear; lia| exact I]]). }
    split.
    {  
      eapply presSU_trans; [| eapply presSU_trans].
      - eapply (presSU_of_munch F st (LA ++ LBL)); [exact HP| exact CE| exact MU1| exact WM1|].
        constructor; [cbn; unfold SU_TR_FRAME; clear - ALO; lia| constructor].
      - eapply presSU_mono; [| exact PR']. intros a [Ha|Ha].
        + left. unfold winVSU, winFSU, SU_V_OFF, SU_TR_FRAME in *. clear - Ha. lia.
        + right. unfold DispatchSU.winDFSU, winTRSU in *. clear - Ha. lia.
      - eapply (presSU_of_munch F s' (LA4 ++ LBL4)); [exact HP4| exact CE| exact MU2| exact WM2|].
        constructor; [cbn; unfold SU_TR_FRAME; clear - ALO; lia| constructor; [cbn; unfold SU_TR_FRAME; clear - ALO; lia| constructor]]. }
    split.
    { exists rcv, d4. split; [exact RC|]. split; [exact DI4|]. split; [exact AF| reflexivity]. }
    pose proof (account_keepSU (raw mod 59) rcv d4 RC) as (K1 & K2 & K3 & _).
    split.
    { destruct BP as [BP1 BP2]. unfold bud_post. rewrite K2.
      split; [eapply dbud_eqh; [exact BP1| exact K1]| eapply dblk_eqh; [exact BP2| exact K1]]. }
     
    rewrite K3. exact SO4.
  Qed.
End FLProofSU.
