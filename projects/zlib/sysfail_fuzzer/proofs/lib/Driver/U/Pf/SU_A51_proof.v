(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzInHeapS ZliftSExitP ZliftSRefileP SysCellsP GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap ZHooksS GzReadM GzqS GzqLeaf GzRunFacts GzRunNoWf GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzHandleSU GzSeekSUK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU GzArmCallSUf GzRefileMachSU HStoreKitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzSeekM GzSeekRun GzResetOI GzEAKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGz4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A51_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A51_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU note_siteGSU towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A51.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma S51_ENTRY_arm : SU_ARM_ENTRY 51 = S51_ENTRY.
Proof. vm_compute. reflexivity. Qed.

Lemma dinv_sd_pc51 : forall (d : DS) x, dinv d -> vm_wf (sd_pc d x) -> dinv (sd_pc d x).
Proof. intros d x [W L A H B I] W'. destruct d. constructor; cbn in *; assumption. Qed.

Lemma arm_room_sd_pc51 : forall (d : DS) x, arm_room d -> x <= d_fe d -> arm_room (sd_pc d x).
Proof. intros d x R X. destruct d. unfold arm_room in *. cbn in *. lia. Qed.

 
Lemma mf_zexit51 : forall (d d' : DS) hs k, ZliftSExitP.zexit_shape d d' ->
  d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k -> d_pc d <= d_fe d -> 0 <= k -> mf k d (sd_h d' hs).
Proof.
  intros d d' hs k E A P K. rewrite E. destruct d. cbn in *.
  constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).
Qed.

Lemma sd_pc_fields51 : forall (d : DS) x, d_h (sd_pc d x) = d_h d /\ d_t (sd_pc d x) = d_t d
  /\ d_blocks (sd_pc d x) = d_blocks d /\ d_arena (sd_pc d x) = d_arena d /\ d_alloc_n (sd_pc d x) = d_alloc_n d
  /\ d_steps (sd_pc d x) = d_steps d /\ d_out_bytes (sd_pc d x) = d_out_bytes d /\ d_fe (sd_pc d x) = d_fe d.
Proof. intros d x. destruct d. repeat split. Qed.

Lemma ret_word_even51 : bv_unsigned (Z_to_bv 64 S51_RET_GZRW) mod 2 = 0.
Proof. vm_compute. reflexivity. Qed.

 
Local Ltac bindT51 := apply (GzEAKeep.gz_res_bind (fun _ => True)); [apply GzEAKeep.gz_res_T| intros ? _].

Lemma gzrewind_res51 : forall g, GzEAKeep.gz_res
  (fun p : Z * GzStateS.gzst => (fst p = -1 /\ snd p = g)
     \/ (fst p = 0 /\ snd p = GzStateS.gz_reset_m g /\ GzStateS.gz_mode g = GzStateS.GZ_READ))
  (fun hk => GzSeekM.gzrewind_m hk g).
Proof.
  intros g. unfold GzSeekM.gzrewind_m.
  destruct (GzSeekM.gzrewind_ok g) eqn:OK; cbv beta iota;
    [| apply GzEAKeep.gz_res_ret; left; split; reflexivity].
  bindT51. lazymatch goal with |- context [if ?c then _ else _] => destruct c end; cbv beta iota;
    [apply GzEAKeep.gz_res_ret; left; split; reflexivity|].
  bindT51. apply GzEAKeep.gz_res_ret. right. split; [reflexivity|]. split; [reflexivity|].
  unfold GzSeekM.gzrewind_ok in OK. apply andb_prop in OK as [M _]. apply Z.eqb_eq in M. exact M.
Qed.

 
Lemma gz_runU_reset51 : forall s g, 0 <= s -> GzBoundS.gz_runU s (GzStateS.gz_reset_m g).
Proof.
  intros s g S. unfold GzBoundS.gz_runU, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_STEP.
  cbn [GzStateS.gz_reset_m GzStateS.gz_pos GzStateS.gz_skip GzStateS.gz_have]. lia.
Qed.

Section SU51.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
   
  Variable GZREWIND_STACK_SU : Z.

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis GZRW_LE : 0 <= GZREWIND_STACK_SU <= ARM_STACK_SU.
  Hypothesis Z51S : zstepS 51%N = ArmsGz4951S.op_gz_rewind raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK51S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 51%N.
  Hypothesis BKK51S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 51%N.
  Hypothesis HGET0 : hget0_siteSU.hget0_siteSU_stmt.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis GZREW_K : @GzSeekSUK.gzrewind_spec_sUK_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU AddrUS.f_gzrewind
      GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU
      GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
      GZREWIND_STACK_SU.

  Theorem su51_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 51%N.
  Proof using GZREW_K GZRW_LE HGET0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV NOTE Z51S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (SPA : ATOP <= ac_sp F - SU_DS_FRAME) by (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia).
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((51 =? 27)%N) with false. change ((28 <=? 51)%N) with true. cbv iota.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia))))    
          | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z51S. unfold ArmsGz4951S.op_gz_rewind.
    rewrite S51_ENTRY_arm.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss51_s0. apply evt_done.
    eapply implMD_bind.
    { unfold wz.
      eapply (HGET0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ (ac_sp F - SU_DS_FRAME));
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SU51_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2.
    assert (PCB : d_pc d <= (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) <= d_fe d).
    { pose proof MC as (LA0 & LBL0 & _ & _ & WF0 & _). pose proof (vw_cur _ WF0) as CUR. clear - CUR.
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    pose proof (sd_pc_fields51 d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d))
      as (DH2 & DT2 & DB2 & DA2 & DN2 & DS2 & DO2 & DFE2).
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    set (d2 := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    set (c2 := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    assert (MF2 : mf 0 d d2) by (apply SU_A37_proof.mf_sd_pc; exact PCB).
    rewrite (ret_pc_even S51_RET_HGET) by (unfold S51_RET_HGET; cbn; lia).
     
    assert (SV2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (SU_A37_proof.cells_size_map_C8L sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2| rewrite CS; cbn [disjoint_from];
        unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF; lia]. }
    assert (LOC2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [exact LOC| exact MU2| exact WM2| cbn [cells_size csize disjoint_from];
        unfold SU_V_OFF, SU_DS_FRAME; lia]. }
    assert (PRA2 : presSU F (winArmSU F) m m2) by (eapply SU_A37_proof.presSU_monoG; [exact PR2| intros q X; left; exact X]).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. unfold wz in *.
    eapply (ss51_s1 _ (ac_sp F - SU_DS_FRAME) pv); [exact A0R | |].
    -  
      intros PZ. apply evt_done.
      destruct w as [[slot e]|].
      + exfalso. destruct FOUND as (_ & _ & _ & _ & _ & P0). unfold pv in PZ. lia.
      + cbv zeta iota. apply implMD_ret. apply evt_done.
        unfold arm_postSU.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
        split; [exists c2; exact MC2|].
        split; [exact SV2|]. split; [exact LOC2|]. split; [exact PRA2|].
        apply (mf_arm_frame 0 d d2 MF2). unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia.
    -  
      intros PNZ.
      destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
      assert (PVE : pv = nthN slot (pws c) 0) by reflexivity.
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0). rewrite <- PVE in HPA, P0.
      destruct (proj1 (MemInvSUc_NL librep hp F d2 st m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
      pose proof NL2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & BRK2 & AEF2 & SO2 & PAY2 & CFG2 & B12 & B22 & B32 & ERR2
                         & SOP2 & PRE2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZB2).
      lazymatch type of GZB2 with _ /\ _ => destruct GZB2 as [GZB2 ASTR2] | _ => idtac end.
      destruct (LR_KINDS m2 d2 (pws c2) LA2 LBL2 LR2) as (KE & KG & _).
      assert (EIN : In e (d_h d2)).
      { rewrite DH2, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF2) as HL. rewrite DH2 in HL. lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      assert (HPG2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite DH2, <- EE; exact HPG).
      pose proof (KG slot g SL HPG2) as GHI.
      change (pws c2) with (pws c) in GHI. rewrite <- PVE in GHI.
      pose proof GHI as (GRP & GRD & GWR).
      pose proof (HStoreKitSU.gzrep_cells37U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m2 _ pv g GRP)
        as (CM & CS & CW & CE & (ma & CMSG) & BIS & PP0 & P248 & GRG & GMODE).
      destruct BIS as (k0 & Hk0 & HA0 & Hn0).
      assert (K0L : In k0 LBL2) by exact (LibBlkMap.bmap_In _ _ _ _ Hk0).
      assert (K0F : In k0 (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; right; exact K0L).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 K0F) as (KR1 & KR2 & KR3 & KR4 & KR5).
      assert (PTR : 0 < pv /\ pv mod 8 = 0).
      { split; [lia|]. rewrite <- HA0. Z.div_mod_to_equations. lia. }
      assert (PVA : pv + 248 <= ATOP) by lia.
      pose proof (LR_BLKS m2 _ (pws c2) LA2 LBL2 LR2) as (PB2 & LBR2).
      assert (DI2 : dinv d2) by (apply dinv_sd_pc51; [exact DI | exact WF2]).
      pose proof (di_ids _ DI2) as [LT2 ND2].
      assert (AR2 : arm_room d2) by (apply arm_room_sd_pc51; [exact ROOM | exact (proj2 PCB)]).
      assert (NDL2 : List.NoDup (map blk_id LBL2)).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as ND. rewrite !map_app in ND.
        exact (HStoreKitSU.nodup_app_r37U _ _ (HStoreKitSU.nodup_app_r37U _ _ ND)). }
       
      assert (STB : 1 <= d_steps d <= 65536).
      { destruct GR as [G1 _]. pose proof (vw_steps _ WF2) as W1. pose proof (vw_budget _ WF2) as W2.
        pose proof (vw_step_max _ WF2) as W3. rewrite DS2 in W1. lia. }
      assert (RU2 : GzBoundS.gz_runU (d_steps d2) g) by exact (GZB2 slot g SL HPG2).
       
      apply evt_done.
      cbv iota. rewrite HPG. cbv iota zeta.
       
      pose proof (GzSeekRun.gzrewind_run_nowf ZHooksD.G0 g (GzStateS.gz_blks g) (Permutation_refl _)) as RUN.
      destruct (RUN (ZHooksS.gs0 d2)) as ([r g'] & gh' & es & E & _ & _ & _ & _ & TK & NT & _ & _ & _).
      cbv beta in E.
      pose proof (gzrewind_res51 g ZHooksD.G0 (ZHooksS.gs0 d2) (r, g') gh' E) as RES. cbn [fst snd] in RES.
      assert (MOD' : GzStateS.gz_mode g' = GzStateS.gz_mode g).
      { destruct RES as [(_ & ->)|(_ & -> & _)]; [reflexivity|]. cbn [GzStateS.gz_reset_m GzStateS.gz_mode]. reflexivity. }
      eapply implMD_bind.
      { refine (@ZliftSRefileP.zliftS_refile_nowf _ raw_malloc raw_free psegsUS _ ZHooksD.G0 _ snd GzSeekRun.gzseek_rel 0 0 d2
                  slot g st _ _ RUN _ HPG2 PB2 ND2 LT2 _ _ _).
        - intros ax kept PK0. exact PK0.
        - pose proof (vw_alloc_n _ WF2) as WA. lia.
        - destruct AR2 as (_ & AR22 & _). unfold ARM_TICKS_MAX in AR22. lia.
        - refine (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsUS _ ZHooksD.G0 _ d2 (r, g') gh' st _ _ E _).
           
          pose proof (LocalePresSU.LOCALE_OK_presSU F (winVSU F) m m2 PR2 (proj2 (proj2 XK))) as LOC2'.
          destruct (GzArmCallSU.gzarm_sp_roomU F GZREWIND_STACK_SU AOK GZRW_LE) as (DLO & SP16).
           
          lazymatch goal with
          | |- Monad.implM _ _ _ _ (MS (mkR ?w1 ?w2 ?w3 ?w4 ?w5 ?w6 ?w7 ?w8 ?w9 ?w10 ?w11 ?w12 ?w13 ?w14 ?w15 ?w16 ?w17 ?w18
                                          ?w19 ?w20 ?w21 ?w22 ?w23 ?w24 ?w25 ?w26 ?w27 ?w28 ?w29 ?w30 ?w31) _ _ _ _ _ _) =>
              refine (GZREW_K w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24
                        w25 w26 w27 w28 w29 w30 w31 FR fc m2 st d2 (ac_lb F ++ LA2) LBL2 pv g (ac_lo F) (ac_ab F) _)
          end.
          split.
          + split; [apply unsigned_lit; lia|].
            split; [lia|].
            split; [exact GRP|].
            split; [exact (GzInHeapS.gz_in_heap_slotS d2 [] LBL2 slot g HPG2 ND2 PB2 LBR2 NDL2)|].
            split; [intros RM; exact (proj1 (GRD RM))|].
            split; [exact GWR|].
            refine (GzArmCallSU.minv_gz_call_preU librep hp F d2 st m2 c2 LA2 LBL2 (GzArmCallSU.gzarm_spU F)
                      GZREWIND_STACK_SU GzSeekPS.GZSEEK_TICKS _ fc AOK NL2 LR2 LR_BLKS DI2 AR2 _ DLO _ SP16 _ _ FRM LOC2').
            * exact (proj1 GZRW_LE).
            * lia.
            * unfold GzSeekPS.GZSEEK_TICKS, ARM_TICKS_MAX. lia.
            * exact ret_word_even51.
          + unfold GzHandleSU.gz_ptrU. exact PTR. }
       
      intros rg d' s' ms' ((POST & FA & ZX & TKD & SO' & ZE) & RF).
      cbn [fst snd] in FA, ZX, TKD, RF, ZE. subst rg.
      unfold GzSeekSUK.gz_seek_postK in POST. cbv beta iota in POST |- *.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL'
                        & -> & GPOST & GR' & GIH' & GRH' & GWH' & _ & LK & DK).
      pose proof GPOST as ((MI' & STK' & AUX' & RH' & LRB' & RP' & SYSC' & ERRC' & SCH' & KEEP') & XP' & NDB' & IDS').
      assert (ALB : d_alloc_n d2 <= d_alloc_n d' <= d_alloc_n d2 + 0).
      { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        pose proof (vw_alloc_n _ WF2) as WA. destruct AR2 as (_ & AR22 & _). unfold ARM_TICKS_MAX in AR22.
        clear - WA AR22 NT.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (ALN : 0 <= d_alloc_n d' < 2^31).
      { pose proof (vw_alloc_n _ WF2) as WA. destruct AR2 as (_ & AR22 & _). unfold ARM_TICKS_MAX in AR22. lia. }
      assert (SPR : ac_lo F <= GzArmCallSU.gzarm_spU F <= GzArmCallSU.gzarm_spU F)
        by (unfold GzArmCallSU.gzarm_spU, ARM_STACK_SU, SU_DS_FRAME in *; lia).
      assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d2) LBL2) pv g a -> in_block LBL2 a).
      { intros a [Ha|(b & k & Hb & _ & Hk & Hr)].
        - exists k0. split; [exact K0L | clear - Ha HA0 Hn0; lia].
        - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk) | exact Hr]. }
      destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d2 d' st s' m2 m' c2 LA2 LBL2 LBL' _ (GzArmCallSU.gzarm_spU F) fc'
                  AOK SPR NL2 GPOST XIN ZX ALN SO') as (NL' & PRC & MAG & FRM' & NDB'' & IDS'').
       
      pose proof RF as (FB & nb & INCF & EB' & DH' & PERM' & NDB3 & FRESH).
      assert (NDL' : List.NoDup (map blk_id LBL')).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH') as ND. rewrite !map_app in ND.
        exact (HStoreKitSU.nodup_app_r37U _ _ ND). }
      destruct (ZliftSRefileP.refile_lbl d2 d' FB nb LBL2 LBL' EB' LBR2 LRB' ND2 NDB' NDL' LK) as (NL & EL' & LRNB).
      assert (BIS2 : GzStateP.blk_is (LibBlkMap.bmap (d_blocks d2) LBL2) (GzStateS.gz_self g) (nthN slot (pws c2) 0) 248)
        by (exists k0; split; [exact Hk0 | split; assumption]).
      destruct (GzRefileMachSU.refile_machU hp F d2 d' st s' m2 m' c2 LA2 LBL2 LBL' (GzArmCallSU.gzarm_spU F) fc' slot g g' 0
                  AOK SPR NL2 GPOST SL HPG2 BIS2 PB2 ND2 LBR2 RF) as (M2 & M3).
      set (HE4 := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |} : handle DslZlibS.zobj).
      set (HS4 := set_nthN slot (d_h d') HE4).
      set (d4 := sd_h d' HS4).
      assert (ET' : d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d2) (DslZlibS.zt_sys (d_t d')))
                                                   (DslZlibS.zt_errno (d_t d'))) by exact (f_equal d_t ZX).
      assert (EA' : d_arena d' = d_arena d2) by exact (f_equal d_arena ZX).
      assert (OB' : d_out_bytes d' = d_out_bytes d2) by exact (f_equal d_out_bytes ZX).
      assert (ES' : d_steps d' = d_steps d2) by exact (f_equal d_steps ZX).
      assert (PC4 : d_pc d4 <= d_fe d4).
      { change (d_pc d4 <= d_fe d4) with (d_pc d' <= d_fe d'). rewrite ZX. exact (proj1 AR2). }
      assert (EN : nthN slot (d_h d2) h_empty = e) by (rewrite DH2; symmetry; exact EE).
      assert (ZT4 : ZtInvU.ztinv d4).
      { eapply (SU_A37_proof.ztinv_refileU d2 d4 slot HE4 (DslZlibS.zt_sys (d_t d')) (DslZlibS.zt_errno (d_t d'))
                  (LR_ZTINV _ _ _ _ _ LR2)).
        - change (d_t d4) with (d_t d'). exact ET'.
        - change (d_h d4) with HS4. unfold HS4. rewrite DH'. reflexivity.
        - intros z ds H. unfold HE4 in H. discriminate H.
        - intros z st0 H. unfold HE4 in H. discriminate H.
        - intros g0 Hp. unfold HE4 in Hp. cbn [h_p] in Hp. injection Hp as Hg0. subst g0. unfold HE4. cbn [h_n].
          pose proof (LR_ZTINV _ _ _ _ _ LR2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
          destruct (ZSM e g EIN HPG) as [[MM NN]|[MM NN]]; [left | right]; (split; [rewrite MOD'; exact MM | exact NN]).
        -  
          refine (eq_ind_r GzRdErrno.erange (GzWrErrno.gzrewind_m_errno ZHooksD.G0 g (ZHooksS.gs0 d2) (r, g') gh' _ E) ZE).
          pose proof (LR_ZTINV _ _ _ _ _ LR2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ER2). exact ER2. }
      

      assert (GHI' : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
                       m' (LibBlkMap.bmap (d_blocks d4) LBL') (nthN slot (pws c2) 0) g').
      { change (d_blocks d4) with (d_blocks d'). change (nthN slot (pws c2) 0) with pv.
        split; [exact GR'|]. split; [| exact GWH'].
        intros MR'. assert (MR : GzStateS.gz_mode g = GzStateS.GZ_READ) by (rewrite <- MOD'; exact MR').
        pose proof (GRH' MR') as RHg'.
        destruct RES as [(_ & ->)|(_ & -> & _)].
        - exact (GRD MR).
        - pose proof (GRD MR) as (_ & WQg & UIg & WBg & _ & _ & _).
          split; [exact RHg'|].
          split; [exact (GzResetOI.gz_reset_m_WQ g WQg)|].
          split; [exact (GzResetOI.gz_reset_m_GzUI g UIg)|].
          split; [exact (GzResetOI.gz_reset_m_GzWB g WBg)|].
          split; [intros _; exact (GzResetOI.gz_reset_m_avail0 g)|].
          split; [exact (GzResetOI.gz_reset_m_sz0 g MR)|].
          exact (GzResetOI.gz_reset_m_eaR g). }
      assert (LR4 : librep m' d4 (pws c2) LA2 LBL').
      { refine (LR_REFILE_GZ m2 m' d2 d4 (pws c2) LA2 LBL2 LBL' slot g g' (DslZlibS.zt_sys (d_t d')) (DslZlibS.zt_errno (d_t d'))
                  FB nb NL LR2 SL HPG2 _ _ _ INCF _ EL' LRNB ND2 _ _ ZT4 GHI' M2 M3).
        - change (d_h d4) with HS4. unfold HS4, HE4. rewrite DH', EN. reflexivity.
        - change (d_t d4) with (d_t d'). exact ET'.
        - change (d_arena d4) with (d_arena d'). exact EA'.
        - change (d_blocks d4) with (d_blocks d'). exact EB'.
        - change (d_blocks d4) with (d_blocks d'). exact NDB'.
        - change (d_blocks d4) with (d_blocks d'). change (d_h d4) with HS4.
          unfold HS4, HE4. rewrite DH'. unfold ZliftSRefileP.gz_refile_h in PERM'. rewrite EN in PERM'. exact PERM'. }
       
      pose proof NL' as (V' & REL' & WF' & _ & _ & HP' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI' & ST'
                         & _ & GZB').
      lazymatch type of GZB' with _ /\ _ => destruct GZB' as [GZB' ASTRp] | _ => idtac end.
      assert (HSR' : hs_rel hp (d_h d') (mv_h c2)) by (clear - REL'; unfold vm_rel in REL'; tauto).
      assert (EN' : nthN slot (d_h d') h_empty = e) by (rewrite DH'; exact EN).
      assert (HSR4 : hs_rel hp HS4 (mv_h c2)).
      { unfold HS4. rewrite set_nthN_set_nth. apply (SU_A37_proof.hs_rel_set_nth38 hp _ _ _ HE4 h_empty HSR').
        intros [[k p] n] HRl. rewrite <- nthN_nth, EN' in HRl. unfold HE4. unfold h_rel in HRl |- *. cbn in HRl |- *.
        destruct HRl as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ'.
        split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ' Hp; lia|]. split; [exact Hp | exact Hn]. }
      assert (WF4 : vm_wf d4).
      { apply SU_A37_proof.vm_wf_sd_h38;
          [exact WF' | unfold HS4; rewrite set_nthN_set_nth, SU_A37_proof.set_nth_length38; exact (vw_h_len _ WF') |].
        pose proof (vw_h _ WF') as FH'. unfold HS4. rewrite set_nthN_set_nth. apply Forall_forall. intros x Hx.
        destruct (SU_A37_proof.In_set_nth38 _ _ _ _ Hx) as [->|Hx'].
        - assert (EIN' : In e (d_h d')) by (rewrite DH'; exact EIN).
          pose proof (proj1 (Forall_forall _ _) FH' e EIN') as (W1 & W2). unfold HE4. cbn [h_kind h_n]. rewrite <- HK.
          split; [exact W1 | exact W2].
        - exact (proj1 (Forall_forall _ _) FH' x Hx'). }
      assert (RU' : GzBoundS.gz_runU (d_steps d') g').
      { rewrite ES'. destruct RES as [(_ & ->)|(_ & -> & _)]; [exact RU2|].
        apply gz_runU_reset51. rewrite DS2. lia. }
      assert (GZB4 : forall i g0, (i < 16)%N -> h_p (nthN i HS4 h_empty) = Some (ZO_gz g0) ->
                       GzBoundS.gz_runU (d_steps d') g0).
      { intros i g0 Hi Hg. unfold HS4 in Hg. rewrite nthN_nth, set_nthN_set_nth in Hg.
        destruct (N.eq_dec i slot) as [->|NEi].
        - rewrite nth_set_nth_same in Hg by (rewrite (vw_h_len _ WF'); clear - SL; lia).
          unfold HE4 in Hg. cbn in Hg. injection Hg as Hg0. subst g0. exact RU'.
        - rewrite nth_set_nth_other in Hg by (clear - NEi; lia).
          rewrite <- nthN_nth in Hg. exact (GZB' i g0 Hi Hg). }
      pose proof (HStoreKitSU.minvnl_hstore37U hp F d' HS4 s' m' m' c2 LA2 LBL' _ [] AOK NL' (munch_refl [] m')
                    (wmono_refl psegsUS m') MEMI' (Forall_nil _) (SU_A37_proof.vm_rel_sd_h38 _ _ _ _ _ _ REL' HSR4) WF4 GZB4)
        as NL4.
      assert (MC4 : MemInvSUc librep hp F d4 s' m' c2)
        by (apply (proj2 (MemInvSUc_NL librep hp F d4 s' m' c2)); exists LA2, LBL'; split; [exact NL4 | exact LR4]).
       
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      rewrite (ret_pc_even S51_RET_GZRW) by (unfold S51_RET_GZRW; cbn; lia).
      assert (LOC' : rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
      { eapply DrvAgree.rw_cells_magree; [exact MAG | exact LOC2 |]. intros a Ha. unfold GzArmCallSU.gzarm_spU. clear - Ha. lia. }
      destruct (SU_A37_proof.locals_C4 psegsUS m' _ loc LOC') as (lx & ly & lw & Llx & Lly & SPL').
      assert (CW' : rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + 128) [C4 lw]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m' _ _ 1 1 SPL') as X. cbn in X. exact X. }
      eapply (ss51_s2 _ (ac_sp F - SU_DS_FRAME) _ _ lw m'); [exact MI' | exact CW' |].
      intros m5 CW5 MU5 WM5 MI5.
      destruct (SU_A37_proof.gzrep_gzerror_cells psegsUS _ _ m' _ pv g' GR' ltac:(lia)) as (msg & GEC').
      pose proof (HStoreKitSU.gzrep_cells37U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m' _ pv g' GR')
        as (_ & _ & _ & _ & _ & _ & _ & _ & _ & GMODE').
      assert (MODE' : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g') = true).
      { unfold GzqLeaf.gz_mode_ok. destruct GMODE' as [-> | ->]; [reflexivity| apply orb_true_r]. }
      assert (PHI : pv + 248 <= ac_sp F - SU_DS_FRAME + 128) by (clear - PVA SPA; lia).
      assert (GEC5 : GzqLeaf.gzerror_cells psegsUS m5 pv (GzStateS.gz_mode g') (GzStateS.gz_err g') msg).
      { destruct GEC' as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
        split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
        split; [eapply (rw_cells_transport psegsUS); [exact C1| exact MU5| exact WM5| cbn [disjoint_from cells_size csize]; lia]|].
        split; [eapply (rw_cells_transport psegsUS); [exact C2| exact MU5| exact WM5| cbn [disjoint_from cells_size csize]; lia]|].
        eapply (rw_cells_transport psegsUS); [exact C3| exact MU5| exact WM5| cbn [disjoint_from cells_size csize]; lia]. }
       
      eapply (InspectUbsan.error _ pv (ac_sp F - SU_DS_FRAME + 128) (GzStateS.gz_mode g') (GzStateS.gz_err g') msg
                m5 _ _).
      { exact MI5. }
      { right. split; [exact GEC5| unfold GzHandleSU.gz_ptrU; exact PTR]. }
      { right. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
        split; [clear - SPA AL AR; unfold SU_DS_FRAME in *; lia|].
        split; [clear - ATR AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        split; [clear - A16; unfold SU_DS_FRAME; Z.div_mod_to_equations; lia|].
        split; [exists (Z_to_bv 64 0); exact CW5| right; clear - PHI; lia]. }
      { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE' in NS.
        rewrite (proj2 (Z.eqb_neq pv 0)) in NS by lia.
        rewrite (proj2 (Z.eqb_neq (ac_sp F - SU_DS_FRAME + 128) 0)) in NS
          by (clear - SPA AL; pose proof (@ATOP_range rc) as AR; unfold ATOP_MIN, ATOP_MAX in AR; lia).
        cbn in NS. discriminate NS. }
      intros m6 e11 e12 e13 STO CE6 MU6 WM6 MI6.
      rewrite (ret_pc_even S51_RET_GZERR) by (unfold S51_RET_GZERR; cbn; lia).
      pose proof GEC5 as (_ & _ & _ & ER5 & _). unfold GzStateS.gz_s32 in ER5.
       
      eapply (ss51_s3 _ (ac_sp F - SU_DS_FRAME) (GzStateS.gz_err g')); [exact ER5| exact MI6| exact CE6|].
      apply evt_done.
       
      unfold ZArmsGen.hstore.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbv beta.
      try change (sd_h d' (set_nthN slot (d_h d') {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})) with d4.
       
      replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in MU6 by (clear; lia).
      assert (MU46 : munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] m' m6)
        by (eapply munch_trans; [exact MU5 | exact MU6]).
      assert (WM46 : wmono psegsUS m' m6) by (eapply wmono_trans; [exact WM5 | exact WM6]).
      assert (ST6 : stk psegsUS m6 (ac_lo F) (ac_sp F)).
      { destruct (stk_split psegsUS m' (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F) ST'
                    ltac:(clear - ALO ARS; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [SA7 SB7].
        destruct (stk_split psegsUS m' (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 132) (ac_sp F) SB7
                    ltac:(clear; unfold SU_DS_FRAME; lia)) as [_ SC7].
        pose proof (stk_of_rw_cells psegsUS m6 _ _ CE6) as SM7. rewrite SU_A37_proof.cells_size_C4_38 in SM7.
        replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in SM7 by (clear; lia).
        eapply (stk_merge psegsUS m6 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F));
          [ eapply (stk_transport_disjoint psegsUS); [exact SA7 | exact MU46 | exact WM46 | cbn [disjoint_from]; clear; lia]
          | eapply (stk_merge psegsUS m6 _ (ac_sp F - SU_DS_FRAME + 132) (ac_sp F));
              [ exact SM7
              | eapply (stk_transport_disjoint psegsUS); [exact SC7 | exact MU46 | exact WM46 | cbn [disjoint_from]; clear; lia]
              | clear; unfold SU_DS_FRAME; lia ]
          | clear - ALO ARS; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia ]. }
      assert (V6 : VAT psegsUS m6 (ac_sp F + SU_V_OFF) c2).
      { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V' | exact MU46 | exact WM46 |].
        rewrite vcells_size. cbn [disjoint_from]. clear; unfold SU_V_OFF, SU_DS_FRAME; lia. }
      assert (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c2) by exact (SU_A37_proof.vm_rel_sd_h38 _ _ _ _ _ _ REL' HSR4).
      assert (MCI6 : MemInvSUc librep hp F d4 s' m6 c2).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d4 s' m' m6
                  [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] c2 c2);
          first [ exact AOK | exact MC4 | exact MU46 | exact WM46 | exact MI6 | exact ST6 | exact V6 | exact REL4
                | exact WF4 | reflexivity | (apply Z.le_refl) | (apply Z.eq_le_incl; reflexivity)
                | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; clear - ALO ARS;
                   unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia)
                | (match goal with |- ?G => idtac "MCI6_LEFT" G end; fail 1) ]. }
       
      assert (LX6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME) [CB 128 lx]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m' _ _ 0 1 SPL') as X. cbn in X. rewrite ?Z.add_0_r in X.
        eapply (rw_cells_transport psegsUS); [exact X| exact MU46| exact WM46| cbn [cells_size csize disjoint_from]; clear; lia]. }
      assert (LY6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME + 132) [CB 116 ly]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m' _ _ 2 1 SPL') as X. cbn in X.
        eapply (rw_cells_transport psegsUS); [exact X| exact MU46| exact WM46| cbn [cells_size csize disjoint_from]; clear; lia]. }
      assert (LOC6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME) [CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)]).
      { apply SU_A37_proof.locals_merge; [exact Llx| exact Lly|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS m6 _ [CB 128 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 ly])).
        split; [exact LX6|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS m6 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g'))] [CB 116 ly])).
        split.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 128) by (cbn; clear; lia) end. exact CE6.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 132) by (cbn; clear; lia) end. exact LY6. }
      assert (SV6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
      { pose proof (SU_A37_proof.cells_size_map_C8L sv) as CSV. rewrite LSV in CSV.
        assert (SVM : rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
        { eapply DrvAgree.rw_cells_magree; [exact MAG | exact SV2 |]. intros a Ha.
          unfold GzArmCallSU.gzarm_spU, SU_DS_SAVES_OFF in *. clear - Ha. lia. }
        eapply (rw_cells_transport psegsUS); [exact SVM| exact MU46| exact WM46| rewrite CSV; cbn [disjoint_from]; clear;
          unfold SU_DS_SAVES_OFF; lia]. }
      assert (FR6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME)
                      ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv)).
      { apply (proj2 (Startup_kit.rw_cells_app psegsUS m6 _ _ _)). split; [exact LOC6|].
        match goal with |- rw_cells _ _ ?A _ =>
          replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia) end.
        exact SV6. }
       
      assert (RCR : -2^31 <= r < 2^31) by (destruct RES as [(-> & _)|(-> & _)]; lia).
      assert (EERR : GzqS.gz_errnum g' = GzStateS.gz_err g').
      { unfold GzqS.gz_errnum, GzqS.gz_valid. destruct GMODE' as [-> | ->]; reflexivity. }
      rewrite EERR.
      assert (OB4 : d_out_bytes d4 + 239 < 2^63).
      { change (d_out_bytes d4) with (d_out_bytes d'). rewrite OB', DO2.
        destruct ROOM as (_ & _ & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. clear - RM3. lia. }
       
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d4 s' m6 c2
                  SU_A51_note.ZF_gz_rewind51
                  (SU_A51_note.gr51_line r (GzStateS.gz_err g'))
                  (SU_A51_note.gr51_args r (GzStateS.gz_err g'))
                  S51_FMT [] ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv));
          [ exact AOK
          | exact MCI6
          | exact FR6
          | pose proof (SU_A37_proof.cells_size_map_C8L sv) as CSV; rewrite LSV in CSV; cbn [cells_size app csize];
            unfold SU_DS_FRAME in *; clear - CSV; lia
          | unfold SU_DS_FRAME; clear - A16; lia
          | clear - ALO ARS; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia
          | clear - ALO ARS; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia
          | cbn [u64s map app concat]; apply bytes_at_nil; clear - ALO ARS ATR AB47 A16 AL AH SPA;
            unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia
          | exact SU_A51_note.gr51_fmt_static
          | apply SU_A51_note.gr51_args_static; assumption
          | apply SU_A51_note.gr51_renders_args; assumption
          | apply SU_A51_note.gr51_fp_calls_args
          | apply SU_A51_note.gr51_line_len
          | apply SU_A51_note.gr51_line_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME; clear; lia
          | exact OB4
          | exact FRM' ]. }
      cbv beta. intros [] d8 st8 ms8 PO8.
      destruct PO8 as (o0 & o1 & o2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                       & MC8 & FRM8 & PR68 & MU8 & WM8).
      cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
       
      assert (MF24 : mf 0 d2 d4) by exact (mf_zexit51 d2 d' HS4 0 ZX ALB (proj1 AR2) ltac:(clear; lia)).
      pose proof (SU_A51_note.gr51_line_len r (GzStateS.gz_err g')) as LL1.
      assert (MF48 : mf 1 d4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A51_note.gr51_line r (GzStateS.gz_err g')) d4))
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [clear - LL1; lia| exact PC4]).
      assert (MF08 : mf (0 + 0 + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A51_note.gr51_line r (GzStateS.gz_err g')) d4)).
      { eapply mf_trans; [| exact MF48| lia| lia]. eapply mf_trans; [exact MF2| exact MF24| lia| lia]. }
      assert (AF8 : arm_frame d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A51_note.gr51_line r (GzStateS.gz_err g')) d4))
        by (eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
       
      assert (KB : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME).
      { intros b a Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_or_app _ _ _ (or_introl Hb)))
          as (_ & _ & _ & R4 & _). clear - R4 Hr SPA. lia. }
      assert (GT : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME)
        by (clear - SPA AL; pose proof ATOP_lo; unfold GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *; lia).
      assert (PR'5 : presSU F (winArmSU F) m' m5).
      { eapply SU_A37_proof.presSU_of_munchG; [exact KB| exact GT| exact MU5| exact WM5|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; clear - Hq; lia| clear - Hq; lia]. }
      assert (PR56 : presSU F (winArmSU F) m5 m6).
      { eapply SU_A37_proof.presSU_of_munchG; [exact KB| exact GT| exact MU6| exact WM6|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; clear - Hq; lia| clear - Hq; lia]. }
      assert (PR08 : presSU F (winArmSU F) m m8).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply SU_A37_proof.presSU_monoG; [exact PR68| intros q X; left; exact X]].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| exact PR56].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| exact PR'5].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA2| exact PRC]. }
       
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM8) as [LO8 SV8].
      match type of SV8 with rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV8 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia) end.
       
      rewrite (ret_pc_even S51_RET_NOTE) by (unfold S51_RET_NOTE; cbn; lia).
      apply implMD_ret.
      eapply (ss51_s4 _ (ac_sp F - SU_DS_FRAME) r); [exact RCR|].
      apply evt_done.
       
      assert (EQRC : (if r <? 0 then 1 else 0) = (if r <? 0 then DSL_LIBERR else DSL_OK)) by (destruct (r <? 0); reflexivity).
      try rewrite EQRC.
      unfold arm_postSU. cbv beta iota.
      do 31 eexists.
      split; [reflexivity|].
      split; [exact FC8|].
      split; [destruct (r <? 0); cbv [DSL_OK DSL_LIBERR]; first [ reflexivity | lia ]|].
      split; [eexists; exact MC8|].
      split; [exact SV8|].
      split; [exact LO8|].
      split; [exact PR08| exact AF8].
  Qed.

  Theorem SU_A51_proof : SU_A51.SU_A51_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK51S BKK51S GZREW_K GZRW_LE HGET0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV
    NOTE Z51S.
    unfold SU_A51.SU_A51_stmt. eapply arm_stmtSUxB_of0; [exact su51_core | exact BK51S | exact BKK51S].
  Qed.
End SU51.
