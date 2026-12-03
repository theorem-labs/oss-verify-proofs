(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_zsite PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require zalloc_siteA_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A08_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_A08_stages SU_A08_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepPin_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Lemma zgrant_mfG : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t).
Proof.
  intros d p t LE. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant. destruct d; cbn in *.
  constructor; cbn; try reflexivity.
  - lia.
  - lia.
  - lia.
  - split; [lia| apply Z.le_max_l].
  - exists []. reflexivity.
  - exists [(p, t)]. reflexivity.
  - lia.
Qed.

Lemma su8_struct_zero : forall m A,
  rw_cells psegsUS m (A + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))] -> su8_struct m A 0 0 0 0 0 0 0 0 0.
Proof.
  intros m A Z0. unfold su8_struct.
  assert (RC : rw_cells psegsUS m (A + 16)
                 ([C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]
                  ++ [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                      CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]
                  ++ [C4 (Z_to_bv 64 0)] ++ [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)])).
  { eapply rw_cells_recast; [exact Z0| cbn; repeat (split; try reflexivity; try exact I)| vm_compute; reflexivity| reflexivity]. }
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in RC. destruct RC as [P1 RC]. cbn [cells_size csize Nat.add] in RC.
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in RC. destruct RC as [P2 RC]. cbn [cells_size csize Nat.add] in RC.
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in RC. destruct RC as [P3 P4]. cbn [cells_size csize Nat.add] in P4.
  replace (A + 16 + Z.of_nat 24) with (A + 40) in P2 by lia.
  replace (A + 16 + Z.of_nat 24 + Z.of_nat 44) with (A + 84) in P3 by lia.
  replace (A + 16 + Z.of_nat 24 + Z.of_nat 44 + Z.of_nat 4) with (A + 88) in P4 by lia.
  split; [exact P1|]. split; [exact P2|]. split; [exact P3| exact P4].
Qed.

Lemma stk_up_G : forall {rc : runConstT} F (m : mem) (l0 l2 : list byte) (w : word) (sv : list word),
  stk psegsUS m (ac_lo F) (ac_sp F - 352) -> ac_lo F <= ac_sp F - 352 -> length sv = 13%nat ->
  rw_cells psegsUS m (ac_sp F - 352) [CB 128 l0] -> rw_cells psegsUS m (ac_sp F - 352 + 128) [C8 w] ->
  rw_cells psegsUS m (ac_sp F - 352 + 128 + 8) [CB 112 l2] -> rw_cells psegsUS m (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv) ->
  stk psegsUS m (ac_lo F) (ac_sp F).
Proof.
  intros rc F m l0 l2 w sv S0 HL LSV C0 C1 C2 C3.
  pose proof (stk_of_rw_cells psegsUS m _ _ C0) as T0. pose proof (stk_of_rw_cells psegsUS m _ _ C1) as T1.
  pose proof (stk_of_rw_cells psegsUS m _ _ C2) as T2. pose proof (stk_of_rw_cells psegsUS m _ _ C3) as T3.
  cbn [cells_size csize Nat.add] in T0, T1, T2.
  rewrite cells_size_map_C8_8L, LSV in T3. unfold SU_DS_SAVES_OFF in *.
  replace (ac_sp F - 352 + 248 + Z.of_nat (8 * 13)) with (ac_sp F) in T3 by lia.
  replace (ac_sp F - 352 + Z.of_nat 128) with (ac_sp F - 352 + 128) in T0 by lia.
  replace (ac_sp F - 352 + 128 + Z.of_nat 8) with (ac_sp F - 352 + 136) in T1 by lia.
  replace (ac_sp F - 352 + 128 + 8 + Z.of_nat 112) with (ac_sp F - 352 + 248) in T2 by lia.
  replace (ac_sp F - 352 + 128 + 8) with (ac_sp F - 352 + 136) in T2 by lia.
  eapply (stk_merge psegsUS m (ac_lo F) (ac_sp F - 352)); [exact S0| | lia].
  eapply (stk_merge psegsUS m (ac_sp F - 352) (ac_sp F - 352 + 128)); [exact T0| | lia].
  eapply (stk_merge psegsUS m (ac_sp F - 352 + 128) (ac_sp F - 352 + 136)); [exact T1| | lia].
  eapply (stk_merge psegsUS m (ac_sp F - 352 + 136) (ac_sp F - 352 + 248)); [exact T2| exact T3| lia].
Qed.

Section SU8G.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_ARENA : LR_ARENA_lawSU librep.
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.towrite_stmt.
  Hypothesis RME : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocE.rmalloc_stmt_e.
  Hypothesis ZALLOC : forall librep' : mem -> DS -> list Z -> list block -> list block -> Prop,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zalloc_siteA_r2.zalloc_siteA_r2_stmt librep' hp.

  Lemma su8_G_of_R : su8_R_stmt librep hp -> su8_G_stmt librep hp.
  Proof using LR_FRAME LR_VM LR_ARENA TW RME ZALLOC.
    intros STR. unfold su8_G_stmt.
    intros F d dj m mj st cj sv l0 l2 slot hnv ds1 z1 hn1 rw pv FR fc y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23
           x24 x25 x26 x27 x28 x29 x30 x31 AOK ROOM MC DI MF BLK SLT NTH PWSL PVR HNR RWR USED LSV SV LC0 HNc LC2 PRA FRM.
    unfold HT8.hdr_tail8.

    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply su8_s4. apply evt_done.
    pose proof MC as (LA & LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm_G23] | _ => idtac end.    
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.
    destruct (stk_split psegsUS mj (ac_lo F) (ac_sp F - 352) (ac_sp F) ST ltac:(lia)) as [STl _].
    eapply implMD_bind.
    { eapply (ZALLOC librep LR_FRAME LR_VM LR_ARENA RME TW F dj st mj cj LA LBL (ac_sp F - 352) 80 FR fc);
        try eassumption; try lia.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.ZALLOC_STACK, RMALLOC_STACK. lia.
      - unfold SU_DS_FRAME. lia. }
    cbv beta. intros ok d' st1 ms1 PO.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zalloc_siteA_r2.zallocA_post in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & -> & ZC & CBK1 & RES).
    rewrite (ret_pc_even SU8_RET_ZA1) by (unfold SU8_RET_ZA1; cbn; lia).
    pose proof ZC as (MI1 & ST1 & ERR1 & AUX1 & SOE & AEF1 & SO1 & PAY1 & CFG1 & UP1 & UR1 & SYS1 & SB1 & FRK & PR1 & ZP1).
    assert (LC01 : rw_cells psegsUS m1 (ac_sp F - 352) [CB 128 l0]) by (apply FRK; [exact LC0| lia| cbn; unfold SU_V_OFF; lia]).
    assert (HN1 : rw_cells psegsUS m1 (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 hnv)]) by (apply FRK; [exact HNc| lia| cbn; unfold SU_V_OFF; lia]).
    assert (LC21 : rw_cells psegsUS m1 (ac_sp F - 352 + 128 + 8) [CB 112 l2]) by (apply FRK; [exact LC2| lia| cbn; unfold SU_V_OFF; lia]).
    assert (SV1 : rw_cells psegsUS m1 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv))
      by (apply FRK; [exact SV| unfold SU_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_8L, LSV; unfold SU_DS_SAVES_OFF, SU_V_OFF; lia]).
    assert (STU : stk psegsUS m1 (ac_lo F) (ac_sp F)) by (eapply stk_up_G; [exact ST1| lia| exact LSV| exact LC01| exact HN1| exact LC21| exact SV1]).
    assert (PRU : presSU F (winArmSU F) m m1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [eapply SU_A15_lib.presSU_mono; [exact (SU_A15_lib.W15SU_arm F)| exact PRA]|].
      eapply SU_A15_lib.presSU_mono; [| exact PR1]. intros a X. left. exact X. }
    destruct ok.
    -
      destruct RES as (p & A & -> & Ea0 & BR & LIVE & V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & LR1 & Z0). subst a0.
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      set (dg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant dj p (16 + 80)) in *.
      set (c1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zalloc_siteA_r2.zgrow_c cj A (16 + 80)) in *.
      assert (PCFE : d_pc dj <= d_fe dj) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF).
      assert (NL : MemInvSUcNL hp F dg st1 m1 c1 ((p, A, 16 + 80) :: LA) LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t dg)))).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.minvc_close_growP_NL hp F dj dg st st1 mj m1 m1 [] cj c1 LA LBL p A 80 (ac_sp F - 352));
          try first [exact AOK| exact IB1| exact IB2| exact IB3| exact ZC| exact CH1| exact SCR1| exact HP1| exact CBK1| exact BR
                    | exact SYS1| exact SB1| exact G23| exact MI1| exact STU| exact V1| exact REL1| exact WF1| reflexivity].
        all: try lia.
        

        all: try (split; [exact G23|];
                  destruct ASTRm_G23 as (saAS & CKAS & AOKAS); exists saAS; split; [| exact AOKAS];
                  assert (ZAAS : Z.of_nat (cells_size [CB 40001 saAS]) = 40001) by (vm_compute; reflexivity);
                  assert (IAAS : SU_SC_ASTR + 40001 <= 2^40) by (clear - CKAS; unfold SU_SC_ASTR; cbn; lia);
                  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells; [exact ZP1| exact CKAS| |]; rewrite ZAAS;
                  [ clear - CKAS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range, SU_SC_ASTR, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP;
                    right; left; cbn; lia
                  | intros aAS HaAS XaAS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al in XaAS;
                    clear - HaAS XaAS IAAS AL CE ALO; try unfold SU_V_OFF in *; try unfold SU_DS_FRAME in *; try unfold ARM_STACK_SU in *;
                    lia ]).
        - apply munch_refl.
        - apply wmono_refl.
        - constructor. }
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (su8_s5 _ (A + 16) m1 FR fc); [lia| intros X; lia|].
      intros _. apply evt_done. cbn [negb].
      eapply (STR F d dg m m1 st1 c1 sv LA [(p, A, 16 + 80)] dj slot hnv ds1 z1 hn1 rw pv (p, A, 16 + 80) FR fc).
      + exact AOK.
      + exact ROOM.
      +
        destruct NL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9 & N10 & N11 & N12 & N13 & N14 & N15 & N16 & N17 & N18 & N19
                        & N20 & N21 & N22 & N23).
        split.
        { exists LBL.
          split; [exact N1|]. split; [exact N2|]. split; [exact N3|]. split; [exact N4|]. split; [exact N5|].
          split; [exact N6|]. split; [exact N7|].
          split. { exists [(p, A, 16 + 80)]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
                   split; [reflexivity|]. split; [reflexivity| exact LR1]. }
          split; [exact N8|]. split; [exact N9|]. split; [exact N10|]. split; [exact N11|]. split; [exact N12|].
          split; [exact N13|]. split; [exact N14|]. split; [exact N15|]. split; [exact N16|]. split; [exact N17|].
          split; [exact N18|]. split; [exact N19|]. split; [exact N20|]. split; [exact N21|]. split; [exact N22| exact N23]. }
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.zgrant_dinv dj p (16 + 80) DI ltac:(lia) LIVE)|].
        split. { rewrite <- (Z.add_0_r (6 + GzCloseM.GZCLOSE_TICKS_S)).
                 eapply mf_trans; [exact MF| exact (zgrant_mfG dj p (16 + 80) PCFE)| unfold GzCloseM.GZCLOSE_TICKS_S; lia| lia]. }
        split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk_eqh dj dg BLK eq_refl)|].
        split; [exact SLT|]. split; [exact NTH|]. split; [exact PWSL|]. split; [exact PVR|]. split; [exact HNR|].
        split; [exact USED|]. split; [exact RWR|]. split; [left; reflexivity|]. split; [reflexivity|].
        split; [| exact PRU].
        split; [exact (su8_bands_reform F m1 AOK STU)|]. split; [exact HN1|]. split; [exact LSV| exact SV1].
      + exact (su8_struct_zero m1 A Z0).
      + exact FRM.
    -
      destruct RES as (-> & Ea0 & V1 & CH1 & SCR1 & HP1 & LR1). subst a0.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (su8_s5 _ 0 m1 FR fc); [lia| | intros X; lia].
      intros _. apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done.
      destruct (SU_A15_lib.locals_closeSU m1 (ac_sp F - 352) l0 (Z_to_bv 64 hnv) l2 LC01 HN1 LC21) as (loc1 & LOC1).
      unfold arm_postSU.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
      split. { exists cj, LA, LBL. repeat (split; [eassumption|]).
                
               first [ exact G23
                     | try (split; [exact G23|]);
                       destruct ASTRm_G23 as (saAS & CKAS & AOKAS); exists saAS; split; [| exact AOKAS];
                       assert (ZAAS : Z.of_nat (cells_size [CB 40001 saAS]) = 40001) by (vm_compute; reflexivity);
                       assert (IAAS : SU_SC_ASTR + 40001 <= 2^40) by (clear - CKAS; unfold SU_SC_ASTR; cbn; lia);
                       eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells; [exact ZP1| exact CKAS| |]; rewrite ZAAS;
                       [ clear - CKAS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range, SU_SC_ASTR, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP;
                         right; left; cbn; lia
                       | intros aAS HaAS XaAS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al in XaAS;
                         clear - HaAS XaAS IAAS AL CE ALO; try unfold SU_V_OFF in *; try unfold SU_DS_FRAME in *; try unfold ARM_STACK_SU in *;
                         lia ] ]. }
      split; [exact SV1|]. split; [exact LOC1|]. split; [exact PRU|].
      eapply mf_arm_frame; [exact MF| unfold ARM_OUT_MAX, ARM_NOTES_MAX, GzCloseM.GZCLOSE_TICKS_S; lia].
  Qed.
End SU8G.
