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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA Callee6a CalleeSF6a AsanSetShF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA ArmKeepKitSAU ArmFrameSAU DsFrameSAU PenvKeepSAU SAU_tr_EPI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DispatchSAU.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Lemma rw_cells_as_CBSAU : forall (m : mem) (A : Z) (cs : list cell), rw_cells psegsAUS m A cs ->
  rw_cells psegsAUS m A [CB (cells_size cs) (cells_bytes cs)].
Proof.
  intros m A cs [[Hwf HB] HW]. pose proof (cells_bytes_length cs Hwf) as CL.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact CL| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact HB.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact HW.
Qed.

Section DEpiProofSAU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.
  Hypothesis FAL64 : forall L RNG st LB m c F N, AHEAPa L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F N) LB -> F mod 64 = 0.
  Hypothesis FSHM : forall L RNG st LB m c F N, AHEAPa L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F N) LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (shadow_of F) (N / 8).
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m.

  #[local] Ltac abnums := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *.

  Theorem D_EPI_SAU : D_EPI_stmtSAU librep hp AI.
  Proof.
    unfold D_EPI_stmtSAU.
    intros F FB RNG d s rcv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           r1 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 lo mid FR fc m
           Hrc AOK ESP FBK FP MI DF DK DT EV TOP.
    destruct MI as (c & LA & LBL & errv & MO).
    change (MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv) in MO.
    pose proof MO as (_ & _ & _ & _ & _ & HP0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIm & _ & _ & _ & _ & _ & _ & _ & _ & PEN & _).
    pose proof HP0 as HP. unfold arm_ctxA, push_fkA in HP. cbn [ac_L ac_lb ac_fk] in HP.
    assert (HP1 : AHEAPa (ac_L F) RNG (psa_m s) (ds_fkblkA FB :: LBa F LA LBL) m).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_perm AI); [| exact HP]. unfold LBa.
      apply Permutation.Permutation_sym. apply Permutation.Permutation_middle. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DsFrameSAU.ds_fk_fsizeSAU) as FS.
    assert (INB : In (ds_fkblkA FB) (ds_fkblkA FB :: LBa F LA LBL)) by (left; reflexivity).
    pose proof (FFLAG (ac_L F) RNG (psa_m s) _ m SAU_DS_FKC FB _ HP1 INB) as (FLC & RFL & FLK0 & FLT & FLBK & _ & FLZ & FB0 & FB1).
    pose proof (FAL64 _ _ _ _ _ _ _ _ HP1 INB) as F64.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP1 INB) as (FBA & _ & FBT).
    pose proof (FLBK _ INB) as FLF0.
    unfold ds_fkblkA in FBA, FBT, FLF0.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FBA, FBT, FLF0.
    rewrite FS in FBT, FLF0, FB1.
    assert (FBK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + 1024)) by (rewrite <- FS; exact FBK).
    set (FL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag (ac_L F) SAU_DS_FKC FB) in *.
    assert (FLB1 : forall b, In b (LBa F LA LBL) ->
              ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= FL < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b)).
    { intros b Hb X. destruct (FLBK b (or_intror Hb)); lia. }
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in LOS.
    assert (IH : AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) by (intro X; vm_compute in X; discriminate X).
    assert (ES1 : ac_s1 F = ac_sp F + -224) by (unfold SAU_DS_FRAME in ESP; lia).
    assert (T1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= FB) by exact FBA.
    assert (T2 : FB + 1024 <= ATOP) by exact FBT.
    assert (T3 : FB < ATOP) by lia.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.shadow_band FB T1 T3) as (SB1 & SB2).
    rewrite shadow_of_div in SB1, SB2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in SB2.
    assert (SB3 : FB / 8 + SHB + 128 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO)
      by (unfold SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO; Z.div_mod_to_equations; lia).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in SB3.
    pose proof FBK1 as FBKn. pose proof FLK0 as FLKn. abnums.
     
    assert (PF0 : AddrAUS.img_hi <= FB) by lia.
    assert (PFBL : FB + 1024 <= ac_sp F - 224) by lia.
    assert (PSHS : shadow_of FB + 128 <= FB \/ FB + 1024 <= shadow_of FB) by (rewrite shadow_of_div; lia).
    assert (PSH0 : AddrAUS.img_hi <= shadow_of FB) by (rewrite shadow_of_div; lia).
    assert (PSHL : shadow_of FB + 128 <= ac_sp F - 224) by (rewrite shadow_of_div; lia).
    assert (PFLI : AddrAUS.img_hi <= FL) by lia.
    assert (PFLB : FL + 1 <= ac_sp F - 224) by lia.
    assert (PFLF : FL + 1 <= FB \/ FB + 1024 <= FL) by lia.
    assert (PFLS : FL + 1 <= shadow_of FB \/ shadow_of FB + 128 <= FL) by (rewrite shadow_of_div; lia).
    assert (PSP47 : ac_sp F <= 2 ^ 47) by lia.
    destruct DK as (DK1 & (bs & DK2) & DK3).
    pose proof DF as DF'. unfold dframeA, dsl_savesA in DF'. cbn [map] in DF'. rewrite ES1 in DF'.
    assert (MAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (shadow_of FB) 128) by (exact (FSHM _ _ _ _ _ _ _ _ HP1 INB)).
    pose proof FP as (R1 & R2 & RIMG & R4 & (AF1 & AF2 & _) & _).
    assert (RFR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FB 1024)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact AF1| lia| lia]).
    assert (RFS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of FB) 128).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact AF2| |];
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *;
        rewrite ?shadow_of_div; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        unfold SHB; Z.div_mod_to_equations; lia. }
    assert (RSF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ac_sp F - 224) 224).
    { assert (R0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ac_s1 F) SAU_DS_FRAME)
        by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DsFrameSAU.ds_frame_rngSAU; eassumption).
      rewrite ES1 in R0. exact R0. }
    unfold arm_regsSAU. rewrite ES1.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SAU_tr_EPI.SAU_tr_EPI AI FREL RTMS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanSetShF6a.set_shadow_f5_run6aF _ RNG (ac_L F) (psa_m s) (LBa F LA LBL) m
              (ac_sp F) FB _ _ _ (wz rcv) _ lo mid r1 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc
              PF0 F64 PFBL PSHS PSH0 PSHL PFLI PFLB PFLF PFLS PSP47 A32 HP1 DK1 DT FLC DF' MAPS MIm RIMG RFR RFS RFL RSF _).
     
    intros m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 MUf0 GRf MIf HAf.
    assert (MUf : munch [(FB, FB + 8); (shadow_of FB, shadow_of FB + 128); (FL, FL + 1)] m m') by exact MUf0.
    clear MUf0.
    assert (WMf : wmono psegsAUS m m') by (exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.wmono_grow psegsAUS _ _ GRf)).
    assert (PEN1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m').
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PenvKeepSAU.penvA_m_munchSAU
                [(FB, FB + 8); (shadow_of FB, shadow_of FB + 128); (FL, FL + 1)] m m');
        [| | exact MUf| exact WMf| exact (proj1 PEN)].
      - intros A n H1 H2 H3. cbn [disjoint_from]. repeat split; try exact I; lia.
      - intros A n H1 H2 H3. cbn [disjoint_from]. rewrite ?shadow_of_div. unfold SHB in *.
        repeat split; try exact I; (Z.div_mod_to_equations; lia). }
    exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m'.
    exists (cells_bytes (CB 96 lo :: C8 (wz FB) :: CB 16 mid
              :: [C8 r27; C8 r26; C8 r25; C8 r24; C8 r23; C8 r22; C8 r21; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1])).
    split; [| split; [| split]].
    - unfold ret_pc. rewrite EV. reflexivity.
    - exists c, LA, LBL, errv.
      change (MemInvAo librep hp AI F RNG d s m' c LA LBL errv).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.minv_exitA with (m := m) (F' := FB) (FL := FL);
        first [ exact LR_FRAME | exact GS_FRAME | exact AOK | exact F64 | exact MO | exact MUf | exact MIf | exact HAf
              | exact FBKn | exact FLKn | exact FLB1 | exact PEN1 ].
    - apply (rw_cells_as_CBSAU m' (ac_sp F + -224)
               (CB 96 lo :: C8 (wz FB) :: CB 16 mid
                :: [C8 r27; C8 r26; C8 r25; C8 r24; C8 r23; C8 r22; C8 r21; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1])).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SAU_tr_EPI.rw_cells_agreeA; [exact DF'|].
      intros a Ha.
      match type of Ha with context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 224 in Ha end.
      apply MUf. rewrite Mem.wa_unsigned by lia. cbn [outside].
      repeat split; try exact I; lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.presFA_exitA with (F' := FB) (FL := FL) (LA := LA) (LBL := LBL) (RNG := RNG) (st := psa_m s);
        first [ exact AOK | exact F64 | exact MUf | exact FBKn | exact FLKn | exact FLB1 | exact HP0 ].
  Qed.
End DEpiProofSAU.
