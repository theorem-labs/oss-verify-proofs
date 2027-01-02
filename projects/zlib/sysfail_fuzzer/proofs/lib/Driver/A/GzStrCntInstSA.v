(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg TrampSysStmtSA RTlsA SchedRepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a CalleeIF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GlobShzTopSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StrErrorStmtSA GzCallInstSA GzStrCntA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section GzStrCntInstSA.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.

   
  Hypothesis gzc_aheap_tp16A : forall L RNG st LB m,
    AMalloc_iface.AHEAP AI L RNG st LB m -> rw_cells AImg.asegs m (ABase.ATP + 16) [C4 (Z_to_bv 64 0)].
   
  Hypothesis gzc_aheap_cntA : forall L RNG st LB (m m' : word -> option byte),
    AMalloc_iface.AHEAP AI L RNG st LB m -> Frame.munch [(ABase.ATP + 16, ABase.ATP + 20)] m m' ->
    Frame.wmono AImg.asegs m m' -> rw_cells AImg.asegs m' (ABase.ATP + 16) [C4 (Z_to_bv 64 0)] ->
    AMalloc_iface.AHEAP AI L RNG st LB m'.
   
  Hypothesis gzc_cnt_nclientA : forall a, ABase.ATP + 16 <= a < ABase.ATP + 20 -> ~ ABase.in_ranges (AMalloc_iface.aci AI) a.

   
  Lemma cnt_cell4_rebase : forall (m m' : word -> option byte) A (x y : word),
    rw_cells AImg.asegs m A [C4 x] -> rw_cells AImg.asegs m A [C4 y] -> rw_cells AImg.asegs m' A [C4 y] ->
    rw_cells AImg.asegs m' A [C4 x].
  Proof.
    intros m m' A x y [[WX BX] _] [[WY BY] _] [[WY' BY'] WR'].
    split; [split; [exact WX|] | exact WR'].
    destruct BX as (X0 & X1 & XB). destruct BY as (Y0 & Y1 & YB). destruct BY' as (Z0 & Z1 & ZB).
    split; [exact X0|]. split; [exact X1|].
    intros i Hi.
    assert (LE : length (cells_bytes [C4 x]) = length (cells_bytes [C4 y]))
      by (rewrite (cells_bytes_length _ WX), (cells_bytes_length _ WY); reflexivity).
    rewrite (ZB i ltac:(lia)). rewrite <- (YB i ltac:(lia)). exact (XB i Hi).
  Qed.

   
  Lemma cnt_magree : forall (m m' : word -> option byte),
    Frame.munch [(ABase.ATP + 16, ABase.ATP + 20)] m m' -> Frame.wmono GzCallInstSA.gzc_psegsA m m' ->
    DrvAgree.magree GzCallInstSA.gzc_psegsA (fun a => ~ (ABase.ATP + 16 <= a < ABase.ATP + 20)) m m'.
  Proof.
    intros m m' MU WM a Ha Pa. split; [apply MU; cbn; rewrite wa_unsigned by lia; split; [exact Pa | exact I] | apply WM].
  Qed.

   
  Local Ltac capart Ha := match type of Ha with ?Bl <= _ < ?Bd =>
      let T := fresh "T" in
      assert (T : orb (Z.leb Bd (ABase.ATP + 16)) (Z.leb (ABase.ATP + 20) Bl) = true) by (vm_compute; reflexivity);
      apply orb_true_iff in T; rewrite !Z.leb_le in T; cbv beta; lia end.

  Lemma gzc_strcnt_keepA : GzStrCntA.GZA_STRCNT_KEEP GzCallInstSA.gzc_psegsA (GzCallInstSA.gzc_AHEAPA AI)
      (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA
      GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA.
  Proof.
    unfold GzStrCntA.GZA_STRCNT_KEEP. intros tp m m' cnt TP MU WM MI' C C'. subst tp.
    assert (EK : StrErrorStmtSA.lsan_cnt (Z_to_bv 64 ABase.ATP) = ABase.ATP + 16) by (vm_compute; reflexivity).
    pose proof C' as Cg'. pose proof C as Cg.
    rewrite EK in MU, C, C'. replace (ABase.ATP + 16 + 4) with (ABase.ATP + 20) in MU by lia.
    pose proof (cnt_magree m m' MU WM) as MG.
    pose proof (@ATOP_range rc) as R.
    assert (TA : ABase.ATP + 20 <= ATOP_MIN) by (vm_compute; discriminate).
    split; [| split; [| split; [| split; [| split; [| split]]]]].
    -   intros L RNG s LBs H. apply (gzc_aheap_cntA L RNG s LBs m m' H MU WM).
      exact (cnt_cell4_rebase m m' _ (Z_to_bv 64 0) cnt (gzc_aheap_tp16A _ _ _ _ _ H) C C').
    -  
      intros B H. unfold RTlsA.rauxv_okA in *. destruct H as (av & vs & r & rnd & H1 & H2 & H3 & H4).
      exists av, vs, r, rnd. split; [|split; [|split; [|exact H4]]].
      + refine (DrvAgree.rw_cells_magree _ _ m m' _ _ MG H1 _). intros a Ha. capart Ha.
      + refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H2 _). intros a Ha. cbv beta. lia.
      + refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H3 _). intros a Ha. cbv beta. lia.
    -  
      intros d H. refine (SchedRepSA.sched_repSA_magree _ m m' d MG _ H).
      intros a Ha. unfold SchedRepSA.sched_fpSA in Ha. destruct Ha as [Ha|Ha]; capart Ha.
    -  
      intros s H. apply (SysCellsP.sys_cells_magree _ _ _ m m' s MG); [|exact H]. intros a Ha. capart Ha.
    -  
      intros H.
      assert (AO : MemRel.agree_out [(ABase.ATP + 16, 4)] m m').
      { intros x NI. apply MU. cbn in NI |- *. split; [lia | exact I]. }
      destruct H as [H [cnt0 HB]]. split; [|exists cnt0].
      + unfold RtCellsA.rt_cellsA, RtCellsA.rt_asan_mem, RtCellsA.rt_layoutA, shbase_ok, uar_on in H |- *.
        destruct H as ((S1 & S2) & U & G & (C1 & C2 & C3 & C4) & (L1 & L2)).
        refine (conj (conj _ _) (conj _ (conj _ (conj (conj _ (conj _ (conj _ _))) (conj _ _))))).
        1-4, 9-10: (eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | eassumption |];
                    let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha; capart Ha).
        all: (eapply MemRel.cell_agree_out; [exact AO | | | | eassumption];
              [ let x := fresh "x" in let Hx := fresh "Hx" in let NI := fresh "NI" in intros x Hx NI;
                match type of Hx with ?Bl <= _ < ?Bd =>
                  let T := fresh "T" in
                  assert (T : orb (Z.leb Bd (ABase.ATP + 16)) (Z.leb (ABase.ATP + 20) Bl) = true) by (vm_compute; reflexivity);
                  apply orb_true_iff in T; rewrite !Z.leb_le in T; cbn in NI; lia end
              | vm_compute; discriminate | vm_compute; discriminate ]).
      + unfold StrErrorStmtSA.strerror_cellsSA in HB |- *. destruct HB as (B1 & B2 & B3 & B4).
        refine (conj _ (conj _ (conj _ B4))).
        * eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | exact B1 |]. intros a Ha. capart Ha.
        * eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | exact B2 |]. intros a Ha. capart Ha.
        *   exact (cnt_cell4_rebase m m' _ cnt0 cnt B3 Cg Cg').
    -  
      intros G. refine (GlobShzTopSA.glob_shzSA_magree _ m m' MG _ G).
      intros a (y & Hy & E). subst a. cbv beta. rewrite Shadow.shad_div.
      assert (T : (ABase.ATP + 20 <=? AsanEmbed.ASHOFF) = true) by (vm_compute; reflexivity). apply Z.leb_le in T.
      Z.div_mod_to_equations. lia.
    -  
      intros LBs sp X SP BLK. rewrite EK in SP, BLK. unfold GzCallInstSA.gzc_apresA. intros a Ha Ca NX.
      assert (NI : ~ (ABase.ATP + 16 <= a < ABase.ATP + 20)).
      { intro IN. destruct Ca as [Ca|[Ca|[(b & Hb & Hr)|(a' & Ha' & E)]]].
        - lia.
        - exact (gzc_cnt_nclientA a IN Ca).
        - pose proof (BLK b Hb) as Bb. lia.
        - subst a. assert (A0 : 0 <= a').
          { destruct Ha' as [Ha'|[(iv & Hiv & Hr)|(cls & FA & fn & Hf & Hr)]].
            + assert (T0 : 0 <= ATOP_MIN) by (vm_compute; discriminate). lia.
            + pose proof (AMalloc_iface.AI_aci_lo AI iv Hiv) as I0. lia.
            + pose proof (BLK _ Hf) as Bf. cbn [ABase.ab_addr] in Bf.
              assert (T0 : 0 <= ABase.ATP + 20) by (vm_compute; discriminate). lia. }
          rewrite Shadow.shad_div in IN.
          assert (T : (ABase.ATP + 20 <=? AsanEmbed.ASHOFF) = true) by (vm_compute; reflexivity). apply Z.leb_le in T.
          Z.div_mod_to_equations. lia. }
      exact (cnt_magree m m' MU WM a Ha NI).
  Qed.
End GzStrCntInstSA.
