(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzPrintf_m GzWrite_m GzWriteRun GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP GzVacatePf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA RtCellsA Callee6a CalleeF6a AsanMemset6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzEntryKitA GzDpostSeqA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzWriteSA GzWriteDSA GzStackDepthsSA GzVacateSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require F_memmoveWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzVacateWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftThenA GzStateKeepA GzStateRebuildA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzDirectPfSA.
From stdpp Require base.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallA.gz_stk_chgA psegsAS).


Lemma fields : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsAS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsAS m (p + 40) [C4 (Z_to_bv 64 (gz_size g))]
  /\ rw_cells psegsAS m (p + 48) [C8 (Z_to_bv 64 ia)]
  /\ rw_cells psegsAS m (p + 136)
       [C8 (Z_to_bv 64 (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)))]
  /\ rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g))].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAS m p _ 7 1 Hc) as K7.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAS m p _ 9 1 Hc) as K9.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAS m p _ 26 1 Hc) as K26.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAS m p _ 27 1 Hc) as K27.
  split; [exact K7|]. split; [exact K9|]. split; [exact K26 | exact K27].
Qed.
Local Ltac gzv_lia := lia.
  Local Ltac gzv_sz := cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8 firstn skipn app] in *; gzv_lia.

  Lemma store : forall (m m2 : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
      (v : Z),
    rw_cells psegsAS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    gz_avail_in g = 0 ->
    munch [(p + 136, p + 144)] m m2 -> Frame.wmono psegsAS m m2 ->
    rw_cells psegsAS m2 (p + 136) [C8 (Z_to_bv 64 v)] ->
    rw_cells psegsAS m2 p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn v no ao pad1 pad2 zr1 zr2).
  Proof.
    intros m m2 p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 v Hc A0 MU WM K.
    pose proof (rw_cells_bound psegsAS _ _ _ Hc) as [B0 B1].
    cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8] in B1.
    set (cs := GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
    assert (AG : forall i j,
              (forall a, p + Z.of_nat (cells_size (firstn i cs)) <= a
                         < p + Z.of_nat (cells_size (firstn i cs)) + Z.of_nat (cells_size (firstn j (skipn i cs))) ->
                         0 <= a < 2 ^ 64 /\ ~ (p + 136 <= a < p + 144)) ->
              rw_cells psegsAS m2 (p + Z.of_nat (cells_size (firstn i cs))) (firstn j (skipn i cs))).
    { intros i j HA.
      apply (GzStateP.rw_cells_agree psegsAS m m2 _ _ (GzqRepCellsP.rw_cells_slice psegsAS m p cs i j Hc) WM).
      intros a Ha. destruct (HA a Ha) as (R & N1). apply MU. cbn [outside].
      rewrite wa_unsigned by gzv_lia. repeat split; gzv_lia. }
    assert (S0 : rw_cells psegsAS m2 (p + 0) (firstn 26 cs)).
    { refine (AG 0%nat 26%nat _). intros a Ha. unfold cs in Ha. gzv_sz. }
    assert (S27 : rw_cells psegsAS m2 (p + 144) (skipn 27 cs)).
    { refine (AG 27%nat 40%nat _). intros a Ha. unfold cs in Ha. gzv_sz. }
    rewrite Z.add_0_r in S0.
    set (cs' := GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn v no ao pad1 pad2 zr1 zr2).
    assert (K' : rw_cells psegsAS m2 (p + 136) (firstn 1 (skipn 26 cs'))).
    { change (rw_cells psegsAS m2 (p + 136)
                [C8 (Z_to_bv 64 (if gz_avail_in g =? 0 then v else GzStateP.gz_ptr_val ia (gz_next_in g)))]).
      rewrite A0. exact K. }
    change cs' with (firstn 26 cs' ++ (firstn 1 (skipn 26 cs') ++ skipn 27 cs')).
    apply (GzDirectPfSA.rw_cells_app_atD m2 p _ _ (p + 136)); [exact S0 | | unfold cs'; gzv_sz].
    apply (GzDirectPfSA.rw_cells_app_atD m2 (p + 136) _ _ (p + 144)); [exact K' | exact S27 | unfold cs'; gzv_sz].
  Qed.
