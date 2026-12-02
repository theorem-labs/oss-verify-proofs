(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step RunConst Arr Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require gzopen_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA ArmFrameKitSA DriverDispatchA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenDriverAU GzipOpenEffectsAU GzipOpenScopeAU GzipOpenInsertAU GzipOpenTableAU GzipRestoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module RT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.
Module Full := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.
Module DD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation zeros := [Z_to_bv 8 0;Z_to_bv 8 0].
Definition view r n p nb := match r with None=>Full.librepFullA | Some g=>GzipOpenInsertAU.view g n p nb end.
Definition pointer (r:option GzStateS.gzst) p := match r with None=>p=0 | Some _=>0<p<2^64 end.
Section Carrier.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Context (F:actxA) (fb:Z) (sv:list word) (j:Z) (cl:list cell).
Lemma slot r n p la lbl R Rx d dx s sx m mx c :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> B.ablk fb (fb+1024) -> length sv=13%nat ->
  (j=96 \/ j=100) -> cells_size cl=16%nat -> LK.arm_slotA Full.librepFullA HP AI F fb R d s m c sv (8*j) j cl zeros ->
  GzipOpenDriverAU.returned r (arm_ctxA F fb) Rx dx sx mx c la lbl p n ->
  fpA F Rx -> presFA AI (arm_ctxA F fb) (fun _=>False) m mx ->
  (forall x,ac_s1 F<=x<2^47 -> RT.rd_keep psegsAUS m mx x) ->
  exists nb,pointer r p /\ LK.arm_slotA (view r n p nb) HP AI F fb Rx dx sx mx c sv (8*j) j cl zeros.
Proof.
  intros ok stack fake len index size scoped ret fp before high.
  assert (pres:presFA AI (arm_ctxA F fb) (winVA (arm_ctxA F fb)) m mx)
    by (eapply Frame.presFA_weakenSA;[|exact before];intros a []).
  destruct r as [g|];cbn [GzipOpenDriverAU.returned view pointer] in *.
  - destruct ret as [pos [nb inv]]. exists nb;split;[exact pos|].
    eapply (GzipOpenScopeAU.keep Full.librepFullA _ F fb R Rx d dx s sx m mx c c sv j cl);first [eassumption|exists la,lbl;eexists;exact inv].
  - destruct ret as [nul inv]. exists [];split;[exact nul|].
    eapply (GzipOpenScopeAU.keep Full.librepFullA _ F fb R Rx d dx s sx m mx c c sv j cl);first [eassumption|exists la,lbl;eexists;exact inv].
Qed.
Lemma rw_word m mx off rw : actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> 0<=off<=112 ->
  rw_cells psegsAUS m (ac_s1 F+off) [C4 (wz rw)] ->
  (forall x,ac_s1 F<=x<2^47 -> RT.rd_keep psegsAUS m mx x) ->
  rw_cells psegsAUS mx (ac_s1 F+off) [C4 (wz rw)].
Proof.
  intros (_ & floor & space & hi & top & _) stack offset cell keep. eapply RT.rw_cells_keep;[exact cell|].
  intros x hx. cbn [cells_size csize] in hx. apply keep;unfold SAU_DS_FRAME in stack;lia.
Qed.
Lemma mode P P' R Rx d dx s sx m mx c cx bs :
  LK.arm_slotA P HP AI F fb R d s m c sv (8*j) j cl zeros ->
  LK.arm_slotA P' HP AI F fb Rx dx sx mx cx sv (8*j) j cl zeros ->
  cells_size cl=16%nat -> zlength bs+1<=8 ->
  bytes_at psegsAUS m (fb+8*j) (map (Z_to_bv 8) bs++[Z_to_bv 8 0]) ->
  bytes_at psegsAUS mx (fb+8*j) (map (Z_to_bv 8) bs++[Z_to_bv 8 0]).
Proof.
  intros (_ & _ & _ & _ & cell & _) (_ & _ & _ & _ & cell' & _) size bound chars.
  eapply GzipOpenScopeAU.prefix;[exact cell|exact cell'| |exact chars].
  rewrite size,length_app,length_map. unfold zlength in bound;cbn;lia.
Qed.
Lemma runtime P R d s m mx c W : Kit.kit m -> presFA AI (arm_ctxA F fb) W m mx ->
  LK.arm_slotA P HP AI F fb R d s mx c sv (8*j) j cl zeros -> Kit.kit mx.
Proof.
  intros kit pre scoped. destruct (LK.arm_slot_cellsA P HP AI _ _ _ _ _ _ _ _ _ _ _ _ scoped) as (_ & _ & _ & glob & _).
  exact (DD.exit_kit_keep (arm_ctxA F fb) W m mx kit pre glob).
Qed.
Lemma effects d dx r ticks n s sx : GzipOpenEffectsAU.result d dx r ticks n s sx ->
  0<=ticks -> dinv d -> mfSA ticks d dx /\ match r with Some g=>gzopen_siteOSU_proof.opened_shapeG g|None=>True end.
Proof.
  intros (grants & model & out & clock & _) bound di. split.
  - pose proof (GzipRestoreAU.model_frame d dx (d_h dx) ticks model clock ltac:(pose proof (vw_cur _ (di_wf _ di));lia) bound) as frame.
    replace (sd_h dx (d_h dx)) with dx in frame by (destruct dx;reflexivity);exact frame.
  - destruct grants as (blocks & _ & _ & _ & _ & _ & shape);destruct r;[exact (proj1 shape)|exact I].
Qed.
End Carrier.
