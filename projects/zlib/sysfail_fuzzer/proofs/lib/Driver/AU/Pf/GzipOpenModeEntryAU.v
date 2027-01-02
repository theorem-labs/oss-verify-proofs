(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step RunConst Arr Cells Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenModeFrameAU GzipOpenReleaseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module RT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.
Module Full := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.
Module MF := GzipOpenModeFrameAU.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation wz := (Z_to_bv 64).

Section ModeEntry.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Context (fd:bool) (F:actxA) (fb:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
  (la lbl:list (AsanCtrl.aptr*Z*Z)) (err:word).
#[local] Abbreviation j := (GzipOpenReleaseAU.index fd).
#[local] Abbreviation base := (fb+8*j).
#[local] Abbreviation shadow := (shadow_of fb+j).
#[local] Abbreviation cells z := [C1 (Z_to_bv 8 z);C1 (Z_to_bv 8 z)].
Lemma indices : j=96 \/ j=100.
Proof. destruct fd;[now right|now left]. Qed.
Lemma span : LK.slot_okA (8*j) 16 j 2.
Proof. destruct fd;vm_compute;intuition congruence. Qed.
Context (fp:fpA F R) (inv:Inv.MemInvAo Full.librepFullA HP AI (arm_ctxA F fb) R d s m c la lbl err) (fk:dfkA fb m).
Lemma prepare : rw_cells psegsAUS m shadow (cells (-8)) /\ rng R shadow 2 /\ rng R base 16.
Proof.
  destruct (LK.dfkA_split2A fb m (8*j) 16 j 2 span fk) as (_ & _ & old).
  destruct (LK.arm_slot_rngA Full.librepFullA HP AI F fb R d s m c (8*j) 16 j 2 span fp
    ltac:(exists la,lbl,err;exact inv)) as [mr sr].
  split;[destruct fd;exact old|tauto].
Qed.
Lemma shade_writes : Forall (MF.writes F fb j) [(shadow,shadow+2)].
Proof. constructor;[unfold MF.writes;cbn;lia|constructor]. Qed.
Lemma shade_apart : B.ablk fb (fb+1024) -> disjoint_from [(shadow,shadow+2)] base 16.
Proof.
  intros fake. pose proof (LK.fk_bandsLK fb fake). pose proof indices.
  cbn [disjoint_from]. lia.
Qed.
Lemma start (mx:mem) (q:Z) (W:list (Z*Z)) lo mid sv :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> B.ablk fb (fb+1024) -> fb mod 64=0 ->
  length sv=13%nat -> dframeA F fb lo mid sv m -> dinv d -> d_pc d<=q<=d_fe d ->
  Forall (MF.writes F fb j) W -> disjoint_from W base 16 ->
  munch W m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
  VAT psegsAUS mx (V_A F) (set_pc c q) -> rw_cells psegsAUS mx shadow (cells 0) ->
  exists buf, Inv.MemInvAo Full.librepFullA HP AI (arm_ctxA F fb) R (sd_pc d q) s mx (set_pc c q) la lbl err /\
    LK.arm_slotA Full.librepFullA HP AI F fb R (sd_pc d q) s mx (set_pc c q) sv (8*j) j [CB 16 buf] [Z_to_bv 8 0;Z_to_bv 8 0] /\
    presFA AI (arm_ctxA F fb) (winArmSAU F fb) m mx /\ dinv (sd_pc d q) /\ mfSA 0 d (sd_pc d q).
Proof.
  intros ok stack fake aligned count frame model limit classed apart move grows good vm opened.
  destruct (LK.dfkA_split2A fb m (8*j) 16 j 2 span fk) as (_ & (bs & size & buffer) & _).
  exists bs. eapply (MF.capture F fb j W ok stack fake indices classed R d s m mx c la lbl err q lo mid sv bs);
    first [eassumption|eapply rw_cells_transport;[exact buffer|exact move|exact grows|exact apart]].
Qed.
End ModeEntry.
