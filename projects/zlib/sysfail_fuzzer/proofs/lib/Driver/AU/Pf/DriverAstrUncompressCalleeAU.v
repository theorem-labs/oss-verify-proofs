(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressStagingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA ArmFrameKitSA ArmSiteBridgeKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressStagingAU UncompressArmAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module Staging := DriverAstrUncompressStagingAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module BK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmSiteBridgeKitSA.
Module BW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Frame.
Context {rc : runConstT}.
Lemma words m fb cl :
  cells_size cl=40%nat -> rw_cells segs m (fb+352) cl ->
  exists a b, rw_cells segs m (fb+352) [C8 a] /\ rw_cells segs m (fb+384) [C8 b].
Proof.
  intros size values. pose proof (LK.rw_cells_to_CBLK m _ _ values) as whole;rewrite size in whole.
  destruct (LK.rw_cells_CB_split3LK m (fb+352) 40 8 24 (cells_bytes cl) ltac:(lia) whole) as (first & _ & last).
  destruct (BW.c8_of_CB _ _ _ first) as (a & ca & _).
  destruct (BW.c8_of_CB _ _ _ last) as (b & cb & _).
  exists a,b. split;[exact ca|]. replace (fb+384) with (fb+352+Z.of_nat 8+Z.of_nat 24) by lia;exact cb.
Qed.

Lemma edges m fb value :
  rw_cells segs m (shadow_of fb+44) (map C1 (Staging.shadows value)) ->
  rw_cells segs m (shadow_of fb+44) [C1 value] /\ rw_cells segs m (shadow_of fb+48) [C1 value].
Proof.
  intro sh. set (sb := shadow_of fb) in *.
  change (rw_cells segs m (sb+44) ([C1 value] ++
    [C1 (Z_to_bv 8 (-14));C1 (Z_to_bv 8 (-14));C1 (Z_to_bv 8 (-14))] ++ [C1 value])) in sh.
  apply (proj1 (rw_cells_app _ _ _ [_] _)) in sh as [first sh].
  apply (proj1 (rw_cells_app _ _ _ [_;_;_] _)) in sh as [_ last].
  split;[exact first|]. replace (sb+48) with (sb+44+Z.of_nat (cells_size [C1 value])+
    Z.of_nat (cells_size [C1 (Z_to_bv 8 (-14));C1 (Z_to_bv 8 (-14));C1 (Z_to_bv 8 (-14))])) by (cbn [csize cells_size];lia). exact last.
Qed.

Lemma cells resv F fb R d s m c sv cl edge src dst first last :
  Arm.ctx02 resv F fb sv -> LK.arm_slotA LR HP AI F fb R d s m c sv 352 44 cl (Staging.shadows edge) ->
  0<src<2^64 -> 0<dst<2^64 -> rw_cells segs m AddrAUS.d_sc_in [C8 (wz src)] ->
  rw_cells segs m AddrAUS.d_sc_out [C8 (wz dst)] -> rw_cells segs m (fb+352) [C8 first] ->
  rw_cells segs m (fb+384) [C8 last] -> Arm.cells02 F fb R m src dst first last edge edge.
Proof.
  intros (_ & _ & fake & _) slot src_ok dst_ok cin cout ca cb.
  destruct (LK.arm_slot_cellsA LR HP AI F fb R d s m c sv _ _ _ _ slot) as (fp & inv & mi & _ & _ & sh).
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c inv) as aligned.
  pose proof (LK.arm_slot_numA fb fake) as (fbl & fbh & sl & shh).
  destruct (edges _ _ _ sh) as [esh1 esh2].
  destruct (LK.arm_slot_rngA LR HP AI F fb R d s m c 352 40 44 5 ltac:(vm_compute;intuition congruence) fp inv) as [data shadow].
  pose proof fp as (_ & _ & img & _).
  unfold Arm.cells02. repeat first [assumption|split;[assumption|]|split;[solve [eapply rng_sub;[exact data|lia|lia]]|]|
    split;[solve [eapply rng_sub;[exact shadow|lia|lia]]|]|solve [eapply rng_sub;[exact shadow|lia|lia]]|
    split;[solve [clear - aligned; Z.div_mod_to_equations; lia]|]|split;[lia|]].
Qed.

Lemma vm_frame resv F fb R R' d d' s s' m m' c c' sv cl edge :
  Arm.ctx02 resv F fb sv -> cells_size cl=40%nat ->
  LK.arm_slotA LR HP AI F fb R d s m c sv 352 44 cl (Staging.shadows edge) ->
  fpA F R' -> MemInvAc LR HP AI (arm_ctxA F fb) R' d' s' m' c' ->
  (exists lo mid, dframeA F fb lo mid sv m') ->
  presFA AI (arm_ctxA F fb) (winVA (arm_ctxA F fb)) m m' ->
  LK.arm_slotA LR HP AI F fb R' d' s' m' c' sv 352 44 cl (Staging.shadows edge).
Proof.
  intros (ctx & _ & fake & _) size slot fp' inv' (lo & mid & frame) pres.
  pose proof slot as (_ & inv & _ & _ & vals & _).
  pose proof inv as (la & lbl & err & opened).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F fb R d s m c la lbl err ctx opened) as [_ apart].
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c inv) as aligned.
  assert (clear : forall x,fb<=x<fb+1024 -> ~winVA (arm_ctxA F fb) x).
  { intros x bounds. change (~(V_A F<=x<V_A F+SAU_V_SIZE));lia. }
  eapply (BK.arm_slot_calleeA LR HP AI F fb R R' d d' s s' m m' c c' sv 352 44 cl cl (Staging.shadows edge) lo mid (winVA (arm_ctxA F fb)));
    [exact slot|exact fake|exact aligned|rewrite size;vm_compute;intuition congruence|lia|rewrite size;cbn;lia|exact fp'|exact inv'|exact frame| |reflexivity|exact pres| | ].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_presFA;[exact pres|exact vals|].
    intros x bounds. right;right;left. exists (ds_fkblkA fb);split;[left;reflexivity|]. rewrite size in bounds.
    split;[change (fb<=x<fb+1024);lia|apply clear;lia].
  - intros x bounds _. apply clear. unfold SAU_DS_FKN in bounds;lia.
  - intros i bound. change (0<=i<5) in bound. exists (fb+8*(44+i));split;[lia|apply clear;lia].
Qed.
End Frame.
