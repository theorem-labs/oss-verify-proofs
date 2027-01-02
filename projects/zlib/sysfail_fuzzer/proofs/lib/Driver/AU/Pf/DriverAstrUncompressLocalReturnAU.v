(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ZlibCallerBytesA DriverAstrUncompressSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts DslZlibS.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells Bytes Arr InitMem SysStep MState RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA StackA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFpZone AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcStmtSAE.
Import ListNotations.
Local Open Scope Z_scope.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Alloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcStmtSAE.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation mem := (word -> option byte).
Module Keep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.
Module Bytes := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ZlibCallerBytesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Section Restore.
  Context {rc : runConstT}.
  Lemma slot F fb R d s m c sv cl (sbs:list byte) R' d' s' m' c' first last :
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> Block.ablk fb (fb+1024) -> length sv=13%nat ->
    cells_size cl=40%nat -> length sbs=5%nat -> LK.arm_slotA LR HP AI F fb R d s m c sv 352 44 cl sbs ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' -> MemInvAc LR HP AI (arm_ctxA F fb) R' d' s' m' c' ->
    (forall x, ac_s1 F<=x<2^47 -> Bytes.kept m m' x) ->
    (forall x, fb<=x<fb+1024 -> ~ (fb+352<=x<fb+360) -> ~ (fb+384<=x<fb+392) -> Bytes.kept m m' x) ->
    (forall j, 0<=j<108 -> Bytes.kept m m' (shadow_of fb+j)) ->
    rw_cells segs m' (fb+352) [C8 first] -> rw_cells segs m' (fb+384) [C8 last] ->
    exists middle, LK.arm_slotA LR HP AI F fb R' d' s' m' c' sv 352 44 [C8 first; CB 24 middle; C8 last] sbs.
  Proof.
    intros ctx top fake len size count (fp & opened & (lo & mid & df) & rest & values & sh) grown closed stack data shadow dl sl.
    pose proof (LK.rw_cells_to_CBLK m _ _ values) as whole. rewrite size in whole.
    destruct (LK.rw_cells_CB_split3LK m (fb+352) 40 8 24 (cells_bytes cl) ltac:(lia) whole) as (_ & gap & _).
    set (middle := firstn 24 (skipn 8 (cells_bytes cl))) in *. exists middle.
    assert (gap' : rw_cells segs m' (fb+360) [CB 24 middle]).
    { replace (fb+360) with (fb+352+Z.of_nat 8) by lia. eapply Bytes.cells;[exact gap|].
      intros x loc. change (fb+352+8<=x<fb+352+8+24) in loc. apply data;lia. }
    assert (both : rw_cells segs m' (fb+352) [C8 first;CB 24 middle;C8 last]).
    { apply (proj2 (rw_cells_app segs m' (fb+352) [C8 first] [CB 24 middle;C8 last])). split;[exact dl|].
      change (rw_cells segs m' (fb+352+8) [CB 24 middle;C8 last]).
      replace (fb+352+8) with (fb+360) by lia.
      apply (proj2 (rw_cells_app segs m' (fb+360) [CB 24 middle] [C8 last])). split;[exact gap'|].
      replace (fb+360+Z.of_nat (cells_size [CB 24 middle])) with (fb+384) by (cbn;lia). exact sl. }
    split.
    - change (fpA (arm_ctxA F fb) R'). eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;
        [exact (actx_site_pushA F fb ctx fake)|exact closed|exact grown|exact fp].
    - split; [exact closed|]. split.
      + exists lo,mid. eapply Bytes.cells; [exact df|]. intros x loc. apply stack.
        assert (save_size : Z.of_nat (cells_size (CB 88 lo::C8 (wz fb)::C8 (wz fb)::CB 16 mid::map C8 sv))=224).
        { do 13 (destruct sv as [|? sv];[discriminate len|]);destruct sv;[reflexivity|discriminate len]. }
        rewrite save_size in loc. pose proof ctx as (_ & _ & _ & limit & high & _). unfold SAU_DS_FRAME in top. lia.
      + rewrite size,count in rest. rewrite count. change (Z.of_nat (cells_size [C8 first;CB 24 middle;C8 last])) with 40.
        split.
        * destruct rest as (header & (before & prefix) & (after & suffix) & spre & ssuf).
          split;[|split;[|split;[|split]]].
          -- eapply Bytes.cells;[exact header|]. intros x loc. change (fb<=x<fb+24) in loc. apply data;lia.
          -- exists before. eapply Bytes.cells;[exact prefix|]. intros x loc. change (fb+32<=x<fb+32+320) in loc;apply data;lia.
          -- exists after. eapply Bytes.cells;[exact suffix|]. intros x loc. change (fb+352+40<=x<fb+352+40+472) in loc;apply data;lia.
          -- eapply Bytes.cells;[exact spre|]. intros x loc. change (shadow_of fb<=x<shadow_of fb+44) in loc.
             replace x with (shadow_of fb+(x-shadow_of fb)) by lia. apply shadow;lia.
          -- eapply Bytes.cells;[exact ssuf|]. intros x loc. change (shadow_of fb+44+5<=x<shadow_of fb+44+5+59) in loc.
             replace x with (shadow_of fb+(x-shadow_of fb)) by lia. apply shadow;lia.
        * split;[exact both|]. eapply Bytes.cells;[exact sh|]. intros x loc.
          rewrite LK.cells_size_mapC1bLK,count in loc. replace x with (shadow_of fb+(x-shadow_of fb)) by lia. apply shadow;lia.
  Qed.
End Restore.
