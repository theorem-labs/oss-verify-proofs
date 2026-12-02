(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU A_sitesA A_zallocA A_wdwalkAW A_wdwalkA A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA LocalCursorA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hgetN_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Lookup.
Context {rc : runConstT}.
Variables (F : actxA) (FB : Z) (R : ExecF.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc).
Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 : word).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation save mem_ w := (A_wdwalkA.wd_frameW ra s0 s1 s2 s3 s4 s5 s6 s7 s8 sp mem_ w).
Definition hget_writes := [(V_A F+16,V_A F+24);(sp + -88,sp + -88 + 8);(sp + -96-64,sp + -96)].
Definition cursor := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d.

Lemma saved m1 m2 nw : V_A F + SAU_V_SIZE <= sp - 160 -> save m1 (wz 0) ->
  munch hget_writes m1 m2 -> wmono psegsAUS m1 m2 -> rw_cells psegsAUS m2 (sp + -88) [C8 nw] -> save m2 nw.
Proof.
  intros below (j & frame) moved mono word'. exists j. unfold A_wdsegA.wd_frameA in *.
  change (CB 8 j :: C8 (wz 0) :: ?r) with ([CB 8 j] ++ [C8 (wz 0)] ++ r) in frame.
  change (CB 8 j :: C8 nw :: ?r) with ([CB 8 j] ++ [C8 nw] ++ r).
  apply ABytes.rw_cells_app in frame as (before & frame). apply ABytes.rw_cells_app in frame as (_ & after).
  apply ABytes.rw_cells_app. split.
  - eapply rw_cells_transport; [exact before|exact moved|exact mono|].
    cbn [cells_size csize Nat.add hget_writes disjoint_from]. unfold SAU_V_SIZE in below. repeat split;lia.
  - apply ABytes.rw_cells_app. cbn [cells_size csize Nat.add]. replace (sp + -96 + Z.of_nat 8) with (sp + -88) by lia.
    split;[exact word'|]. cbn [cells_size csize Nat.add] in after. replace (sp + -88 + Z.of_nat 8) with (sp + -96 + Z.of_nat 8 + Z.of_nat 8) by lia.
    eapply rw_cells_transport; [exact after|exact moved|exact mono|].
    cbn [cells_size csize Nat.add hget_writes disjoint_from]. unfold SAU_V_SIZE in below. repeat split;lia.
Qed.

Lemma frames m1 m2 R' lo mid sv nw :
  actx_okA F -> ac_sp F = sp + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv = 13%nat ->
  MemInvAc LR HP AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m -> d_pc d <= d_fe d ->
  munch [(sp + -96,sp)] m m1 -> wmono psegsAUS m m1 -> save m1 (wz 0) ->
  munch hget_writes m1 m2 -> wmono psegsAUS m1 m2 -> rw_cells psegsAUS m2 (sp + -88) [C8 nw] ->
  MemInvAc LR HP AI G R' (sd_pc d cursor) s m2 (set_pc c cursor) ->
  save m2 nw /\ dframeA F FB lo mid sv m2 /\ dfkA FB m2 /\ presFA AI G (winArmSAU F FB) m m2.
Proof.
  intros ctx top fake length inv df fk pc moved1 mono1 saved1 moved2 mono2 word' inv2.
  pose proof inv as (LA & LBL & er & _ & _ & _ & _ & _ & heap & _).
  pose proof inv2 as (LA2 & LBL2 & er2 & vat & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _).
  pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
  pose proof (A_sitesA.zV_top AI G R s LA LBL m site heap) as bound.
  change (V_A F + SAU_V_SIZE <= ATOP) in bound.
  pose proof ctx as (_ & low & depth & _). unfold ARM_STACK_A,SAU_DS_FRAME in depth,top.
  split; [eapply saved;[lia|exact saved1|exact moved2|exact mono2|exact word']|].
  assert (wide : munch (LocalCursorA.writes F 160) m m2).
  { intros a outside'. rewrite (moved2 a), (moved1 a); [reflexivity| |];
      cbn [LocalCursorA.writes hget_writes outside] in *;repeat split;lia. }
  assert (next : d_pc d <= cursor <= d_fe d) by (unfold cursor;destruct (d_pc d <? d_fe d) eqn:E;[apply Z.ltb_lt in E|];lia).
  eapply (proj2 (LocalCursorA.advance LR HP AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
    ltac:(DriverAstrCallsAU.operation_frame) ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell])
    ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell]) F FB R d s m m2 c sv lo mid cursor 160
    ctx top fake length inv df fk ltac:(lia) next vat wide ltac:(intros a h; apply mono2,mono1,h) mi)).
Qed.
End Lookup.
