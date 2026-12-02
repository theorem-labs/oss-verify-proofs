(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInfFilingAU DriverAstrInfResultAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU DriverAstrWantSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_wantinfWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantSlotA.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfFilingA InfResultA InfSavedA A_hsiteS A_hinsPfA
  A_wantinfWA SpillFrameAU AFpZoneSAU PendingStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Exit.
Context {rc:runConstT}.
Variable out:bool.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc).
Variables (LA LBL:list (AsanCtrl.aptr*Z*Z)) (er:word) (nb:list (N*(AsanCtrl.aptr*Z))).
Variables (z:ZIface.zstrm) (ds:InflateState.inflate_state) (q wb:Z).
Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 nw:word) (lo mid:list BvBase.byte) (sv:list word).
#[local] Abbreviation arg := (DriverAstrWantSlotAU.address F out).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation n := (wb+64).
#[local] Abbreviation o := (ZO_inf z ds).
#[local] Abbreviation rep := (DriverAstrStreamLawsAU.pending o q n nb).
#[local] Abbreviation frame := (InfSavedA.complete FB ra s0 s1 s2 s3 s4 s5 nw lo mid sv).
#[local] Abbreviation finished := (DriverAstrInfResultAU.post_at F FB ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo mid sv out 15 R d m).
Theorem return_slot slot after s' R' ms' : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  MemInvAo rep HP AI G R d s m c LA LBL er -> dfkA FB m -> 0<q<2^64 -> 0<=n<2^64 ->
  DriverAstrInfFilingAU.post F FB R d m LA frame z ds arg q wb s6 s7 s8 s9 s10 s11 (slot,after) s' R' ms' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R' (mret (Some (slot,n,z,ds),after)) s' finished ms'.
Proof.
  intros ctx top fake len fp inv fk ptr num (grown & ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & m' & dk & c' &
    -> & f0 & closed & cells & pres & chosen & killed & dk_ok & new_handle & di & _ & small & target).
  pose proof ctx as (_ & floor & depth & high & max & _ & _ & ceiling & _ & _ & _ & _ & _ & _ & vr & lower & _).
  unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top. pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
  pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
  pose proof closed as (la & lb & err & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & stk0 & _).
  pose proof inv as (_ & _ & wf & _).
  assert (old:MemInvAc rep HP AI G R d s m c) by (apply MemInvAc_iff;now exists LA,LBL,er).
  assert (fp':fpA F R') by (change (fpA G R');eapply AFpZoneSAU.fpA_fpk_minvc;[exact site|exact old|exact grown|exact fp]).
  pose proof fp' as (stkr & _).
  destruct (proj1 (InfSavedA.cells F FB ra s0 s1 s2 s3 s4 s5 nw lo mid sv m') cells) as (save & frame').
  assert (fk':dfkA FB m').
  { eapply (SpillFrameAU.dfkA_presSA AI F FB);[eapply (proj2 (arm_fb_apartSA rep HP AI F FB R d s m c LA LBL er ctx inv))| |exact fk|exact pres].
    exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ fake))). }
  assert (budget:mfSA 15 d after).
  { rewrite new_handle. eapply FilingModel.filed;[pose proof (vw_cur _ wf);lia|].
    replace (FilingModel.cursor d) with (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA d)) by (unfold FilingModel.cursor,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA;destruct (d_fe d<=?d_pc d);reflexivity).
    exact killed. }
  assert (handle:DriverAstrInfResultAU.handle (Some (slot,n,z,ds)) q after c').
  { cbn [DriverAstrInfResultAU.handle]. split;[exact ptr|]. split;[exact small|]. split;[exact num|]. split;[|exact target].
    rewrite new_handle. change (nthN slot (set_nthN slot (d_h dk) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.hput_eA 4 o n)) h_empty=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.hput_eA 4 o n).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.nthN_set_nthN_sameA. rewrite (vw_h_len _ (di_wf _ dk_ok));lia. }
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret.
  assert (below:stk psegsAUS m' (ac_lo F) (sp + -64)) by (apply (proj1 (stk_split psegsAUS m' (ac_lo F) (sp + -64) (ac_sp F) stk0 ltac:(lia)))).
  assert (kept:presFA AI G (winArmSAU F FB) m m') by (eapply ASpPresSAU.presFA_weaken;[exact pres|intros x inside;right;exact inside]).
  replace (ret_pc (wz A_wantinfWA.A_WI_RET_HPUT)) with (wz A_wantinfWA.A_WI_RET_HPUT) by (apply bv_eq;vm_compute;reflexivity).
  destruct out.
  - destruct (DriverAstrWantSlotAU.cell F FB R' after s' m' c' lo mid sv ctx top fp' closed frame') as (w & align & word' & shadow & cell_r & shadow_r).
    eapply (A_wantinfWA.wi_putNA R' ra (wz (ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc sp (V_A F) (sp+112) (ac_lo F)); first
      [exact save|solve [lia]|exact mi|exact below|exact align|exact word'|exact shadow|exact cell_r|exact shadow_r|solve [unfold zu64;lia]|solve [eapply ExecF.rng_sub';[exact stkr|lia]]|idtac].
    { unfold shz0. rewrite A_wantinfWA.wi_nshz8 by lia;exact shadow. }
    intros m2 mu mono mi2 written _. destruct (DriverAstrWantSlotAU.write F FB R' after s' m' c' lo mid sv n m2 ctx top fake len fp' closed frame' fk' mu mono mi2 written) as (inv2 & drv2 & fk2 & step).
    unfold DriverAstrInfResultAU.post_at. split;[exact grown|]. exists q,c',m2,fc. split;[do 15 eexists;reflexivity|].
    cbn [fst snd DriverAstrInfResultAU.number]. repeat first [assumption|split;[assumption|]|split;[eapply ASpPresSAU.presFA_trans;[exact kept|exact step]|]].
  - eapply (A_wantinfWA.wi_put0A R' ra (wz (ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc sp (V_A F) 0 (ac_lo F));
      first [exact save|solve [lia]|exact mi|exact below|reflexivity|solve [unfold zu64;lia]|solve [eapply ExecF.rng_sub';[exact stkr|lia]]|idtac].
    intros _. unfold DriverAstrInfResultAU.post_at. split;[exact grown|]. exists q,c',m',fc. split;[do 15 eexists;reflexivity|].
    cbn [fst snd DriverAstrInfResultAU.number DriverAstrWantSlotAU.frame]. repeat first [assumption|split;[assumption|]].
Qed.
End Exit.
