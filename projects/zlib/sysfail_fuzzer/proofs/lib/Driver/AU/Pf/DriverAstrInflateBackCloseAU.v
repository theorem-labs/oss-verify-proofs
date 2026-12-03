(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackLibraryAU DriverAstrInflateBackLocalStateAU DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackReleaseAU DriverAstrInflateBackReturnAU DriverAstrInflateBackStoreAU DriverAstrInflateBackWindowLibraryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Image Cells Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InitBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA AcquireMemoryA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AFpZone ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ibiwStmt A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackSetupAU DriverAstrInflateBackLocalStateAU
 DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackStoreAU DriverAstrInflateBackReturnAU DriverAstrInflateBackLibraryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackReleaseAU DriverAstrInflateBackWindowLibraryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AFpZoneSAU ArmFrameKitSA A_hinsPfA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
Import ListNotations.
Local Open Scope Z_scope.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module B := DriverAstrInflateBackFrameAU.
Module N := DriverAstrInflateBackNativeFrameAU.
Module Ret := DriverAstrInflateBackReturnAU.
Module Lib := DriverAstrInflateBackLibraryAU.
Module L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Blocks := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.

Section CloseDriver.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (sv:list word).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME) (block:Blocks.ablk fb (fb+1024)) (len:length sv=13%nat).
Local Abbreviation G := (arm_ctxA F fb).
Local Abbreviation sp := (ac_s1 F).
Lemma close R Rx d s sx m mx c la lbl er old final la0 p ba b3 b2 b1 w tick :
 B.frame F fb R d s m c sv old 0 -> cells_size old=192%nat -> cells_size final=192%nat ->
 rw_cells psegsAUS mx (fb+544) final -> dinv d -> d_alloc_n d<=tick<=d_alloc_n d+1 -> d_alloc_n d+1<2^31 ->
 la=la0++[(p,ba,32784);b3;b2;b1] ->
 Ret.client F fb R d s m c la lbl er (fun a=>ba+16<=a<ba+16+32768) mx ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx ->
 H.AHEAP AI (ac_L F) Rx (psa_m sx) (M.LBa G la lbl) mx -> psa_so sx=psa_so s ->
 mem_inv psegsAUS mx -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mx -> stk psegsAUS mx (ac_lo F) sp ->
 aef_cells psegsAUS PAEF_BLOCK PAEF_EXT mx (sd_alloc_n d tick) ->
 rw_cells psegsAUS mx (ba+16) [CB 32768 (to_bytes (arr_slice w 0 32768))] ->
 arr_len w=32768 -> (forall j,0<=arr_get w j<256) ->
 let dout:=sd_t (sd_alloc_n d tick) (DslZlibS.zt_set_win (d_t d) w) in
 dinv dout /\ mfSA 1 d dout /\ B.frame F fb Rx dout sx mx c sv final 0 /\ presFA AI G (winArmSAU F fb) m mx.
Proof.
 intros slot os fs written valid ticks room layout keep fp heap io mi rt stk0 ef wc wl wb dout.
 set (base:=sd_alloc_n d tick) in *.
 assert (form:base=sd_alloc_n (sd_blocks d ([]++d_blocks d)) (d_alloc_n base)) by (destruct d;reflexivity).
 pose proof (InitBlocks.valid d base [] 1 valid room form ticks ltac:(contradiction) ltac:(constructor)) as base_ok.
 pose proof keep as (orig & saved);pose proof orig as (_ & rel & _).
 pose proof (InitBlocks.relation d base [] form HP (ac_pay F) (ac_cfg F) c rel) as relation.
 assert (lib:DriverAstrInflateBackReleaseAU.with_window w mx base (pws c) la lbl).
 { unfold DriverAstrInflateBackReleaseAU.with_window.
   pose proof (DriverAstrInflateBackWindowLibraryAU.library F fb R Rx s sx d m mx c la lbl er la0 p ba b3 b2 b1 w
        block layout keep heap wc wl wb) as from.
   eapply DriverAstrRepAU.vm;[exact from|reflexivity ..]. }
 assert (win_in:In (p,ba,32784) (M.lib_arenaA la)).
 { unfold M.lib_arenaA;rewrite layout,length_app;cbn [length]. replace (length la0+4-3)%nat with (length la0+1)%nat by lia.
   rewrite firstn_app,firstn_all2 by lia;replace (length la0+1-length la0)%nat with 1%nat by lia.
   apply in_or_app;right;left;reflexivity. }
 destruct (Ret.close F fb sv ctx top block len (DriverAstrInflateBackReleaseAU.with_window w) R Rx d base s sx m mx c la lbl [] er
   (fun a=>ba+16<=a<ba+16+32768) old final 0 slot os fs written keep
   ltac:(intros a h;exists (p,ba,32784);split;[exact win_in|change (ba+16<=a<ba+16+32768) in h;change (ba+16<=a<ba+32784);lia]) fp heap io ef mi rt stk0 relation
   (di_wf _ base_ok) eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl lib) as (opened & pres & middle & tight).
 assert (finish:MemInvAc LR HP AI G Rx dout sx mx c).
 { exists la,lbl,er;exact (DriverAstrInflateBackReleaseAU.update G Rx base sx mx c la lbl er w opened). }
 pose proof slot as (before & orig_mc & (lo & mid & regs) & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F fb ctx block) as (site & _).
 assert (fp':fpA F Rx) by (change (fpA G Rx);eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact orig_mc|exact fp|exact before]).
 assert (real:dframeA F fb lo mid sv mx).
 { pose proof ctx as (_ & bottom & depth & ceil & max & _). pose proof (@ATOP_lo rc) as amin;unfold ARM_STACK_A in depth;unfold SAU_DS_FRAME in top.
   pose proof (Blocks.ablk_lin _ _ block) as (_ & _ & fhi & _).
   assert (whi:ba+32784<=ATOP).
   { pose proof (M.In_lib_arenaA _ _ win_in) as within.
     assert (here:In (to_ablock (p,ba,32784)) (M.LBa G la lbl)) by (apply M.In_LBa_l;apply in_or_app;right;apply in_or_app;left;exact within).
     exact (proj2 (proj2 (H.AI_block_bounds AI _ _ _ _ _ _ heap here))). }
   unfold dframeA in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact regs|].
   intros a range;assert (registers:forall xs:list word,cells_size (map C8 xs)=(8*length xs)%nat)
     by (intro xs;induction xs as [|x xs ih];[reflexivity|change (8+cells_size (map C8 xs)=8*S (length xs))%nat;lia]).
   change (sp<=a<sp+Z.of_nat (120+cells_size (map C8 sv))) in range;rewrite registers,len in range;change (sp<=a<sp+224) in range.
   assert (client:H.aclient_addr (H.aci AI) (M.LBa G la lbl) sp a) by (left;change (sp<=a<2^47);lia).
   refine (proj1 (saved a ltac:(lia) client _ _ ltac:(lia))).
   { change (~(ba+16<=a<ba+16+32768));lia. }
   change (~(PAEF_BLOCK+8<=a<PAEF_BLOCK+12 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_n<=a<OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_n+4));unfold PAEF_BLOCK in *;lia. }
 split;[destruct base_ok as [wf live arena handles bytes ids];constructor;[destruct wf;constructor;assumption|assumption ..]|].
 split;[pose proof (InitBlocks.frame d base [] 1 valid form ticks) as mfb;destruct mfb;constructor;assumption|].
 split;[|exact pres].
 eapply (DriverAstrInflateBackLocalStateAU.vm_frame F fb ctx block R Rx d dout s sx (DriverAstrInflateBackStoreAU.local_memory fb m mx) mx c c sv final 0 fs middle fp' finish (ex_intro _ lo (ex_intro _ mid real))).
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact tight];intros a contra;contradiction.
Qed.
End CloseDriver.
