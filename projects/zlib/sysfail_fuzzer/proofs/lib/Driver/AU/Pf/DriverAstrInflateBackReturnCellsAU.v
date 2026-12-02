(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackAfterMemoryAU DriverAstrInflateBackFrameAU DriverAstrInflateBackInitFrameAU DriverAstrInflateBackLocalStateAU DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackReleaseAU DriverAstrInflateBackReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Image Cells Frame RunConst Walk ZBridge Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
Import -(notations) ZIface InflateState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcMainKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackReleaseAU DriverAstrInflateBackReturnAU DriverAstrInflateBackAfterMemoryAU DriverAstrInflateBackLocalStateAU CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibRepAP A_zallocA ArmKeepKitSAU A_hinsPfA StreamInitStaticA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ibiwStmt A_i2wStmt InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackSetupAU DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackInitFrameAU DriverAstrInflateBackPendingAU.
Import ListNotations.
Local Open Scope Z_scope.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module B := DriverAstrInflateBackFrameAU.
Module N := DriverAstrInflateBackNativeFrameAU.
Module K := DriverAstrInflateBackInitFrameAU.
Module Init := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ibiwStmt.
Module Stream := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackStmtA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation wz := (Z_to_bv 64).
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Fresh := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.
Module Rel := DriverAstrInflateBackReleaseAU.
Module Ret := DriverAstrInflateBackReturnAU.
Module Zc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcMainKitA.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Keep := DriverAstrInflateBackAfterMemoryAU.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.
Section Cells.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (la lbl:list (AsanCtrl.aptr*Z*Z)) (blk:AsanCtrl.aptr*Z*Z).
Local Abbreviation G := (arm_ctxA F fb).
Local Abbreviation sp := (ac_s1 F).
Local Abbreviation pv := (fb+544).
Local Abbreviation cp := (fb+688).
Local Abbreviation old := (M.LBa G la lbl).
Local Abbreviation plus := (M.LBa G la (blk::lbl)).
Local Abbreviation client := (Heap.aclient_addr (Heap.aci AI)).
Variables (bm:N->option (AsanCtrl.aptr*Z*Z)) (ist:inflate_state) (win:Z).
Variables (R:footprint) (state:PStateA) (md me mx:mem).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=sp+SAU_DS_FRAME) (fake:Block.ablk fb (fb+1024))
 (heap:Heap.AHEAP AI (ac_L F) R (psa_m state) plus md)
 (win_none:is_window_blk ist=None) (map_self:bm (is_self_blk ist)=Some blk)
 (wi:exists p a,In (p,a,32784) la /\ a+16=win)
 (decoder:forall a,0<=a<2^64 -> client plus sp a -> ~Stream.zbXA bm pv cp win ist a -> Keep.agrees md me a)
 (release:forall a,0<=a<2^64 -> client old sp a -> ~(pv+56<=a<pv+64) -> Keep.agrees me mx a).
Lemma geometry : Block.ablk (win-16) (win-16+32784) /\ (win+32768<=fb \/ fb+1024<=win).
Proof.
 destruct wi as (p & ba & here & <-).
 assert (live:In (to_ablock (p,ba,32784)) plus) by (apply M.In_LBa_l;apply in_or_app;right;apply in_or_app;left;exact here).
 pose proof (Heap.AI_block AI _ _ _ _ _ _ _ _ heap live) as (_ & (bl & _) & _).
 assert (foreign:In (ds_fkblkA fb) plus) by (apply M.In_LBa_fk;left;reflexivity).
 pose proof (Heap.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap live foreign ltac:(discriminate)) as apart.
 change (ba+32784<=fb \/ fb+1024<=ba) in apart;replace (ba+16-16) with ba by lia;split;[exact bl|lia].
Qed.
Lemma shadow : fb mod 8=0 -> shz0 psegsAUS md pv Stream.ZSTRM_SIZE_BA -> shz0 psegsAUS me pv Stream.ZSTRM_SIZE_BA.
Proof.
 intros align base;pose proof ctx as (_ & low & depth & _);unfold ARM_STACK_A in depth;unfold SAU_DS_FRAME in top.
 pose proof (Block.ablk_lin _ _ fake) as (_ & nonnegative & _ & limit).
 pose proof geometry as (window & _). pose proof (@ATOP_hi rc) as atop.
 unfold shz0,u8ro in *. eapply Fresh.bytes_at_keep;[exact base|]. intros i lim;rewrite repeat_length in lim.
 assert (iok:0<=Z.of_nat i<14).
 { replace (nshz pv Stream.ZSTRM_SIZE_BA) with 14%nat in lim;[lia|].
   apply Nat2Z.inj;rewrite nshz_val by (unfold Stream.ZSTRM_SIZE_BA;lia);unfold Stream.ZSTRM_SIZE_BA;Z.div_mod_to_equations;lia. }
 set (x:=pv+8*Z.of_nat i). assert (inframe:fb<=x<fb+1024) by (unfold x;lia).
 assert (loc:shadow_of pv+Z.of_nat i=shadow_of x) by (unfold x;rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
 assert (shc:client old sp (shadow_of x)).
 { right;right;right;exists x;split;[right;right;exists SAU_DS_FKC,fb,1024;split;[apply M.In_LBa_fk;left;reflexivity|exact inframe]|].
   symmetry;apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shad_shadow_of. }
 assert (away:~(fb<=shadow_of x<fb+1024) /\ ~(win<=shadow_of x<win+32768)).
 { clear - inframe fake window atop. rewrite !shadow_of_div;unfold Block.ablk,Block.AIMG_HI,Block.KLS,SHB,ATOP_MAX in *;Z.div_mod_to_equations;lia. }
 rewrite loc. unfold mrd. 
 assert (valid:0<=shadow_of x<2^64) by (rewrite shadow_of_div;unfold SHB;Z.div_mod_to_equations;lia).
 pose proof (Rel.writes G R (psa_m state) md la lbl blk bm ist pv cp win sp (shadow_of x) heap ltac:(lia)
  win_none map_self shc ltac:(lia) ltac:(lia) (proj2 away)) as untouched.
 pose proof (proj1 (decoder _ valid (Keep.extend F fb la lbl blk _ shc) untouched)) as same;rewrite same;reflexivity.
Qed.
Lemma finish input ic out pad S j1 j2 gap w :
 rw_cells psegsAUS md (fb+656) [CB 32 gap] ->
 rw_cells psegsAUS me pv (Stream.zstrm_back_cellsA j1 S j2) ->
 rw_cells psegsAUS me cp (Stream.ibctx_cellsA input ic out pad) ->
 rw_cells psegsAUS me win [CB 32768 (to_bytes (arr_slice w 0 Stream.WIN_A))] ->
 rw_cells psegsAUS mx (pv+56) [C8 (wz 0)] ->
 rw_cells psegsAUS mx pv (Stream.zstrm_back_cellsA j1 0 j2++[CB 32 gap]++Stream.ibctx_cellsA input ic out pad) /\
 rw_cells psegsAUS mx win [CB 32768 (to_bytes (arr_slice w 0 Stream.WIN_A))].
Proof.
 intros middle stream callback window erased.
 pose proof (Block.ablk_lin _ _ fake) as (_ & fpos & _ & fhi).
 pose proof geometry as (wb & apart);pose proof (Block.ablk_lin _ _ wb) as (_ & wpos & _ & whi).
 assert (cell:forall addr cs,rw_cells psegsAUS me addr cs -> fb<=addr -> addr+Z.of_nat(cells_size cs)<=fb+1024 ->
   (addr+Z.of_nat(cells_size cs)<=pv+56 \/ pv+64<=addr) -> rw_cells psegsAUS mx addr cs).
 { intros addr cs h lo hi apart'. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact h|].
   intros a loc;exact (proj1 (release a ltac:(lia) (Keep.fake_client F fb la lbl a ltac:(lia)) ltac:(lia))). }
 split.
 - apply (DriverAstrInflateBackLocalStateAU.join fb mx (Stream.zstrm_back_cellsA j1 0 j2) gap (Stream.ibctx_cellsA input ic out pad) eq_refl).
   + change (rw_cells psegsAUS me pv ([CB 56 j1]++[C8 (wz S)]++[C8 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook);C8 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook);C8 (wz 0);CB 24 j2])) in stream.
     apply (proj1 (AB.rw_cells_app _ _ _ _ _)) in stream as [first rest].
     apply (proj1 (AB.rw_cells_app _ _ _ _ _)) in rest as [_ last].
     change (rw_cells psegsAUS mx pv ([CB 56 j1]++[C8 (wz 0)]++[C8 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook);C8 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook);C8 (wz 0);CB 24 j2])).
     apply (proj2 (AB.rw_cells_app _ _ _ _ _));split;[eapply cell;[exact first|lia|cbn;lia|left;cbn;lia]|].
     apply (proj2 (AB.rw_cells_app _ _ _ _ _));split;[exact erased|eapply cell;[exact last|cbn;lia|cbn;lia|right;cbn;lia]].
   + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact middle|].
     intros a loc;change (fb+656<=a<fb+656+32) in loc.
     refine (proj1 (Keep.native_keeps F fb la lbl blk bm ist win R state md me mx ctx top heap win_none map_self decoder release a ltac:(lia)
        (Keep.fake_client F fb la lbl a ltac:(lia)) ltac:(lia) ltac:(lia) ltac:(unfold Stream.WIN_A;lia))).
   + eapply cell;[exact callback|lia|change (cp+48<=fb+1024);lia|right;lia].
 - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact window|]. intros a loc.
   change (win<=a<win+32768) in loc. destruct wi as (p & ba & inb & eqn).
   refine (proj1 (release a ltac:(lia) _ ltac:(lia))). right;right;left;exists (to_ablock (p,ba,32784));split.
   + apply M.In_LBa_l;apply in_or_app;right;apply in_or_app;left;exact inb.
   + change (ba<=a<ba+32784);lia.
Qed.
End Cells.
