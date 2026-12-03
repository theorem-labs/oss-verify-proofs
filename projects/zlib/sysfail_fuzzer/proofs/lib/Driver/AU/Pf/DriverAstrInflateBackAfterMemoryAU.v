(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackInitFrameAU DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackReleaseAU DriverAstrInflateBackReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Image Cells Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import -(notations) ZIface InflateState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcMainKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackReleaseAU DriverAstrInflateBackReturnAU CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibRepAP A_zallocA ArmKeepKitSAU A_hinsPfA StreamInitStaticA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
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
Section Kept.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (la lbl:list (AsanCtrl.aptr*Z*Z)) (blk:AsanCtrl.aptr*Z*Z).
Local Abbreviation G := (arm_ctxA F fb).
Local Abbreviation sp := (ac_s1 F).
Local Abbreviation pv := (fb+544).
Local Abbreviation cp := (fb+688).
Local Abbreviation old := (M.LBa G la lbl).
Local Abbreviation plus := (M.LBa G la (blk::lbl)).
Local Abbreviation client := (Heap.aclient_addr (Heap.aci AI)).
Local Abbreviation hook := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA).
Definition agrees m m' a := m' (wa a)=m (wa a) /\ (wview psegsAUS m (wa a)<>None -> wview psegsAUS m' (wa a)<>None).
Lemma extend a : client old sp a -> client plus sp a.
Proof.
 apply Zc.aclient_addr_mono. unfold M.LBa;intros b member;apply in_app_or in member as [hb|fk];apply in_or_app;[left|right;exact fk].
 apply in_map_iff in hb as (v & <- & pos);apply in_map;repeat rewrite in_app_iff in *;cbn;tauto.
Qed.
Lemma fake_client a : fb<=a<fb+1024 -> client old sp a.
Proof.
 intro loc;right;right;left;exists (ds_fkblkA fb);split;[apply M.In_LBa_fk;left;reflexivity|exact loc].
Qed.
Variables (bm:N->option (AsanCtrl.aptr*Z*Z)) (ist:inflate_state) (win:Z).
Variables (R:footprint) (state:PStateA) (m0 mi md me mx:mem).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=sp+SAU_DS_FRAME) (fake:Block.ablk fb (fb+1024))
 (heap:Heap.AHEAP AI (ac_L F) R (psa_m state) plus md)
 (win_none:is_window_blk ist=None) (map_self:bm (is_self_blk ist)=Some blk)
 (wi:exists b,In b la /\ ab3_addr b+16=win /\ ab3_size b=32784)
 (decoder:forall a,0<=a<2^64 -> client plus sp a -> ~Stream.zbXA bm pv cp win ist a -> agrees md me a)
 (release:forall a,0<=a<2^64 -> client old sp a -> ~(pv+56<=a<pv+64) -> agrees me mx a).
Lemma native_keeps a : 0<=a<2^64 -> client old sp a -> ~(pv<=a<pv+112) -> ~(cp<=a<cp+48) ->
 ~(win<=a<win+Stream.WIN_A) -> agrees md mx a.
Proof.
 intros valid client' ss cc ww.
 pose proof ctx as (_ & low & depth & _);unfold ARM_STACK_A in depth;unfold SAU_DS_FRAME in top.
 destruct (decoder a valid (extend a client') (Rel.writes G R (psa_m state) md la lbl blk bm ist pv cp win sp a heap ltac:(lia) win_none map_self client' ss cc ww)) as [de dw].
 destruct (release a valid client' ltac:(lia)) as [re rw]. split;[congruence|auto].
Qed.
Lemma clients R0 d s c er :
 M.MemInvAo LR HP AI G R0 d s m0 c la lbl er ->
 (forall a,0<=a<2^64 -> client old sp a -> ~(L.fp_strmA pv a \/ hook a) -> agrees m0 mi a) ->
 munch [(sp-2224,sp);(pv,fb+736)] mi md -> wmono psegsAUS mi md ->
 Ret.client F fb R0 d s m0 c la lbl er (fun a=>win<=a<win+Stream.WIN_A) mx.
Proof.
 intros inv init stores mono;split;[exact inv|]. intros a valid owned away off local_away.
 destruct (native_keeps a valid owned ltac:(lia) ltac:(lia) away) as [native nwrite].
 destruct (init a valid owned ltac:(unfold L.fp_strmA;tauto || intuition lia)) as [initial iwrite].
 pose proof ctx as (_ & low & depth & _);unfold ARM_STACK_A in depth;unfold SAU_DS_FRAME in top.
 pose proof (Fresh.client_lo AI _ _ _ _ _ _ _ heap (extend _ owned)) as loc.
 assert (saved:md (wa a)=mi (wa a)).
 { apply stores;rewrite wa_unsigned by exact valid;cbn [outside];intuition lia. }
 split;[congruence|intros live;exact (nwrite (mono _ (iwrite live)))].
Qed.
Lemma image_cells (d:dstate AsanCtrl.aptr zt zobj) : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT md d -> aef_cells psegsAUS PAEF_BLOCK PAEF_EXT mx d.
Proof.
 intro base;pose proof (Block.ablk_lin _ _ fake) as (fblo & _).
 destruct wi as ([[p ba] n] & here & eqn & sz). change (ba+16=win) in eqn;change (n=32784) in sz.
 assert (live:In (to_ablock (p,ba,n)) plus) by (apply M.In_LBa_l;apply in_or_app;right;apply in_or_app;left;exact here).
 pose proof (Heap.AI_block_bounds AI _ _ _ _ _ _ heap live) as (wlo & _);change (Block.AIMG_HI<=ba) in wlo;unfold Block.AIMG_HI in wlo,fblo.
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamInitStaticA.hook_clients) as (_ & (iv1 & in1 & lo1 & hi1) & (iv2 & in2 & lo2 & hi2)).
 assert (restore:forall addr cs iv,rw_cells psegsAUS md addr cs -> In iv (Heap.aci AI) ->
   fst iv<=addr -> addr+Z.of_nat(cells_size cs)<=snd iv -> rw_cells psegsAUS mx addr cs).
 { intros addr cs iv cells inc lo hi. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact cells|].
   intros a loc;pose proof (Heap.AI_aci_img AI iv inc) as high;pose proof (Heap.AI_aci_lo AI iv inc) as low.
   unfold Block.AIMG_HI in high. refine (proj1 (native_keeps a ltac:(lia) _ ltac:(lia) ltac:(lia) ltac:(unfold Stream.WIN_A;lia))).
   right;left;exists iv;split;[exact inc|lia]. }
 destruct base as (x & y & z & pad & len & ext).
 split;[apply (restore _ _ iv1 x in1);cbn;lia|]. split;[apply (restore _ _ iv1 y in1);cbn;lia|].
 split;[apply (restore _ _ iv1 z in1);cbn;lia|]. exists pad;split;[exact len|].
 apply (restore _ _ iv2 ext in2);[lia|change (PAEF_EXT+4096<=snd iv2);exact hi2].
Qed.
End Kept.
