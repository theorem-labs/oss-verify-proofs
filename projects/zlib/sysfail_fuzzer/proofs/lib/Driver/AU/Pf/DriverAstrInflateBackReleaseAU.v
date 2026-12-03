(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackInitFrameAU DriverAstrInflateBackNativeFrameAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibRepAP A_zallocA.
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
Section Release.
Context {rc:runConstT}.
Local Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
Definition with_window w m (d:DS) ps la lbl := LR m (sd_t d (zt_set_win (d_t d) w)) ps la lbl.
Lemma update F R d s m c la lbl er w :
 M.MemInvAo (with_window w) HP AI F R d s m c la lbl er ->
 M.MemInvAo LR HP AI F R (sd_t d (zt_set_win (d_t d) w)) s m c la lbl er.
Proof.
 intros (v & rel & wf & chain & scratch & heap & lib & rest).
 split;[exact v|]. split;[exact rel|]. split;[destruct wf;constructor;assumption|].
 exact (conj chain (conj scratch (conj heap (conj lib rest)))).
Qed.
Lemma singleton (d:DS) old lbl nb nl ist S win m :
 d_blocks d=nb++old -> L.lbl_relA nb nl -> Permutation (map fst nb) (L.inf_blksA ist) ->
 Stream.brep_infA m (L.bmapA (d_blocks d) (nl++lbl)) S win ist ->
 exists xy blk, nb=[(is_self_blk ist,xy)] /\ nl=[blk] /\
 L.bmapA (d_blocks d) (nl++lbl) (is_self_blk ist)=Some blk /\
 L.lremA (is_self_blk ist) (d_blocks d) (nl++lbl)=lbl /\
 blk_remove (is_self_blk ist) (d_blocks d)=old.
Proof.
 intros bl labels perm ((blk & mapped & _ & _) & window & _).
 unfold L.inf_blksA in perm. rewrite window in perm. cbn [L.oblkA] in perm.
 apply Permutation_sym,Permutation_length_1_inv in perm.
 destruct nb as [|[n xy] [|nx nb]];cbn in perm;try discriminate.
 injection perm as ->. destruct xy as [px nx]. rewrite bl in mapped. destruct nl as [|y nl];[destruct labels|].
 destruct labels as (_ & _ & tail). destruct nl as [|z nl];[|destruct tail].
 cbn [L.bmapA app] in mapped. rewrite N.eqb_refl in mapped. injection mapped as ->.
 exists (px,nx),blk;split;[reflexivity|]. split;[reflexivity|]. rewrite bl;cbn [app L.bmapA L.lremA blk_remove];rewrite N.eqb_refl.
 exact (conj eq_refl (conj eq_refl eq_refl)).
Qed.
Lemma cons_heap F R st m la lbl blk :
 Heap.AHEAP AI (ac_L F) R st (M.LBa F la (blk::lbl)) m ->
 Heap.AHEAP AI (ac_L F) R st (to_ablock blk::M.LBa F la lbl) m.
Proof.
 intros h;eapply Heap.AI_perm;[|exact h].
 replace (M.LBa F la (blk::lbl)) with (map to_ablock (ac_lb F++la)++to_ablock blk::(map to_ablock lbl++ac_fk F))
    by (unfold M.LBa;rewrite !map_app,<-!app_assoc;reflexivity).
 replace (M.LBa F la lbl) with (map to_ablock (ac_lb F++la)++(map to_ablock lbl++ac_fk F))
    by (unfold M.LBa;rewrite !map_app,<-!app_assoc;reflexivity).
 apply Permutation_sym,Permutation_middle.
Qed.
Lemma writes F R st m la lbl blk bm ist pv cp win sp a :
 Heap.AHEAP AI (ac_L F) R st (M.LBa F la (blk::lbl)) m -> ATOP<=sp ->
 is_window_blk ist=None -> bm (is_self_blk ist)=Some blk ->
 Heap.aclient_addr (Heap.aci AI) (M.LBa F la lbl) sp a ->
 ~(pv<=a<pv+112) -> ~(cp<=a<cp+48) -> ~(win<=a<win+Stream.WIN_A) ->
 ~ Stream.zbXA bm pv cp win ist a.
Proof.
 intros heap high window mapped client stream cb away [hs|[hc|[hw|(id & b & used & atb & hit)]]].
 - exact (stream hs).
 - exact (cb hc).
 - exact (away hw).
 - unfold L.inf_blksA in used;rewrite window in used;destruct used as [<-|[]].
   rewrite mapped in atb;injection atb as <-.
   pose proof (cons_heap F R st m la lbl blk heap) as hp. destruct blk as [[p base] n].
   change (base<=a<base+n) in hit.
   pose proof (Heap.AI_block_bounds AI _ _ _ _ _ _ hp (or_introl eq_refl)) as (_ & _ & bound).
   change (base+n<=ATOP) in bound.
   exact (Fresh.blk_not_client AI _ _ _ _ _ p base n sp a hp hit ltac:(lia) client).
Qed.
End Release.
