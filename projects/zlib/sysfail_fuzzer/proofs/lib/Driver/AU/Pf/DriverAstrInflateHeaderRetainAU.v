(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU DriverAstrInflateHeaderScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_sitesA ArmKeepKitSAU A_zallocA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation block := (aptrA*Z*Z)%type.

Section Preserved.
 Context {rc:runConstT}.
 Variables (F:actxA) (R:footprint) (s:PStateA) (LA LBL:list block) (m mx:mem) (sp:Z).
 Hypotheses (ctx:actx_siteA F) (heap:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F LA LBL) m)
  (bound:ac_lo F<=sp) (keep:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.zpresA AI (LBa F LA LBL) sp (V_A F) m mx).
 Lemma zeros pre : incl pre LA -> DriverAstrInflateHeaderScopeAU.cleared m pre -> DriverAstrInflateHeaderScopeAU.cleared mx pre.
 Proof.
   intros inside original p a n member. pose proof (original _ _ _ member) as data.
   assert (live:In (p,a,n) (ac_lb F++LA++LBL)) by (apply in_or_app;right;apply in_or_app;left;exact (inside _ member)).
   pose proof (blkA_range AI _ _ _ _ _ _ _ _ heap live) as (_ & nn & _).
   eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep;[exact data|]. intros x range.
   eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zkeep_blk AI F R s LA LBL sp m mx ctx heap keep (p,a,n));[exact live|].
   change (a<=x<a+n). cbn [cells_size csize] in range. destruct (Z_lt_ge_dec n 16);[replace (Z.to_nat(n-16)) with 0%nat in range by lia;cbn in range;lia|lia].
 Qed.
 Definition raw a := mx (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS mx (Mem.wa a)<>None).
 Lemma library (d:DS) ps base Rx sx LBx :
   (forall b a,In b (ac_lb F++base++LBL) -> ab3_addr b<=a<ab3_addr b+ab3_size b -> raw a) ->
   (forall a,A_DSLC_LO<=a<A_DSLC_HI -> raw a) -> incl base LA -> LR m d ps base LBL -> arena_blocks_ofA d base ->
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) Rx sx LBx mx -> incl (LBa F LA LBL) LBx -> LR mx d ps base LBL.
 Proof.
   intros blockraw staticraw subset original mapped heapx grown.
   apply (DriverAstrRepAU.frame m mx d ps base LBL original);[|exact mapped].
   intros a range [ (b & member & pos) | [ (b & member & pos) | [static|(x & access & ->)]]].
   - apply (blockraw b);[apply in_or_app;right;apply in_or_app;now right|exact pos].
   - apply (blockraw b);[apply in_or_app;right;apply in_or_app;left;now apply In_lib_arenaA|exact pos].
   - exact (staticraw a static).
   - assert (blockat:exists b, In b (ac_lb F++LA++LBL) /\ ab3_addr b<=x<ab3_addr b+ab3_size b).
     { destruct access as [(b & member & pos)|(b & member & pos)];exists b;split;try exact pos;apply in_or_app;right;apply in_or_app.
       - now right.
       - left;apply subset;now apply In_lib_arenaA. }
     destruct blockat as ([[p b] n] & member & pos). pose proof (In_LBa_l F LA LBL _ member) as live.
     destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p b n x heap live heapx (grown _ live) pos) as (eq & writable).
     now split.
 Qed.

 Lemma baseline (d:DS) ps base Rx sx LBx :
   incl base LA -> LR m d ps base LBL -> arena_blocks_ofA d base ->
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) Rx sx LBx mx -> incl (LBa F LA LBL) LBx -> LR mx d ps base LBL.
 Proof.
   intros subset original mapped heapx grown.
   eapply library;[| |exact subset|exact original|exact mapped|exact heapx|exact grown].
   - intros b a inside pos. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zraw_blk AI F R s LA LBL sp m mx ctx heap keep b);[|exact pos].
     apply in_app_or in inside as [inside|inside];apply in_or_app;[now left|right].
     apply in_app_or in inside as [inside|inside];apply in_or_app;[left;now apply subset|now right].
   - intros a static. assert (cover:exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv<=A_DSLC_LO /\ A_DSLC_HI<=snd iv) by OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell.
     destruct cover as (iv & member & low & high). eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zraw_aci AI F LA LBL sp m mx ctx keep iv);[exact member|lia].
 Qed.
End Preserved.
