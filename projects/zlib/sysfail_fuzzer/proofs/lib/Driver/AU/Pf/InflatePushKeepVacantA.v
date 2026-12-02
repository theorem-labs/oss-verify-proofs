(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateResetRegionA InflateResetTableA
  InflateResetPreserveA InflatePushSeparateA SyncAreaA ZlibCallerBytesA CallerHeapFrameA ZlibCallerInvariantA DeflateParamsScratchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP LibLawsSlotSetA A_hinsPfA A_hclearA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepLawsA A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From Stdlib Require Import Permutation.
Import ListNotations.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushKeepArenaA InflatePushCursorFrameA.
Module Arena := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepArenaA.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.

Section Vacancy.
Context {rc:runConstT} (F:actxA) (R:footprint) (d:DS) (s:PStateA) (m m':mem) (c:vmc)
  (la lbl:list (aptrA*Z*Z)) (err:word) (ha:Z->option Z) (b:aptrA*Z*Z) (pv:Z).

Theorem restore :
  actx_siteA F -> MemInvAo LR HP AI F R d s m c la lbl err ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha m d (pws c) la lbl ->
  In b (lib_arenaA la) -> pv=ab3_addr b+16 -> 128<=ab3_size b ->
  Arena.vacant d (pws c) pv ->
  (forall a,pv<=a<pv+112 -> ~OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA (d_t d) la ha a) ->
  munch (Frame.writes pv) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  MemInvAo LR HP AI F R d s m' c la lbl err /\ presFA AI F (winVA F) m m'.
Proof.
  intros site opened library arena base extent vacant tables changed writable memory.
  pose proof opened as (_ & rel & wf & _ & scratch & heap & _ & ef & _ & _ & _ & _ & _ & _ & errno & _ &
    _ & stack & _ & runtime & _ & _ & _ & _ & _ & _ & errno_value & _).
  assert (inla:In b la) by now apply In_lib_arenaA.
  assert (live:In b (ac_lb F++la++lbl)) by (apply in_or_app;right;apply in_or_app;now left).
  destruct (blkA_range AI _ _ _ F la lbl m b heap live) as (block & _ & ceiling).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ block) as (image & low & _ & high).
  pose proof site as (_ & floor & depth & _). pose proof (@ATOP_hi rc).
  assert (below:ac_lo F<=ac_sp F) by (unfold ARM_STACK_A in depth;lia).
  assert (same:forall a,0<=a<2^64 -> ~cur_ivlA pv a ->
      m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)).
  { intros a range safe;split;[|apply writable]. apply changed;rewrite Mem.wa_unsigned by lia;now apply Frame.outside_fields. }
  assert (sub:forall a,cur_ivlA pv a -> pv<=a<pv+36) by (unfold cur_ivlA;intros;lia).

  assert (outside_stream:forall a,0<=a<2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) (LBa F la lbl) (ac_sp F) a ->
      ~cur_ivlA pv a -> m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)).
  { intros a range _ away;now apply same. }
  assert (filed:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha m' d (pws c) la lbl).
  { eapply Arena.fine_frame;[exact library|]. intros a range use. apply same;[exact range|].
    intros hit. exact (Arena.disjoint F R s m d (pws c) la lbl ha pv b heap arena base extent library vacant tables a use ltac:(pose proof (sub _ hit);lia)). }
  assert (heap':OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F la lbl) m').
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame;[exact heap|exact changed|exact writable|].
    apply Forall_forall. intros iv member. right;left;exists (to_ablock b);split;[apply In_LBa_l;exact live|].
    destruct b as [[p a] k]. change (pv=a+16) in base. change (16+112<=k) in extent.
    destruct member as [<-|[<-|[]]];cbn;lia. }
  assert (image_cell:forall a cs,a+Z.of_nat (cells_size cs)<=AddrAUS.img_hi ->
      rw_cells psegsAUS m a cs -> rw_cells psegsAUS m' a cs).
  { intros a cs hi cell. eapply rw_cells_transport;[exact cell|exact changed|exact writable|].
    change (AddrAUS.img_hi<=ab3_addr b) in image. cbn [Frame.writes disjoint_from];split;[lia|split;[lia|exact I]]. }
  assert (ef':aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d).
  { destruct ef as (q1 & q2 & q3 & rest & length & q4);split;[|split;[|split;[|exists rest;split;[exact length|]]]];
      eapply rw_cells_transport;first [exact q1|exact q2|exact q3|exact q4|exact changed|exact writable|unfold PAEF_BLOCK,PAEF_EXT,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *;cbn [Frame.writes disjoint_from cells_size csize];split;[lia|split;[lia|exact I]]]. }
  assert (runtime':OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m').
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.rt_cellsA_munch;[exact runtime|exact changed|exact writable|]. intros a zone.
    try lazymatch type of zone with ?region a => unfold region in zone end. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in image.
    cbn [Frame.writes outside];split;[lia|split;[lia|exact I]]. }
  assert (stack':stk psegsAUS m' (ac_lo F) (ac_sp F)).
  { eapply stk_transport_disjoint;[exact stack|exact changed|exact writable|].
    cbn [Frame.writes disjoint_from];split;[lia|split;[lia|exact I]]. }
  assert (located:forall a,cur_ivlA pv a -> (exists k,In k la /\ ab3_addr k+16<=a<ab3_addr k+ab3_size k) \/
       exists k,In k lbl /\ ab3_addr k<=a<ab3_addr k+ab3_size k)
    by (intros a hit;left;exists b;split;[exact inla|pose proof (sub a hit);lia]).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CallerHeapFrameA.regions_of F R s m la lbl (ac_sp F) (cur_ivlA pv) _ site below heap located
    (fun a r _ safe=>same a r safe)) as (stack_keep & image_keep & shadow_keep & vm_keep & buffer_keep & header_keep).
  split.
  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ZlibCallerInvariantA.opened F R R d d s s m m' c la lbl err err (ac_sp F));
      first [exact site|exact opened|exact below|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl _ _)|exact stack_keep|exact image_keep|
        exact shadow_keep|exact vm_keep|exact buffer_keep|exact header_keep|exact heap'|exact ef'|exact memory|
        exact runtime'|exact stack'|exact rel|exact wf|exact errno_value|reflexivity|idtac].
    + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateParamsScratchA.scratch F R s m m' d d la lbl);[exact heap'|exact scratch|reflexivity|exact image_cell].
    + exists ha;exact filed.
    + eapply image_cell;[vm_compute;easy|exact errno].

  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateResetPreserveA.presFA_refileIFA F R s la lbl lbl (ac_sp F) m m' (ac_L F) R (psa_m s) (cur_ivlA pv));
      first [exact site|exact heap|exact below|lia|exact outside_stream|exact heap'|idtac].
    intros a hit. exists b;split;[apply in_or_app;now left|pose proof (sub _ hit);lia].
Qed.
End Vacancy.
