(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ZtLawsPfA ZtSyncPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_ipushPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushOpenA InflatePushSeparateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
Import ListNotations.
Local Open Scope Z_scope.
Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Lib := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module Law := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.
Section Frame.
Context {rc:runConstT}.
Theorem cells F R d s m c la lbl err slot z ist pv inp outp cap ha hp input st' zr hd' dr sr R' ms
  ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  let hd:=DslZlib.hd_lookup (zt_heads (d_t d)) (is_head ist) in
  Heap.MemInvAo LR HP AI F R d s m c la lbl err ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha m d (pws c) la lbl ->
  (slot<16)%N -> h_p (nthN slot (d_h d) h_empty)=Some (ZO_inf z ist) -> nthN slot (pws c) 0=pv ->
  ATOP<=bv_unsigned sp -> outp+cap<=ATOP ->
  Native.infw_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (ac_L F) R d s (ac_lb F++la) lbl (ac_fk F) ha (ac_lo F) pv inp outp cap hp input ist hd m
    (((st',zr),hd'),dr) sr R' ms ->
  forall a cl, bv_unsigned sp<=a -> a+Z.of_nat (cells_size cl)<=2^47 ->
  rw_cells psegsAUS m a cl -> rw_cells psegsAUS (ms_mem ms) a cl.
Proof.
  intros hd (_ & _ & _ & _ & _ & heap & _) (_ & [table reps] & _ & _ & _ & _ & hsize & _ & _ & ztinv & _)
    small selected word top output native a cl start end_ cell.
  destruct native as (_ & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
    & fr & fc & mr & nb & blks & machine & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & frame
    & _ & _ & _ & _ & _ & _ & _ & _ & header & _ & _ & kept).
  rewrite machine. eapply Law.rw_cells_keepA;[exact cell|].
  intros x bounded hit. apply frame;[exact bounded|left;lia|].
  assert (below:forall b,In b (ac_lb F++la++lbl) -> ab3_addr b+ab3_size b<=ATOP).
  { intros b inside. exact (proj2 (proj2 (Heap.blkA_range AI _ _ _ F la lbl m b heap inside))). }
  intros [stream|[(id & b & _ & find & touch)|[out_hit|[[nonnull (range & used & inside)]|hook]]]].
  - specialize (reps (N.to_nat slot) ltac:(lia)). unfold Lib.slot_repA in reps.
    rewrite <-!nthN_nth,word,selected in reps. destruct reps as (_ & _ & (b & pay & base & bound) & _).
    pose proof (below b (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl
      (Heap.In_lib_arenaA _ _ (Law.pay_arenaA_sub _ _ pay))))))).
    unfold Lib.fp_strmA in stream. lia.
  - pose proof (below b (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror (LibBlkMapA.bmapA_In _ _ _ _ find)))))). lia.
  - lia.
  - pose proof (proj1 (header nonnull)) as live. destruct ztinv as (_ & _ & _ & heads & _).
    assert (old:In (nthN slot (d_h d) h_empty) (d_h d)) by (rewrite nthN_nth;apply nth_In;rewrite hsize;lia).
    destruct (heads _ _ _ old selected) as [zero|found];[lia|].
    pose proof (A_ipushPA.hd_lookup_In20 _ _ found) as entry;fold hd in entry.
    destruct table as (_ & _ & records & _).
    pose proof (ZtLawsPfA.sublA_incl _ _ range (ZtSyncPfA.head_ranges_keptSA ha _ hd hd' kept) used) as oldrange.
    destruct (InflatePushOpenA.header_payload _ _ _ _ _ _ (proj1 (Forall_forall _ _) records _ entry) oldrange inside)
      as (b & member & occupies).
    pose proof (below b (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl member))))). lia.
  - eapply InflatePushSeparateA.hook_outside;[right|exact hook]. pose proof (@ATOP_lo rc).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,ATOP_MIN in *. lia.
Qed.
End Frame.
