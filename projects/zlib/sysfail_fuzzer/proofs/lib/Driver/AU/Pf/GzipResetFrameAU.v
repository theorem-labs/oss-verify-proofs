(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require base.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzDeflBridgeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzDeflCallSAU GzDeflCvSAU GzCallAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA GzipResetNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipStreamWindowAU.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Import ListNotations.
Local Open Scope Z_scope.

Lemma range_member ranges a n x :
  In (a,n) ranges -> a <= x < a+n -> MemRel.in_franges ranges x.
Proof. induction ranges as [|[s l] ranges ih]; cbn; [contradiction|].
  intros [hit|found] loc; [inversion hit; subst; now left|right; now apply ih]. Qed.

Lemma classify map pv ds lo sp iv : In iv (GzipResetNativeA.writes map pv ds lo sp) ->
  iv = (pv+16,pv+24) \/ iv = (pv+40,pv+112) \/ iv = (lo,bv_unsigned sp) \/
  exists i k, In i (gz_def_blks ds) /\ map i = Some k /\ iv = (ab3_addr k,ab3_addr k+ab3_size k).
Proof.
  intros [<-|[<-|other]]; [now left|now right; left|].
  apply in_app_or in other as [other|[<-|[]]]; [|now right; right; left].
  right; right; right. apply in_flat_map in other as (i & item & other).
  destruct (map i) as [k|] eqn:hit; [|contradiction].
  destruct other as [<-|[]]. now exists i,k.
Qed.

Lemma writes_ok dr m d lb lbl fk pv z ds out cap lo sp :
  let map := bmapA (DState.d_blocks d) lbl in
  GzDeflCvSAU.gzd_cv_strmA dr m d lb lbl pv z ds ->
  GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA lb lbl fk) lo (bv_unsigned sp)
    (GzDeflCvSAU.gzd_cv_winA map pv ds out cap) (GzipResetNativeA.writes map pv ds lo sp).
Proof.
  intros map (_ & ids & self & listed & lower & upper).
  assert (live : forall k, In k (lb++lbl) -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lbl fk)).
  { intros k h. apply in_or_app. left. now apply in_map. }
  apply Forall_forall. intros iv inside. destruct (classify _ _ _ _ _ _ inside) as [->|[->|[->|(i & k & item & hit & ->)]]].
  1,2: right; split; [exists self; cbn [fst snd]; split; [now apply live|lia]|
    intros x hx; apply (range_member _ pv 112); [apply in_or_app; left; now left|cbn [fst snd] in hx; lia]].
  - left; split; apply Z.le_refl.
  - right; split.
    + exists k. split; [apply live; eapply ids; eassumption|split; apply Z.le_refl].
    + intros x hx. apply (range_member _ (ab3_addr k) (ab3_size k)); [|exact hx].
      apply in_or_app; left; right. apply in_flat_map. exists i. split; [exact item|]. now rewrite hit; left.
Qed.

Lemma disjoint_ivs W a n :
  (forall iv, In iv W -> a+n <= fst iv \/ snd iv <= a) -> disjoint_from W a n.
Proof.
  induction W as [|[l h] tail ih]; [intros; exact I|]. intro ivs. split.
  - exact (ivs (l,h) (or_introl eq_refl)).
  - apply ih. intros iv member. apply ivs; now right.
Qed.

Section Frame.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  Lemma preserved L R st lb lbl fk map m m' g p z ds b os k q inp tail lo sp :
    let W := GzipResetNativeA.writes map (p+136) ds lo sp in
    Heap.AHEAP AI L R st (GzCallAU.gz_blocksA lb lbl fk) m ->
    gz_in_heapA map g lbl -> gz_apartA map g p -> blk_isA map (gz_self g) p 248 -> gz_strm g = GzDef z ds ->
    gz_out g = Some (b,os) -> map b = Some k -> 0 <= q -> q+gz_avail_out g <= ab3_size k -> 0 <= gz_avail_out g ->
    ATOP <= lo <= bv_unsigned sp -> munch W m m' -> wmono psegsAUS m m' ->
    GzDeflCallSAU.gzd_cursorsA m (p+136) inp (gz_avail_in g) (ab3_addr k+q) (gz_avail_out g) ->
    rw_cells psegsAUS m (ab3_addr k+q) [CB (Z.to_nat (gz_avail_out g)) tail] ->
    GzDeflCallSAU.gzd_cursorsA m' (p+136) inp (gz_avail_in g) (ab3_addr k+q) (gz_avail_out g) /\
    rw_cells psegsAUS m' (ab3_addr k+q) [CB (Z.to_nat (gz_avail_out g)) tail] /\
    forall cs, rw_cells psegsAUS m (bv_unsigned sp) cs -> rw_cells psegsAUS m' (bv_unsigned sp) cs.
  Proof.
    intros W heap own apart (self & selfmap & selfaddr & selfsize) strm out ob start end_ nonneg bounds change mono
      (ni & ai & no & ao) room.
    assert (listed : forall i t, In i (gz_blks g) -> map i = Some t ->
      In (GzCallAU.to_ablockS t) (GzCallAU.gz_blocksA lb lbl fk)).
    { intros i t owned found. destruct (proj1 (proj2 own) i owned) as (t' & hit & present).
      rewrite found in hit. injection hit as <-. apply in_or_app; left; apply in_map; apply in_or_app; now right. }
    assert (below : forall i t, In i (gz_blks g) -> map i = Some t -> ab3_addr t+ab3_size t <= ATOP).
    { intros i t owned found. exact (proj1 (proj2 (GzipStreamWindowAU.buffer_location _ _ _ _ _ _ heap (listed i t owned found)))). }
    assert (selftop : p+248 <= ATOP) by (pose proof (below _ _ (or_introl eq_refl) selfmap); lia).
    pose proof (GzStateP.in_owned_out _ _ _ out) as bout.
    pose proof (below _ _ (or_intror bout) ob) as outtop.
    assert (dsown : forall i, In i (gz_def_blks ds) -> In i (GzStateP.gz_owned g)).
    { intros i item. apply GzStateP.in_owned_strm. now rewrite strm. }
    assert (cursor : forall a n, p+136 <= a -> a+n <= p+176 ->
      (a+n <= p+152 \/ p+160 <= a) -> disjoint_from W a n).
    { intros a n first last gap. apply disjoint_ivs. intros iv member.
      destruct (classify _ _ _ _ _ _ member) as [->|[->|[->|(i & t & item & hit & ->)]]];
        cbn [fst snd]; try lia. destruct (apart i t (dsown _ item) hit); lia. }
    split.
    - unfold GzDeflCallSAU.gzd_cursorsA. split; [|split; [|split]]; match goal with
      | |- rw_cells _ _ _ _ => eapply rw_cells_transport; [first [exact ni|exact ai|exact no|exact ao]|exact change|exact mono|
        apply cursor; cbn [cells_size csize]; lia]
      end.
    - split.
      + eapply rw_cells_transport; [exact room|exact change|exact mono|].
        apply disjoint_ivs. intros iv member.
        change (Z.of_nat (cells_size [CB (Z.to_nat (gz_avail_out g)) tail])) with
          (Z.of_nat (Z.to_nat (gz_avail_out g)+0)). rewrite Nat.add_0_r,Z2Nat.id by lia.
        destruct (classify _ _ _ _ _ _ member) as [->|[->|[->|(i & t & item & hit & ->)]]]; cbn [fst snd].
        1,2: destruct (apart b k bout ob); lia.
        * lia.
        * assert (ne : b <> i).
          { intros <-. apply (GzDeflBridgeP.out_notin_strm_d _ _ _ (proj1 (base.NoDup_ListNoDup _) (proj1 own)) out).
            now rewrite strm. }
          destruct (GzipStreamWindowAU.listed_gap _ _ _ _ _ _ _ _ _ _ _ _ _ own heap
            (or_intror bout) (or_intror (dsown i item)) ne ob hit); lia.
      + intros cs old. eapply rw_cells_transport; [exact old|exact change|exact mono|].
        apply disjoint_ivs. intros iv member.
        destruct (classify _ _ _ _ _ _ member) as [->|[->|[->|(i & t & item & hit & ->)]]]; right; cbn [snd]; try lia.
        pose proof (below i t (or_intror (dsown _ item)) hit). lia.
  Qed.
End Frame.
