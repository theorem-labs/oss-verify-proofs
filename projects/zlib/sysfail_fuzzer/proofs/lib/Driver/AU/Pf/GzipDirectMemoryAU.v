(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
Import ListNotations.
Local Open Scope Z_scope.

Lemma block_shadow {rc : runConstT} (AI : AMalloc_iface.AMallocIface)
  L R st L' R' st' blocks m m' k :
  AMalloc_iface.AHEAP AI L R st blocks m -> AMalloc_iface.AHEAP AI L' R' st' blocks m' ->
  In (GzCallAU.to_ablockS k) blocks ->
  0 < LibBlkMapA.ab3_size k /\
  forall x, LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    m' (wa (shadow_of x)) = m (wa (shadow_of x)).
Proof.
  intros heap heap' listed. destruct k as [[ptr a] n].
  change (In (ABase.mkABlock (ABase.ABHeap ptr) a n) blocks) in listed.
  destruct (AMalloc_iface.AI_block AI L R st blocks m ptr a n heap listed)
    as (size & (_ & _ & _ & align) & _ & _ & shadow & _).
  destruct (AMalloc_iface.AI_block AI L' R' st' blocks m' ptr a n heap' listed)
    as (_ & _ & _ & _ & shadow' & _).
  change (0 < n /\ forall x, a <= x < a + n -> m' (wa (shadow_of x)) = m (wa (shadow_of x))).
  split; [clear - size; lia|].
  intros x range. set (i := (x - a) / 8).
  assert (nonneg : 0 <= i) by (unfold i; apply Z.div_pos; lia).
  assert (inside : 8 * i < n) by (unfold i; Z.div_mod_to_equations; lia).
  replace (shadow_of x) with (AsanEmbed.shad a + i).
  - now rewrite (shadow i nonneg inside), (shadow' i nonneg inside).
  - unfold shadow_of, AsanEmbed.shad, SHB, AsanEmbed.ASHOFF, i.
    rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma footprint_block L LBL g p a :
  GzStateBlkA.blk_isA L (gz_self g) p 248 -> GzStateBlkA.gz_in_heapA L g LBL ->
  GzStateBlkA.gzfpA L p g a ->
  exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k.
Proof.
  intros (self & found & addr & size) heap [inside|(b & k & owned & _ & mapped & inside)].
  - exists self. split.
    + eapply GzStateAU.gz_in_heapA_blk; [exact heap|left; reflexivity|exact found].
    + clear - inside addr size. lia.
  - exists k. split; [eapply GzStateAU.gz_in_heapA_blk; eassumption|exact inside].
Qed.

Section Heap.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  Lemma handle_shadow L R st L' R' st' LB LBL FK m m' map g p :
    AMalloc_iface.AHEAP AI L R st (GzCallAU.gz_blocksA LB LBL FK) m ->
    AMalloc_iface.AHEAP AI L' R' st' (GzCallAU.gz_blocksA LB LBL FK) m' ->
    GzStateBlkA.blk_isA map (gz_self g) p 248 -> GzStateBlkA.gz_in_heapA map g LBL ->
    (forall x, GzStateBlkA.gzfpA map p g x -> m' (wa (shadow_of x)) = m (wa (shadow_of x))) /\
    (forall b k, In b (gz_blks g) -> map b = Some k ->
      m' (wa (shadow_of (LibBlkMapA.ab3_addr k))) = m (wa (shadow_of (LibBlkMapA.ab3_addr k)))).
  Proof.
    intros heap heap' self listed.
    assert (shadow : forall k, In k LBL ->
      0 < LibBlkMapA.ab3_size k /\
      forall x, LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
        m' (wa (shadow_of x)) = m (wa (shadow_of x))).
    { intros k live. apply (block_shadow AI _ _ _ _ _ _ _ _ _ k heap heap').
      unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact live. }
    split.
    - intros x fp. destruct (footprint_block _ _ _ _ _ self listed fp) as (k & live & inside).
      exact (proj2 (shadow k live) x inside).
    - intros b k owned mapped.
      destruct (shadow k (GzStateAU.gz_in_heapA_blk _ _ _ _ _ listed owned mapped)) as [size keep].
      apply keep. lia.
  Qed.
End Heap.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDirectHandleAU.

Definition write_kept (LB LBL : list (AsanCtrl.aptr * Z * Z)%type) (p : Z) (m m' : word -> option byte) : Prop :=
  (forall x : word, (exists b, In b (LB ++ LBL) /\
     LibBlkMapA.ab3_addr b <= bv_unsigned x < LibBlkMapA.ab3_addr b + LibBlkMapA.ab3_size b) ->
     ~ (p + 76 <= bv_unsigned x < p + 80) -> ~ (p + 136 <= bv_unsigned x < p + 148) -> m' x = m x).

Lemma listed_byte {rc : runConstT} (AI : AMalloc_iface.AMallocIface) L R st LB LBL FK p m m' :
  AMalloc_iface.AHEAP AI L R st (GzCallAU.gz_blocksA LB LBL FK) m -> write_kept LB LBL p m m' ->
  forall b x, In b LBL -> LibBlkMapA.ab3_addr b <= x < LibBlkMapA.ab3_addr b + LibBlkMapA.ab3_size b ->
  ~ (p + 76 <= x < p + 80) -> ~ (p + 136 <= x < p + 148) -> m' (wa x) = m (wa x).
Proof.
  intros heap kept b x live range h76 h136.
  assert (listed : In (GzCallAU.to_ablockS b) (GzCallAU.gz_blocksA LB LBL FK)).
    { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact live. }
    destruct (AMalloc_iface.AI_block_bounds AI L R st _ m _ heap listed) as (lo & size & hi).
    change (ABase.AIMG_HI <= LibBlkMapA.ab3_addr b) in lo.
    change (LibBlkMapA.ab3_addr b + LibBlkMapA.ab3_size b <= ATOP) in hi.
    assert (value : bv_unsigned (wa x) = x).
    { apply wa_unsigned. pose proof (@ATOP_hi rc). unfold ABase.AIMG_HI in lo. clear - lo hi range H. lia. }
    apply kept.
    + exists b. rewrite value. split; [apply in_or_app; right; exact live|exact range].
    + now rewrite value.
    + now rewrite value.
Qed.

Lemma after_write {rc : runConstT} (AI : AMalloc_iface.AMallocIface)
  defrep infrep L R st L' R' st' LB LBL FK m m' map g p bi bytes input k ext (retry : bool) :
  AMalloc_iface.AHEAP AI L R st (GzCallAU.gz_blocksA LB LBL FK) m ->
  AMalloc_iface.AHEAP AI L' R' st' (GzCallAU.gz_blocksA LB LBL FK) m' ->
  GzStateAU.gzrepA defrep infrep m map p g -> GzStateBlkA.gz_in_heapA map g LBL ->
  gz_strm g = GzNoStrm -> gz_out g = None -> gz_in g = Some (bi, bytes) -> map bi = Some input ->
  0 <= k <= gz_avail_in g ->
  Frame.wmono psegsAUS m m' ->
  write_kept LB LBL p m m' ->
  rw_cells psegsAUS m' (p + 76) [C4 (wa (if retry then 1 else 0))] ->
  rw_cells psegsAUS m' (p + 136) [C8 (wa (GzStateP.gz_ptr_val (LibBlkMapA.ab3_addr input) (gz_next_in g) + k))] ->
  rw_cells psegsAUS m' (p + 144) [C4 (wa (gz_avail_in g - k))] ->
  GzStateAU.gzrepA defrep infrep m' map p (fst (GzWrite_m.in_adv (gz_set_again (if retry then 1 else 0) g) ext k)).
Proof.
  intros heap heap' rep ownership stream outbuf inp lookup count mono kept again next avail.
  assert (self : GzStateBlkA.blk_isA map (gz_self g) p 248).
  { destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
    exact self. }
  destruct (handle_shadow AI _ _ _ _ _ _ _ _ _ _ _ _ _ _ heap heap' self ownership) as [sh allsh].
  eapply (GzipDirectHandleAU.advance defrep infrep m m' map p k (if retry then 1 else 0) (GzStateP.gz_ptr_val (LibBlkMapA.ab3_addr input) (gz_next_in g) + k) g bi bytes input rep mono stream outbuf inp lookup count).
  - destruct retry; unfold gz_s32; lia.
  - intros _. destruct (gz_next_in g); cbn [GzStateP.gz_ptr_val GzWrite_m.ptr_add]; lia.
  - intros x fp h76 h136. destruct (footprint_block _ _ _ _ _ self ownership fp) as (b & live & range).
    exact (listed_byte AI _ _ _ _ _ _ _ _ _ heap kept b x live range h76 h136).
  - exact sh.
  - exact allsh.
  - exact again.
  - exact next.
  - exact avail.
Qed.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipDirectResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU.

Lemma handle_after_write {rc : runConstT} (AI : AMalloc_iface.AMallocIface)
  defrep infrep L R st L' R' st' LB LBL FK m m' d g p bi bytes input k ext (retry : bool) :
  let map := LibBlkMapA.bmapA (DState.d_blocks d) LBL in
  let result := fst (GzWrite_m.in_adv (gz_set_again (if retry then 1 else 0) g) ext k) in
  AMalloc_iface.AHEAP AI L R st (GzCallAU.gz_blocksA LB LBL FK) m ->
  AMalloc_iface.AHEAP AI L' R' st' (GzCallAU.gz_blocksA LB LBL FK) m' ->
  GzWriteSAU.gz_whandle_cAU defrep infrep m d LBL p g ->
  gz_size g <> 0 -> gz_direct g <> 0 -> 0 < gz_avail_in g -> 0 <= k <= gz_avail_in g ->
  gz_in g = Some (bi, bytes) -> map bi = Some input ->
  Frame.wmono psegsAUS m m' -> write_kept LB LBL p m m' ->
  rw_cells psegsAUS m' (p + 76) [C4 (wa (if retry then 1 else 0))] ->
  rw_cells psegsAUS m' (p + 136) [C8 (wa (GzStateP.gz_ptr_val (LibBlkMapA.ab3_addr input) (gz_next_in g) + k))] ->
  rw_cells psegsAUS m' (p + 144) [C4 (wa (gz_avail_in g - k))] ->
  GzWriteSAU.gz_whandle_cAU defrep infrep m' d LBL p result /\
  GzWriteSAU.gz_bufkeepAU map map g result /\
  (GzWriteSAU.gz_whandleAU defrep infrep m d LBL p g -> GzWriteSAU.gz_whandleAU defrep infrep m' d LBL p result) /\
  gz_avail_in result <= gz_avail_in g /\
  (forall q, gz_next_in g = GpBuf q -> gz_size g <> 0 -> exists q', gz_next_in result = GpBuf q') /\
  GzWriteSAU.in_bytes_keptAU map g m m'.
Proof.
  intros map result heap heap' (mode & rep & have & (wellformed & _) & ownership)
    size direct positive count inp lookup mono kept again next avail.
  fold map in rep, ownership.
  destruct (GzipDirectResult.retry_well_formed g ext k retry size positive count wellformed) as (relaxed & strict).
  destruct (proj1 wellformed) as (_ & _ & _ & [no|one] & _ & _ & _ & _ & _ & init); [contradiction|].
  destruct (init size) as (_ & _ & _ & yes & _). destruct (yes one) as (outbuf & stream).
  pose proof (after_write AI defrep infrep _ _ _ _ _ _ _ _ _ _ _ map g p bi bytes input k ext retry
                heap heap' rep ownership stream outbuf inp lookup count mono kept again next avail) as physical.
  assert (field : gz_size result <> 0 -> exists b s t, gz_in result = Some (b, s) /\ map b = Some t /\
        rw_cells psegsAUS m' (p + 136) [GzStateP.c8 (GzStateP.gz_ptr_val (LibBlkMapA.ab3_addr t) (gz_next_in result))]).
  { intros _. exists bi, bytes, input. split; [exact inp|]. split; [exact lookup|].
    change (rw_cells psegsAUS m' (p + 136) [C8 (wa (GzStateP.gz_ptr_val (LibBlkMapA.ab3_addr input)
              (GzWrite_m.ptr_add (gz_next_in g) k)))]).
    destruct (gz_next_in g); cbn [GzWrite_m.ptr_add GzStateP.gz_ptr_val] in next |- *.
    - rewrite Z.add_assoc. exact next.
    - exact next. }
  split; [exact (conj mode (conj physical (conj have (conj (conj relaxed field) ownership))))|].
  split; [split; intros b s entry; exists s; exact (conj entry eq_refl)|].
  split.
  - intros (_ & _ & _ & (ok & _) & _).
    exact (conj mode (conj physical (conj have (conj (conj (strict ok) field) ownership)))).
  - split; [change (gz_avail_in g - k <= gz_avail_in g); lia|].
    split.
    + intros q ptr _. exists (q+k). change (GzWrite_m.ptr_add (gz_next_in g) k = GpBuf (q+k)). now rewrite ptr.
    + intros b s t x source mapped range. pose proof (GzStateP.in_owned_in g b s source) as owned.
      destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
                       _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & apart & _).
      specialize (apart _ _ owned mapped).
      eapply (listed_byte AI _ _ _ _ _ _ _ _ _ heap kept t x); [|exact range|lia|lia].
      eapply GzStateAU.gz_in_heapA_blk; [exact ownership|right; exact owned|exact mapped].
Qed.
