(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require base.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Step Cells ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA GzWrite_m DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg GzCallAU GzCallInstSAU
  GzOpenSAU GzStateKeepAU GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDirectMemoryAU GzipCompressErrorStateAU.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation image := DAUSImg.psegsAUS.
Local Notation blocks d bs := (bmapA (DState.d_blocks d) bs).
Local Notation relaxed := (GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Definition advanced g ext k (retry : bool) :=
  fst (GzWrite_m.in_adv (gz_set_again (if retry then 1 else 0) g) ext k).

Lemma model_form g ext k (retry : bool) :
  advanced g ext k retry =
  (if retry then gz_set_again 1 (fst (GzWrite_m.in_adv (gz_set_again 0 g) ext k))
   else fst (GzWrite_m.in_adv (gz_set_again 0 g) ext k)).
Proof. destruct retry; reflexivity. Qed.

Local Notation DSA := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

Lemma window (d d' : DSA) bs p g ext k retry a :
  DState.d_blocks d' = DState.d_blocks d ->
  GzStateBlkA.gz_in_heapA (blocks d bs) g bs ->
  GzOpenSAU.gz_error_xA (blocks d' bs) p (advanced g ext k retry) a ->
  GzStateBlkA.gzfpA (blocks d bs) p g a.
Proof.
  intros db owned [err|[msg|(b & freed & i & block & [eq|[]] & mapped & inside)]].
  - left; lia.
  - left; lia.
  - subst i. change (gz_msg_freed g = Some b) in freed. unfold gz_msg_freed in freed.
    destruct (gz_msg g) as [|j t] eqn:current; [discriminate|].
    destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection freed as <-.
    pose proof (GzStateP.in_owned_msg g j t current) as member.
    assert (distinct : List.NoDup (gz_blks g)) by (apply base.NoDup_ListNoDup; exact (proj1 owned)).
    apply List.NoDup_cons_iff in distinct as [apart _].
    right. exists j, block. split; [right; exact member|]. split; [intro same; apply apart; rewrite <- same; exact member|].
    rewrite db in mapped. exact (conj mapped inside).
Qed.

Section Heap.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Local Notation listed LB bs FK := (GzCallAU.gz_blocksA LB bs FK).

Lemma above_image L R st LB bs FK m (d d' : DSA) p g ext k retry a :
  AMalloc_iface.AHEAP AI L R st (listed LB bs FK) m ->
  DState.d_blocks d' = DState.d_blocks d -> relaxed m d bs p g ->
  GzOpenSAU.gz_error_xA (blocks d' bs) p (advanced g ext k retry) a ->
  AddrAUS.img_hi <= a.
Proof.
  intros heap db (_ & rep & _ & _ & owned) inside.
  destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
  destruct (GzipDirectMemoryAU.footprint_block _ _ _ _ _ self owned (window _ _ _ _ _ _ _ _ _ db owned inside))
    as (b & live & at_b).
  assert (member : In (GzCallAU.to_ablockS b) (listed LB bs FK)).
  { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. now right. }
  pose proof (GzCallInstSAU.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap member) as bound.
  change (AddrAUS.img_hi <= ab3_addr b) in bound. lia.
Qed.

Lemma state_after_errno L R st L' R' st' LB bs FK m m2 m3 d d' g p bi data input k ext (retry : bool) :
  AMalloc_iface.AHEAP AI L R st (listed LB bs FK) m ->
  AMalloc_iface.AHEAP AI L' R' st' (listed LB bs FK) m3 ->
  DState.d_blocks d' = DState.d_blocks d -> relaxed m d bs p g ->
  gz_size g <> 0 -> gz_direct g <> 0 -> 0 < gz_avail_in g -> 0 <= k <= gz_avail_in g ->
  gz_in g = Some (bi,data) -> blocks d bs bi = Some input ->
  Frame.wmono image m m2 -> Frame.wmono image m2 m3 -> GzipDirectMemoryAU.write_kept LB bs p m m2 ->
  (forall x : word, (exists b, In b (LB ++ bs) /\ ab3_addr b <= bv_unsigned x < ab3_addr b + ab3_size b) ->
     ~ (p+76 <= bv_unsigned x < p+80) -> m3 x = m2 x) ->
  rw_cells image m3 (p+76) [C4 (if retry then wa 1 else wa 0)] ->
  rw_cells image m2 (p+136) [C8 (wa (GzStateP.gz_ptr_val (ab3_addr input) (gz_next_in g) + k))] ->
  rw_cells image m2 (p+144) [C4 (wa (gz_avail_in g-k))] ->
  GzipCompressErrorStateAU.state m d bs g m3 d' bs (advanced g ext k retry) p.
Proof.
  intros heap heap' db handle sz direct pos count buf mapped mono12 mono23 kept12 kept23 again next avail.
  destruct handle as (mode & rep & ready & ok & owned).
  pose proof rep as physical.
  destruct physical as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    (self & found & address & size) & _).
  pose proof (bmapA_In _ _ _ _ found) as live.
  assert (member : In (GzCallAU.to_ablockS self) (listed LB bs FK)).
  { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. now right. }
  destruct (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap member) as (lo & _ & hi).
  change (ABase.AIMG_HI <= ab3_addr self) in lo. change (ab3_addr self+ab3_size self<=ATOP) in hi.
  assert (field : forall q cs, p+136 <= q -> q+Z.of_nat (cells_size cs) <= p+148 ->
      rw_cells image m2 q cs -> rw_cells image m3 q cs).
  { intros q cs low high old. eapply GzStateKeepAU.rw_cells_agree_wkA; [exact old|intros y _; apply mono23|].
    intros y at_y. assert (uy : bv_unsigned (wa y) = y).
    { apply wa_unsigned. pose proof (@ATOP_hi rc). unfold ABase.AIMG_HI in lo. clear - address size low high at_y lo hi H. lia. }
    apply kept23.
    - exists self. rewrite uy. split; [apply in_or_app; now right|lia].
    - rewrite uy. lia. }
  assert (again3 : rw_cells image m3 (p+76) [C4 (wa (if retry then 1 else 0))]) by (destruct retry; exact again).
  assert (next3 : rw_cells image m3 (p+136) [C8 (wa (GzStateP.gz_ptr_val (ab3_addr input) (gz_next_in g) + k))]).
  { eapply field; [lia|cbn; lia|exact next]. }
  assert (avail3 : rw_cells image m3 (p+144) [C4 (wa (gz_avail_in g-k))]).
  { eapply field; [lia|cbn; lia|exact avail]. }
  pose proof (GzipDirectMemoryAU.handle_after_write AI _ _ _ _ _ _ _ _ _ _ _ m m3 d g p bi data input k ext retry
    heap heap' (conj mode (conj rep (conj ready (conj ok owned)))) sz direct pos count buf mapped
    (Frame.wmono_trans image _ _ _ mono12 mono23)
    ltac:(intros v at_v off1 off2; rewrite (kept23 v at_v off1); exact (kept12 v at_v off1 off2))
    again3 next3 avail3) as result.
  unfold GzipCompressErrorStateAU.state, GzWriteSAU.gz_whandle_cAU, GzWriteSAU.gz_whandleAU. rewrite db. exact result.
Qed.
End Heap.
