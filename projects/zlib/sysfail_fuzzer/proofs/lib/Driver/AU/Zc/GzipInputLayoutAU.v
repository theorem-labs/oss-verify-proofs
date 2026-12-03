(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LayoutA ShadowA GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ALayout AFake_iface AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressDecodeLayoutA GzInflCallSAU.
Module I := AInstanceFSAU.
Module AM := AMalloc_iface.
Module G := GzInflCallSAU.
Local Open Scope Z_scope.

Definition app_space p n :=
  (0 <= p /\ p+n <= ABase.KLS) \/ (LayoutA.HIGHMEM_LO <= p /\ p+n <= 2^47).

Definition allocated L bs inp n :=
  G.gzi_in_blocksAU bs inp n /\ 0 < n /\
  (inp + n <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= inp - 4) /\
  app_space (inp-4) (n+4).

Section Input.
  Context {rc : runConstT}.

  Lemma allocated_frame ai L rng st blocks m bs inp n f :
    allocated L bs inp n -> AM.AHEAP ai L rng st blocks m ->
    In (ABase.mkABlock (ABase.ABFake 0) f 64) blocks ->
    inp + n <= f \/ f + 64 <= inp - 4.
  Proof.
    intros (_ & _ & outside & _) heap frame.
    destruct (AM.AI_zone _ L rng st blocks m heap) as [_ slots].
    destruct (slots 0 f 64 frame) as (lower & _ & room).
    unfold AFake_iface.FAKESZ in outside. lia.
  Qed.

  Lemma frame_apart L rng st bs m p b k f inp n :
    AM.AHEAP I.AI_SA L rng st bs m ->
    In (ABase.mkABlock (ABase.ABHeap p) b k) bs ->
    In (ABase.mkABlock (ABase.ABFake 0) f 64) bs ->
    b <= inp -> inp + n <= b + k ->
    inp + n <= f \/ f + 64 <= inp - 4.
  Proof.
    intros heap block frame start finish.
    pose proof (UncompressDecodeLayoutA.heap_blocks L rng st bs m p b k heap block) as separate.
    destruct (AM.AI_zone _ L rng st bs m heap) as [_ slots].
    destruct (slots 0 f 64 frame) as (lower & _ & room).
    unfold AFake_iface.FAKESZ in separate. lia.
  Qed.

  Lemma input_region L rng st bs m p b k inp n :
    AM.AHEAP I.AI_SA L rng st bs m ->
    In (ABase.mkABlock (ABase.ABHeap p) b k) bs ->
    b <= inp -> inp + n <= b + k -> 4 <= inp ->
    LayoutA.amem_rng inp n -> app_space (inp - 4) (n + 4).
  Proof.
    intros heap block start finish positive actual.
    rewrite I.AI_SA_E in heap. destruct heap as (layout & _ & [x [rep blocks]] & _).
    destruct (I.hb_where L st x bs m layout rep blocks p b k block)
      as [(c & class & lower & upper & _) | (base & size & address & _ & fits & secondary)].
    - pose proof (I.hb_prim_span L st x bs m rep p b k c block class lower upper) as (first & _).
      pose proof (ALayout.ao_res_hi L layout) as high.
      pose proof (ALayout.ao_space L layout) as reserved.
      change (LayoutA.HIGHMEM_LO <= ALayout.al_res L) in high.
      change (ABase.al_space_beg L + 4294967296 <= b) in first.
      unfold app_space, LayoutA.amem_rng, LayoutA.HIGHMEM_LO, ShadowA.SHB in *. right. lia.
    - destruct secondary as (_ & region & _).
      unfold ABase.ablk in region. unfold app_space, LayoutA.amem_rng in *.
      change ABase.KLS with 2147446784 in *.
      unfold LayoutA.HIGHMEM_LO, ShadowA.SHB in *. lia.
  Qed.

  Lemma input_space L rng st bs m p b k inp n :
    AM.AHEAP I.AI_SA L rng st bs m -> In (ABase.mkABlock (ABase.ABHeap p) b k) bs ->
    b <= inp -> inp+n <= b+k -> 4 <= inp -> LayoutA.amem_rng inp n -> LayoutA.amem_rng (inp-4) (n+4).
  Proof.
    intros heap block start finish low actual.
    pose proof (input_region L rng st bs m p b k inp n heap block start finish low actual) as region.
    unfold app_space, LayoutA.amem_rng in *. change ABase.KLS with 2147446784 in *. unfold ShadowA.SHB. lia.
  Qed.

  Lemma prepare L rng st bs fk m inp n :
    AM.AHEAP I.AI_SA L rng st (map GzCallAU.to_ablockS bs ++ fk) m ->
    G.gzi_in_blocksAU bs inp n -> 0 < n -> 4 <= inp -> LayoutA.amem_rng inp n ->
    LayoutA.amem_rng (inp - 4) (n + 4) /\ allocated L bs inp n.
  Proof.
    intros heap input positive low actual.
    destruct input as [b [member [start finish]]].
    assert (listed : In (GzCallAU.to_ablockS b) (map GzCallAU.to_ablockS bs ++ fk)).
    { apply in_or_app. left. apply in_map. exact member. }
    destruct b as [[p base] size].
    change (base <= inp) in start. change (inp + n <= base + size) in finish.
    split.
    - exact (input_space L rng st _ m p base size inp n heap listed start finish low actual).
    - split; [exists (p, base, size); auto|]. split; [exact positive|].
      split; [|exact (input_region L rng st _ m p base size inp n heap listed start finish low actual)].
      rewrite I.AI_SA_E in heap. destruct heap as (layout & _ & [x [rep blocks]] & _).
      destruct (I.hb_where L st x _ m layout rep blocks p base size listed)
        as [(c & class & lower & upper & _) | (mb & ms & address & _ & fits & secondary)].
      + pose proof (I.hb_prim_span L st x _ m rep p base size c listed class lower upper) as (first & last & _).
        pose proof (ALayout.ad_fake_res L layout) as disjoint.
        pose proof (ALayout.ao_space L layout) as reserved.
        change (ABase.al_space_beg L + 4294967296 <= base) in first.
        change (base + size <= ABase.al_space_beg L + 137438953472) in last.
        unfold ALayout.adisj, AFake_iface.FAKESZ in *. lia.
      + destruct secondary as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & fake & _)).
        unfold AFake_iface.FAKESZ. clear - address fits start finish fake. lia.
  Qed.
End Input.
