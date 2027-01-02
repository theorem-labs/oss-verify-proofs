(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require base.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step Mem ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA GzWrite_m GzCompModelL GzDinvDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzDeflBridgeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.Pf.GzDeflCvPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzWriteSAU GzDeflCallSAU GzDeflCvSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCompEntryAU GzipDirectInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AInstLawsSAU
  AInstanceM ARep ARepFrame AHeapP ALayout AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU AddrAUS ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
Import ListNotations.
Local Open Scope Z_scope.

Lemma native_stream dr ir m d lb lbl p g z ds :
  let blocks := LibBlkMapA.bmapA (DState.d_blocks d) lbl in
  GzStateAU.gzrepA dr ir m blocks p g -> GzStateBlkA.gz_in_heapA blocks g lbl ->
  gz_strm g = GzDef z ds -> GzDeflCvSAU.gzd_cv_strmA dr m d lb lbl (p+136) z ds.
Proof.
  intros blocks (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    (self & mapped & at_p & fits) & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & stream) & _) heap state.
  unfold GzStateAU.gz_strm_okA in stream. rewrite state in stream. split; [exact (proj1 stream)|]. split.
  - intros b k live found. apply in_or_app. right. eapply GzStateAU.gz_in_heapA_blk; [exact heap| |exact found].
    right. apply GzStateP.in_owned_strm. rewrite state. exact live.
  - exists self. split. apply in_or_app. right. eapply GzStateAU.gz_in_heapA_blk; [exact heap|now left|exact mapped].
    split; lia.
Qed.

Lemma buffers dr ir m d lb lbl p g :
  let blocks := LibBlkMapA.bmapA (DState.d_blocks d) lbl in
  GzWriteSAU.gz_whandle_cAU dr ir m d lbl p g -> gz_size g <> 0 -> gz_direct g = 0 ->
  exists z ds b bytes k q input tail,
    gz_strm g = GzDef z ds /\ GzDinvDef.gz_dinv z ds /\ DeflateState.ds_gzhead ds = 0 /\
    GzDeflCvSAU.gzd_cv_strmA dr m d lb lbl (p+136) z ds /\
    gz_out g = Some (b,bytes) /\ blocks b = Some k /\ In k lbl /\ gz_next_out g = GpBuf q /\
    0 <= gz_next g <= q /\ q <= gz_size g /\ gz_size g <= LibBlkMapA.ab3_size k /\
    gz_avail_out g = gz_size g - q /\ 0 <= gz_avail_out g < 2^31 /\
    GzDeflCallSAU.gzd_cursorsA m (p+136) input (gz_avail_in g) (LibBlkMapA.ab3_addr k+q) (gz_avail_out g) /\
    rw_cells psegsAUS m (p+8) [C8 (wa (LibBlkMapA.ab3_addr k + gz_next g))] /\
    bytes_at psegsAUS m (LibBlkMapA.ab3_addr k + gz_next g)
      (List.map (Z_to_bv 8) (GzCompModelL.wsrc g)) /\
    rw_cells psegsAUS m (LibBlkMapA.ab3_addr k+q) [CB (Z.to_nat (gz_avail_out g)) tail].
Proof.
  intros blocks (mode & rep & _ & ((well & extra) & in_field) & heap) size direct.
  destruct well as (_ & want & bound & _ & _ & _ & _ & _ & _ & init).
  destruct (init size) as (sz & _ & _ & _ & compressed).
  destruct (compressed direct) as (b & bytes & z & ds & q & output & len & values & state & head & _ & _ & _ & next & start & ending & cap & available).
  pose proof (native_stream dr ir m d lb lbl p g z ds rep heap state) as stream.
  pose proof (proj2 (proj1 (proj2 extra) z ds state)) as invariant.
  destruct (in_field size) as (bi & ib & ki & input_found & input_mapped & c136).
  set (input := GzStateP.gz_ptr_val (LibBlkMapA.ab3_addr ki) (gz_next_in g)) in *.
  destruct rep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
    & self & cells & _ & _ & _ & _ & _ & (_ & _ & _ & _ & storage & _) & _).
  assert (ready : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; now apply negb_true_iff, Z.eqb_neq).
  assert (writing : GzStateP.gz_rd g = false) by (unfold GzStateP.gz_rd; now rewrite mode).
  pose proof (proj2 (storage ready)) as storage_out.
  assert (live : gz_out_live g = (gz_next g,q)) by (unfold gz_out_live; now rewrite mode, state, next).
  rewrite live, output in storage_out. cbn [fst snd GzStateAU.buf_okA] in storage_out.
  destruct storage_out as ((k & found & base & limit) & _ & _ & (prefix & tail & content) & _). subst oa.
  pose proof (GzipCompEntryAU.gzcm_cells_nthAU psegsAUS m p _ 2 cells ltac:(cbn; lia)) as c8.
  pose proof (GzipCompEntryAU.gzcm_cells_nthAU psegsAUS m p _ 27 cells ltac:(cbn; lia)) as c144.
  pose proof (GzipCompEntryAU.gzcm_cells_nthAU psegsAUS m p _ 29 cells ltac:(cbn; lia)) as c160.
  pose proof (GzipCompEntryAU.gzcm_cells_nthAU psegsAUS m p _ 30 cells ltac:(cbn; lia)) as c168.
  cbn [GzStateP.gz_cells firstn nth cells_size csize GzStateP.c4 GzStateP.c8] in c8,c144,c160,c168.
  unfold GzStateP.gz_next_live in c8. rewrite writing, ready,direct in c8.
  unfold GzStateP.gz_has_def in c160,c168. rewrite state, next in c160. rewrite state in c168.
  pose proof (GzipCompEntryAU.gzcm_cells_splitAU psegsAUS m _ [CB (Z.to_nat (gz_next g)) prefix] _ _ content) as (_ & pending & room).
  cbn [cells_size csize] in pending, room. rewrite Nat.add_0_r, Z2Nat.id in pending,room by lia.
  change (GzWrite_m.zlen bytes = gz_want g) in len. unfold GzWrite_m.zlen in len.
  assert (suffix : (length bytes - Z.to_nat q = Z.to_nat (gz_avail_out g))%nat) by lia.
  pose proof (rw_cells_bytes_at _ _ _ _ pending) as physical. cbn [cells_bytes cbytes app] in physical. rewrite app_nil_r in physical.
  assert (pending_model : GzCompModelL.wsrc g = gz_slice bytes (gz_next g) q).
  { unfold GzCompModelL.wsrc,GzCompModelL.wno,GzCompModelL.wnx,GzWrite_m.zfirst,GzWrite_m.zskip,gz_slice.
    rewrite next, output. reflexivity. }
  exists z, ds, b, bytes, k, q, input, tail.
  split; [exact state|]. split; [exact invariant|]. split; [exact head|]. split; [exact stream|].
  split; [exact output|]. split; [exact found|]. split.
  { eapply GzStateAU.gz_in_heapA_blk; [exact heap|right; eapply GzStateP.in_owned_out; exact output|exact found]. }
  split; [exact next|]. split; [exact (conj start ending)|]. split; [exact cap|].
  split; [clear - sz len limit; lia|]. split; [exact available|]. split; [clear - cap available bound ending start sz; lia|].
  split.
  { unfold GzDeflCallSAU.gzd_cursorsA. rewrite Z.add_0_r.
    replace (p+136+8) with (p+144) by ring. replace (p+136+24) with (p+160) by ring.
    replace (p+136+32) with (p+168) by ring.
    exact (conj c136 (conj c144 (conj c160 c168))). }
  split; [exact c8|]. split; [rewrite pending_model; exact physical|].
  rewrite <- suffix. lazymatch type of room with rw_cells _ _ ?a _ =>
    replace (LibBlkMapA.ab3_addr k+q) with a by (cbn [cells_size csize]; lia) end. exact room.
Qed.

Lemma output_shadow {rc : runConstT} (AI : AMalloc_iface.AMallocIface) L R st blocks m k a n :
  AMalloc_iface.AHEAP AI L R st blocks m -> In (GzCallAU.to_ablockS k) blocks ->
  LibBlkMapA.ab3_addr k <= a -> a+n <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
  GzDeflCallSAU.gzd_slice_okA R m a n.
Proof.
  intros heap listed start stop x len begin end_ positive.
  destruct (GzipDirectInputAU.allocated_window AI L R st blocks m k x len heap listed
    ltac:(lia) ltac:(lia) positive) as [zero | (shadow & window & shadow_range & range)].
  - lia.
  - exact (conj shadow (conj window (conj range shadow_range))).
Qed.

Section BufferGaps.
  Context {rc : runConstT}.
  #[local] Abbreviation heap := (AMalloc_iface.AHEAP AInstanceFSAU.AI_SA).
  #[local] Abbreviation block_list := GzCallAU.gz_blocksA.

  Lemma listed_gap L R st lb lbl fk m map g b c k j :
    GzStateBlkA.gz_in_heapA map g lbl -> heap L R st (block_list lb lbl fk) m ->
    In b (gz_blks g) -> In c (gz_blks g) -> b <> c ->
    map b = Some k -> map c = Some j ->
    ab3_addr k + ab3_size k < ab3_addr j \/ ab3_addr j + ab3_size j < ab3_addr k.
  Proof.
    intros (_ & lookup & injective) allocated own_b own_c ne kb jc.
    assert (listed : forall b k, In b (gz_blks g) -> map b = Some k ->
      In (GzCallAU.to_ablockS k) (block_list lb lbl fk)).
    { intros i x owned found. destruct (lookup i owned) as (y & found' & live).
      rewrite found in found'. injection found' as <-. apply in_or_app. left. apply in_map.
      apply in_or_app. now right. }
    apply (AInstLawsSAU.gap_at_AI_SA L R st _ m k (GzCallAU.to_ablockS j) allocated
      (listed _ _ own_b kb) (listed _ _ own_c jc)).
    intros same. apply ne. eapply injective; [exact own_b|exact own_c|exact kb|exact jc|].
    destruct k as [[kp ka] kn], j as [[jp ja] jn].
    cbn [GzCallAU.to_ablockS fst snd] in same |- *. now injection same.
  Qed.

  Lemma buffer_misses_stream L R st lb lbl fk m map g p z ds b k bytes q n :
    GzStateBlkA.gz_in_heapA map g lbl -> heap L R st (block_list lb lbl fk) m ->
    GzStateBlkA.blk_isA map (gz_self g) p 248 -> gz_strm g = GzDef z ds ->
    (gz_in g = Some (b,bytes) \/ gz_out g = Some (b,bytes)) -> map b = Some k ->
    0 <= q -> q+n <= ab3_size k -> forall x, ab3_addr k+q-1 <= x < ab3_addr k+q+n ->
      ~ MemRel.in_franges (GzDeflCallSAU.gzd_strm_rngsA map (p+136) ds) x.
  Proof.
    intros bridge allocated (self & self_at & base_addr & fits) stream side found q0 end_ x interval inside.
    assert (distinct : List.NoDup (gz_blks g)) by (apply base.NoDup_ListNoDup; exact (proj1 bridge)).
    assert (owned : In b (GzStateP.gz_owned g)).
    { destruct side; [eapply GzStateP.in_owned_in|eapply GzStateP.in_owned_out]; eassumption. }
    assert (live : In b (gz_blks g)) by now right.
    destruct (GzDeflCvPfA.dcv_strm_inA map (p+136) ds x inside) as [in_self|(c & j & in_ds & mapped & in_j)].
    - assert (ne : b <> gz_self g).
      { intro same. apply List.NoDup_cons_iff in distinct as [absent _]. apply absent.
        now rewrite <- same. }
      destruct (listed_gap L R st lb lbl fk m map g b _ k self bridge allocated live
        (or_introl eq_refl) ne found self_at); lia.
    - assert (in_stream : In c (gz_strm_blks (gz_strm g))) by (rewrite stream; exact in_ds).
      assert (ne : b <> c).
      { intros <-. destruct side as [input|output].
        - exact (GzDeflBridgeP.in_notin_strm_d g b bytes distinct input in_stream).
        - exact (GzDeflBridgeP.out_notin_strm_d g b bytes distinct output in_stream). }
      assert (owned_c : In c (gz_blks g)) by (right; now apply GzStateP.in_owned_strm).
      destruct (listed_gap L R st lb lbl fk m map g b c k j bridge allocated live owned_c ne found mapped); lia.
  Qed.

  Lemma buffer_location L R st blocks m k :
    heap L R st blocks m -> In (GzCallAU.to_ablockS k) blocks ->
    AddrAUS.img_hi < ab3_addr k /\ ab3_addr k + ab3_size k <= ATOP /\
    forall x, ab3_addr k - 1 <= x < ab3_addr k + ab3_size k ->
      ~ MemRel.in_franges (FrameA.fake_out L) x.
  Proof.
    destruct k as [[p a] n]. cbn [ab3_addr ab3_size GzCallAU.to_ablockS fst snd].
    intros allocated live.
    pose proof allocated as (layout & _ & (X & rep & entries) & _).
    pose proof (ALayout.ao_res_hi L layout) as res_hi.
    destruct (AMalloc_iface.AI_block AInstanceFSAU.AI_SA L R st blocks m p a n allocated live)
      as (_ & (_ & _ & top & _) & _).
    assert (bands : AddrAUS.img_hi < a /\ (a+n <= ABase.KLS \/ Shadow.KHIGH < a)).
    { destruct (AInstanceM.hb_cases L st X blocks m p a n layout rep entries live)
        as [(b & _ & _ & user & _ & _ & _ & _ & _ & _ & _ & _ & _ & reserved & _)|
            (mb & ms & _ & user & section & _)].
      - pose proof (ARepFrame.rz_size_ge16 (ARep.xb_n b)) as red.
        unfold ARep.xb_user in user. change (Shadow.KHIGH <= ALayout.al_res L) in res_hi.
        split; [|right]; unfold Shadow.KHIGH in *; clear -res_hi reserved user red; lia.
      - change (a = mb + 6144) in user. destruct section as (page & band & _).
        destruct band as [[origin below]|[above _]].
        + pose proof (AMalloc_iface.AI_block AInstanceFSAU.AI_SA L R st blocks m p a n allocated live)
            as (_ & (payload & _) & _). destruct payload as [[_ fits]|[high _]].
          * change (AddrAUS.img_hi <= mb) in origin. split; [lia|now left].
          * change (AddrAUS.img_hi <= mb) in origin. change (Shadow.KHIGH <= a) in high.
            split; [lia|right]. apply Z.le_neq; split; [exact high|]. intro same. subst a.
            replace mb with (Shadow.KHIGH - 6144) in page by lia. vm_compute in page. discriminate.
        + change (Shadow.KHIGH <= mb) in above. split; [unfold Shadow.KHIGH in above; lia|right; lia]. }
    split; [exact (proj1 bands)|]. split; [exact top|].
    destruct bands as [_ band].
    pose proof (AInstLawsSAU.hb_fake_strict _ L R st blocks m p a n allocated live) as gap.
    destruct (ALayout.ao_fake L layout) as (_ & fake_pos & fake_end & _).
    intros x range inside. cbn [FrameA.fake_out MemRel.in_franges] in inside.
    destruct inside as [actual|[sh|[]]].
    - change (ABase.al_fake L <= x < ABase.al_fake L + 11571200) in actual. lia.
    - change (ShadowA.shadow_of (ABase.al_fake L) <= x < ShadowA.shadow_of (ABase.al_fake L) + 1446400) in sh.
      unfold ShadowA.shadow_of, ShadowA.SHB in sh. rewrite Z.shiftr_div_pow2 in sh by lia.
      change (a + n <= 2147446784 \/ 17594333495296 < a) in band.
      pose proof (@ATOP_hi rc). clear -range sh band H fake_pos fake_end. Z.div_mod_to_equations. lia.
  Qed.
End BufferGaps.
