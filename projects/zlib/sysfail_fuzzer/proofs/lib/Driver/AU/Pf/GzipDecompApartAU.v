(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcV.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU AddrAUS LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ALayout AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipFreshHeapGap GzInflCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookCopyDataAU.
Import ListNotations. Local Open Scope Z_scope.
Module I := AInstanceFSAU.
Module M := AMalloc_iface.
Module C := GzCallAU.
Local Notation AI := I.AI_SA.
Local Notation ids := LibInvD.inf_blks.

Section Heap.
Context {rc:runConstT}.
Variables (L:ABase.alayout) (R:footprint) (st:AsanCtrl.astate)
  (lb lib:list (AsanCtrl.aptr*Z*Z)) (fk:list ABase.ablock) (m:word->option byte).
Local Notation all := (C.gz_blocksA lb lib fk).
Hypothesis heap : M.AHEAP AI L R st all m.

Lemma above_image obj :
  In obj lib -> AddrAUS.img_hi+4<=ab3_addr obj.
Proof.
  intros member. assert (found : In (C.to_ablockS obj) all).
  { apply in_or_app;left. apply in_map,in_or_app;now right. }
  destruct obj as [[ptr base] size]. change (AddrAUS.img_hi+4<=base).
  pose proof heap as native. rewrite I.AI_SA_E in native.
  destruct native as (layout & _ & [x [rep listed]] & _).
  destruct (I.hb_where L st x all m layout rep listed ptr base size found)
    as [(cls & valid & first & last & _) | (mb & ms & addr & _ & _ & _ & region & _)].
  - pose proof (I.hb_prim_span L st x all m rep ptr base size cls found valid first last) as [start _].
    pose proof (ALayout.ao_res_hi L layout) as high.
    pose proof (ALayout.ao_space L layout) as reserve.
    change (LayoutA.HIGHMEM_LO<=ALayout.al_res L) in high.
    change (ABase.al_space_beg L+4294967296<=base) in start.
    unfold LayoutA.HIGHMEM_LO in high. lia.
  - pose proof (ABase.ablk_lin _ _ region) as [img _]. change (AddrAUS.img_hi<=mb) in img. lia.
Qed.

Lemma gap bl g i j x y :
  GzStateBlkA.gz_in_heapA (bmapA bl lib) g (lb++lib) ->
  In i (gz_blks g) -> In j (gz_blks g) -> i<>j ->
  bmapA bl lib i=Some x -> bmapA bl lib j=Some y ->
  ab3_addr x+ab3_size x+4<=ab3_addr y \/ ab3_addr y+ab3_size y+4<=ab3_addr x.
Proof.
  intros (_ & _ & unique) ii jj different xi yj.
  assert (member : forall b k, bmapA bl lib b=Some k -> In (C.to_ablockS k) all).
  { intros b k hit. apply in_or_app;left. apply in_map,in_or_app;right;eapply bmapA_In;exact hit. }
  destruct x as [[xp xb] xn],y as [[yp yb] yn].
  eapply (GzipFreshHeapGap.input_gap L R st all m xp xb xn yp yb yn).
  - rewrite <- I.AI_SA_E. exact heap.
  - exact (member _ _ xi).
  - exact (member _ _ yj).
  - intros eq. apply different. eapply unique; [exact ii|exact jj|exact xi|exact yj|].
    injection eq;intuition congruence.
Qed.

Lemma static_upper a : A_tmallocStmt.tm_XA a -> a<AddrAUS.img_hi.
Proof.
  unfold A_tmallocStmt.tm_XA. intros a_in.
  assert (DAUSImg.PAEF_BLOCK+12<=AddrAUS.img_hi) by (vm_compute;congruence).
  assert (A_tmallocStmt.tm_errno+4<=AddrAUS.img_hi) by (vm_compute;congruence).
  lia.
Qed.

Theorem regions bl g p src base used z ist :
  GzStateBlkA.gz_in_heapA (bmapA bl lib) g (lb++lib) ->
  GzStateBlkA.blk_isA (bmapA bl lib) (gz_self g) p 248 ->
  GzipLookCopyDataAU.buffer_locations (bmapA bl lib) g src base ->
  gz_strm g=GzInf z ist -> 0<=used<=2*gz_size g ->
  AddrAUS.img_hi<=src-4 /\
  (forall a,src-4<=a<src+gz_avail_in g -> ~ (p+136<=a<p+136+112) /\
    ~ GzStateBlkA.gz_blks_fpA (bmapA bl lib) (ids ist) a) /\
  (forall a,base+used<=a<base+2*gz_size g -> ~ (p+136<=a<p+136+112) /\
    ~ GzStateBlkA.gz_blks_fpA (bmapA bl lib) (ids ist) a /\
    ~ (src-4<=a<src+gz_avail_in g) /\ ~ A_tmallocStmt.tm_XA a).
Proof.
  intros own (self & hs & self_addr & self_size) (bi & ii & bo & oo & ki & ko & off & gi & go_ & ib & ob &
       next & source & target & off0 & imax & omax) stream used_ok.
  pose proof (proj1 (stdpp.base.NoDup_ListNoDup _) (proj1 own)) as nd.
  destruct (GzDcV.blks_parts g bi ii bo oo nd gi go_) as [bdistinct distinct].
  assert (inside : In bi (gz_blks g) /\ In bo (gz_blks g) /\
     forall b,In b (ids ist) -> In b (gz_blks g)).
  { unfold gz_blks;rewrite gi,go_,stream. split;[cbn;tauto|]. split;[cbn;tauto|].
    intros b hit. cbn [app]. do 4 right. apply in_or_app;right;exact hit. }
  destruct inside as [bi_in [bo_in stream_in]].
  assert (self_in : In (gz_self g) (gz_blks g)) by (left;reflexivity).
  assert (selves : gz_self g<>bi /\ gz_self g<>bo).
  { unfold gz_blks in nd. rewrite gi,go_ in nd. inversion nd as [|s ss apart tail].
    split;intros eq;apply apart;rewrite eq;cbn;tauto. }
  pose proof (gap _ _ _ _ _ _ own self_in bi_in (proj1 selves) hs ib) as selfi.
  pose proof (gap _ _ _ _ _ _ own self_in bo_in (proj2 selves) hs ob) as selfo.
  pose proof (gap _ _ _ _ _ _ own bi_in bo_in bdistinct ib ob) as io.
  assert (si := above_image ki (bmapA_In _ _ _ _ ib)).
  assert (so := above_image ko (bmapA_In _ _ _ _ ob)).
  rewrite stream in distinct. split;[lia|]. split.
  - intros a r. split;[lia|]. intros (b & k & isin & hit & bounds).
    pose proof (gap _ _ _ _ _ _ own (stream_in b isin) bi_in (proj1 (proj2 (distinct b isin))) hit ib).
    lia.
  - intros a r. split;[lia|]. split.
    + intros (b & k & isin & hit & bounds).
      pose proof (gap _ _ _ _ _ _ own (stream_in b isin) bo_in (proj1 (distinct b isin)) hit ob).
      lia.
    + split;[lia|]. intros bad. pose proof (static_upper a bad);lia.
Qed.


Theorem caller_regions bl g p src base used z ist stack :
  GzStateBlkA.gz_in_heapA (bmapA bl lib) g (lb++lib) ->
  GzStateBlkA.blk_isA (bmapA bl lib) (gz_self g) p 248 ->
  GzipLookCopyDataAU.buffer_locations (bmapA bl lib) g src base ->
  gz_strm g=GzInf z ist -> 0<=used<=2*gz_size g -> ATOP<=stack ->
  let cap:=2*gz_size g-used in
  let protected:=fun a => 0<=a<2^64 /\ M.aclient_addr (M.aci AI) all stack a /\
     ~GzInflCallSAU.gzi_xAU (bmapA bl lib) (p+136) ist (base+used) cap a in
  (forall a, p<=a<p+136 -> protected a) /\
  (forall a, stack<=a<2^47 -> protected a) /\
  (forall id obj a, In id (gz_blks g) -> ~In id (ids ist) -> id<>gz_self g ->
     bmapA bl lib id=Some obj -> ab3_addr obj<=a<ab3_addr obj+ab3_size obj ->
     (forall bs,gz_out g=Some (id,bs) -> a<base+used) -> protected a).
Proof.
  intros own (self & hs & sa & sn) (bi & ii & bo & oo & ki & ko & off & input & output & ib & ob & next & source & target & low & last & size)
    stream used_ok stack_floor cap protected.
  assert (member:forall id obj,bmapA bl lib id=Some obj -> In (C.to_ablockS obj) all).
  { intros id obj found;apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact found. }
  assert (limits:forall id obj,bmapA bl lib id=Some obj -> AddrAUS.img_hi<=ab3_addr obj /\ ab3_addr obj+ab3_size obj<=ATOP).
  { intros id obj found. destruct (M.AI_block_bounds AI _ _ _ _ _ _ heap (member _ _ found)) as [above [_ below]].
    destruct obj as [[k a] n];exact (conj above below). }
  assert (client:forall id obj a,bmapA bl lib id=Some obj -> ab3_addr obj<=a<ab3_addr obj+ab3_size obj ->
     M.aclient_addr (M.aci AI) all stack a).
  { intros id obj a found extent;right;right;left;exists (C.to_ablockS obj);split;[exact (member _ _ found)|].
    destruct obj as [[k start] size_];exact extent. }
  assert (self_in:In (gz_self g) (gz_blks g)) by (left;reflexivity).
  assert (out_in:In bo (gz_blks g)) by (unfold gz_blks;rewrite input,output;cbn;tauto).
  assert (listed:forall k,In k (ids ist) -> In k (gz_blks g)).
  { intros k engine;unfold gz_blks;rewrite input,output,stream;cbn [app];do 4 right;apply in_or_app;now right. }
  pose proof (proj1 (stdpp.base.NoDup_ListNoDup _) (proj1 own)) as nd.
  destruct (GzDcV.blks_parts g bi ii bo oo nd input output) as [_ distinct]. rewrite stream in distinct.
  assert (selves:gz_self g<>bo).
  { unfold gz_blks in nd;rewrite input,output in nd;inversion nd as [|name names away tail].
    intros same;apply away;rewrite same;cbn;tauto. }
  pose proof (gap _ _ _ _ _ _ own self_in out_in selves hs ob) as separate.
  pose proof (limits _ _ hs) as [image_p handle_top]. pose proof (limits _ _ ob) as [image_o out_top].
  pose proof (@ATOP_hi rc) as ceiling. pose proof (@ATOP_lo rc) as floor.
  assert (img:0<=AddrAUS.img_hi) by (vm_compute;discriminate).
  split.
  - intros a at_. split;[lia|]. split;[apply (client _ _ _ hs);lia|].
    intros [stream_bytes|[(k & obj & isin & hit & where_)|[out|static]]];try lia.
    + pose proof (gap _ _ _ _ _ _ own (listed _ isin) self_in (proj2 (proj2 (distinct _ isin))) hit hs);lia.
    + pose proof (static_upper _ static);lia.
  - split.
    + intros a at_. split;[lia|]. split;[now left|].
      intros [stream_bytes|[(k & obj & isin & hit & where_)|[out|static]]];try lia.
      * pose proof (limits _ _ hit);lia.
      * pose proof (static_upper _ static);lia.
    + intros id obj a inside outside other found at_ truncated.
      destruct (limits _ _ found) as [img_a hi_a].
      split;[lia|]. split;[exact (client _ _ _ found at_)|].
      intros [stream_bytes|[(k & sk & isin & hit & where_)|[out|static]]].
      * pose proof (gap _ _ _ _ _ _ own inside self_in other found hs);lia.
      * assert (id<>k) by (intros ->;contradiction).
        pose proof (gap _ _ _ _ _ _ own inside (listed _ isin) H found hit);lia.
      * destruct (N.eq_dec id bo) as [->|different].
        -- pose proof (truncated _ output);lia.
        -- pose proof (gap _ _ _ _ _ _ own inside out_in different found ob);lia.
      * pose proof (static_upper _ static);lia.
Qed.
End Heap.
