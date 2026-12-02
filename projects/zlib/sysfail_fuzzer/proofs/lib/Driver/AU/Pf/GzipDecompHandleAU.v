(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcL0 GzStateP GzDcV Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzRepsCAU GzEntryKitAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwhookA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzInflCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompLiveAU GzipDecompCellsAU
   GzipDecompApartAU GzipLookCopyDataAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image:=psegsAUS.
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Module Live:=GzipDecompLiveAU.
Module G:=GzInflCallSAU.

Lemma ranges g answer :
  gz_ranges g -> 0<=zr_consumed (snd (fst answer))<=gz_avail_in g -> gz_ranges (GzDcL0.dg2c g answer).
Proof.
  intros (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & ai & ao & bytes & pos) used.
  unfold gz_ranges. repeat first [assumption | apply conj;[assumption|] | apply conj;[change (gz_u32 (gz_avail_in g-zr_consumed (snd (fst answer))));
    unfold gz_u32 in *;lia|]].
Qed.

Theorem rebuild {rc:runConstT} L R st m mf oldbl newbl lb oldlib lib fk p g z ist ist' zr header src base dst cap :
  let old:=bmapA oldbl oldlib in let table:=bmapA newbl lib in let h:=GzDcL0.dg2c g ((ist',zr),header) in
  AMalloc_iface.AHEAP AI L R st (GzCallAU.gz_blocksA lb lib fk) mf ->
  rep m old p g -> gz_in_heapA old g (lb++oldlib) -> gz_in_heapA table h lib ->
  (forall id obj,old id=Some obj -> table id=Some obj) ->
  gz_strm g=GzInf z ist -> GzReadM.gz_rinv g -> 0<gz_avail_in g -> 0<=zr_consumed zr<=gz_avail_in g ->
  GzipLookCopyDataAU.buffer_locations old g src base ->
  LazyCallRegion.agrees image (fun a=>p<=a<p+136) m mf ->
  (forall id obj,In id (gz_blks g) -> id<>gz_self g -> ~In id (gz_inf_blks ist) ->
    (forall bo bytes,gz_out g=Some (bo,bytes) -> id<>bo) -> old id=Some obj ->
    LazyCallRegion.agrees image (fun a=>ab3_addr obj<=a<ab3_addr obj+ab3_size obj) m mf) ->
  GzRepsCAU.gz_infrepCA mf table (p+136) (zr_strm zr) ist' ->
  G.gzi_cursorsAU mf (p+136) (src+zr_consumed zr) (gz_avail_in g-zr_consumed zr) dst cap ->
  GzHandleSAU.gz_blkA mf p -> rep mf table p h.
Proof.
  intros old table h hp physical owned newown carry stream [rh empty] pending consumed
    (bi & ii & bo & oo & ki & ko & off & input & output & inmap & outmap & ptr & source & target & low & last & size)
    prefix other engine cursors block.
  destruct physical as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & r1 & r2 &
    self & cells & l1 & l2 & l3 & l4 & oldranges & (path & pathbytes & pathsh & msg & buffers & _) & dormant & modes & apart & block0).
  pose proof rh as (read & _ & alloc & _ & _ & enough & _).
  destruct alloc as [(zero & _)|(sizepos & bi' & ii' & bo' & oo' & gi & ilen & go_ & olen)].
  { rewrite zero in enough;lia. }
  rewrite input in gi;inversion gi;subst bi' ii'. rewrite output in go_;inversion go_;subst bo' oo'.
  assert (on:GzStateP.gz_bufs g=true) by (unfold GzStateP.gz_bufs;apply Bool.negb_true_iff,Z.eqb_neq;lia).
  destruct (buffers on) as [ins outs]. rewrite input in ins;rewrite output in outs.
  assert (iwin:gz_in_live g=(off,off+gz_avail_in g)) by
    (unfold gz_in_live;rewrite ptr,(proj2 (Z.eqb_neq (gz_avail_in g) 0) ltac:(lia));reflexivity).
  assert (owin:gz_out_live g=(0,0)) by (unfold gz_out_live;rewrite read,Z.eqb_refl,empty;reflexivity).
  rewrite iwin in ins;rewrite owin in outs;cbn [fst snd] in ins,outs.
  pose proof ins as [(k & mapped & ia_addr & room_i) _];rewrite inmap in mapped;inversion mapped;subst k.
  pose proof outs as [(k & mapped' & oa_addr & room_o) _];rewrite outmap in mapped';inversion mapped';subst k.
  assert (lift:forall id a n,blk_isA old id a n -> blk_isA table id a n).
  { intros id a n (obj & hit & addr & fits);exists obj;auto. }
  pose proof (lift _ _ _ self) as self'. destruct (Live.bytes L R st newbl lb lib fk mf hp _ _ _ self' ltac:(lia)) as (wr & _ & above).
  rewrite ia_addr in source. rewrite source in cursors.
  destruct (GzipDecompCellsAU.after_call m mf p g ist' zr header off pa ma ia oa nx zs jk hw ef rs fn ni no ao pd1 pd2 r1 r2 dst cap
    ptr above cells prefix wr cursors) as (u & v & updated).
  pose proof (GzDcV.blks_nd_facts g (proj1 (stdpp.base.NoDup_ListNoDup _) (proj1 owned))) as
    (path_self & path_stream & path_out & msg_ids & input_ids).
  rewrite stream in path_stream,msg_ids,input_ids.
  assert (immutable:forall id a n cs, In id (gz_blks g) -> id<>gz_self g -> ~In id (gz_inf_blks ist) ->
    (forall b bs,gz_out g=Some (b,bs) -> id<>b) -> blk_isA old id a n -> 0<n ->
    rw_cells image m a cs -> Z.of_nat (cells_size cs)=n -> rw_cells image mf a cs /\ GzLeafStateAU.blk_shA mf a n).
  { intros id a n cs present otherid outer diff placed pos data sz. pose proof placed as (obj & mapped0 & loc & room0).
    split.
    - eapply A_uwhookA.rw_cells_eqonU;[exact data|]. intros x at_;apply (other _ _ present otherid outer diff mapped0);lia.
    - exact (proj1 (proj2 (Live.bytes L R st newbl lb lib fk mf hp _ _ _ (lift _ _ _ placed) pos))). }
  destruct (immutable _ _ _ _ (or_intror (or_introl eq_refl)) path_self path_stream path_out path ltac:(lia)
      pathbytes ltac:(cbn [cells_size csize];lia)) as [pathbytes' pathshadow].
  assert (msg':GzLeafStateAU.msg_okA mf table h ma).
  { change (GzLeafStateAU.msg_okA mf table g ma). destruct (gz_msg g) as [|id bs] eqn:which.
    - unfold GzLeafStateAU.msg_okA in msg |- *;now rewrite which in msg |- *.
    - unfold GzLeafStateAU.msg_okA in msg |- *;rewrite which in msg |- *.
      destruct msg as (err & place & bs0 & shadow). destruct (msg_ids _ _ eq_refl) as (notself & outside & diff).
      assert (has:In id (gz_blks g)) by (right;apply GzStateP.in_owned_msg with bs;exact which).
      destruct (immutable _ _ _ _ has notself outside diff place ltac:(lia) bs0 ltac:(cbn [cells_size csize];lia)) as [data clean].
      exact (conj err (conj (lift _ _ _ place) (conj data clean))). }
  assert (gather: gz_in_heapA table h (lb++lib)) by (apply GzEntryKitAU.gz_in_heap_appA;exact newown).
  assert (newapart:gz_apartA table h p).
  { destruct self' as (obj & found & addr & room). intros id k member mapped0.
    assert (neq:id<>gz_self h).
    { pose proof (proj1 (stdpp.base.NoDup_ListNoDup _) (proj1 newown)) as nd.
      inversion nd as [|name names forbidden tail]. intros ->;apply forbidden;exact member. }
    pose proof (GzipDecompApartAU.gap L R st lb lib fk mf hp newbl h id (gz_self h) k obj gather
      (or_intror member) (or_introl eq_refl) neq mapped0 found);lia. }
  exists pa,ma,ia,oa,nx,zs,jk,hw,ef,rs,fn,(ia+off+zr_consumed zr),dst,cap,pd1,pd2,u,v.
  split;[exact self'|]. split;[exact updated|]. split;[exact l1|]. split;[exact l2|].
  split;[exact (proj1 (proj1 (proj1 (GzqRepCellsP.rw_cells_slice image mf p _ 28 1 updated))))|].
  split;[exact (proj1 (proj1 (proj1 (GzqRepCellsP.rw_cells_slice image mf p _ 31 1 updated))))|].
  split;[eapply ranges;[exact oldranges|exact consumed]|]. split.
  - split;[exact (lift _ _ _ path)|]. split;[exact pathbytes'|]. split;[exact pathshadow|]. split;[exact msg'|]. split;[|exact engine].
    intros _. split.
    + assert (newlive:gz_in_live h=if gz_avail_in g-zr_consumed zr=?0 then (0,0) else
          (off+zr_consumed zr,off+zr_consumed zr+(gz_avail_in g-zr_consumed zr))).
      { assert (point:gz_next_in h=GpBuf (off+zr_consumed zr)).
        { change (GpBuf ((match gz_next_in g with GpBuf q=>q | _=>0 end)+zr_consumed zr)=GpBuf (off+zr_consumed zr)).
          now rewrite ptr. }
        unfold gz_in_live;rewrite point;reflexivity. }
      rewrite newlive;change (gz_in h) with (gz_in g);rewrite input.
      eapply (Live.input L R st newbl lb lib fk mf hp m old bi ii ia off (gz_avail_in g) (zr_consumed zr));
        try first [exact (lift _ _ _ (proj1 ins))|exact pending|exact consumed|exact ins].
      intros x where_. destruct (input_ids _ _ input) as (notself & outer & disjoint).
      eapply (other _ _ (or_intror (GzStateP.in_owned_in g bi ii input)) notself outer disjoint inmap). lia.
    + assert (none:gz_out_live h=(0,0)).
      { unfold gz_out_live;change (gz_mode h) with (gz_mode g);rewrite read,Z.eqb_refl;change (gz_have h) with (gz_have g);now rewrite empty. }
      rewrite none;change (gz_out h) with (gz_out g);rewrite output;apply Live.inactive with (L:=L)(R:=R)(st:=st)(lb:=lb)(fk:=fk);[exact hp|apply lift;exact (proj1 outs)|lia].
  - exact (conj dormant (conj modes (conj newapart block))).
Qed.
