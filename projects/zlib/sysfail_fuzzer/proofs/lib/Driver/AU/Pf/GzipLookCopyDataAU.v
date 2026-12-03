(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells RunConst Mem Step ZBridge Arr PropExec InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP GzDcV.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetsOut43.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailInputAU WriterAreasAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU.
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation image:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Record buffers {rc:runConstT} (m:word->option byte) (R:footprint) p n src dst oldptr (bytes old:list byte) := {
  size_positive:0<n<2^31;
  data_size:Z.of_nat (length bytes)=n;
  input_limits:AddrAUS.img_hi<=src /\ src+n<=ATOP;
  output_limits:AddrAUS.img_hi<=dst /\ dst+Z.of_nat (length old)<=ATOP;
  output_room:n<=Z.of_nat (length old);
  buffers_apart:src+n<=dst \/ dst+n<=src;
  source_away:p+248<=src \/ src+n<=p;
  destination_away:p+248<=dst \/ dst+Z.of_nat (length old)<=p;
  source_word:rw_cells image m (p+136) [C8 (wz src)];
  destination_word:rw_cells image m (p+56) [C8 (wz dst)];
  previous_cursor:rw_cells image m (p+8) [C8 oldptr];
  source_bytes:bytes_at image m src bytes;
  destination_bytes:rw_cells image m dst [CB (length old) old];
  input_range:rng R src n;
  output_range:rng R dst n;
  checked_input:shz image m src n /\ Callee6a.asan_win m src n /\ CalleeF6a.win_shad_rng R src n;
  checked_output:shz image m dst n /\ Callee6a.asan_win m dst n /\ CalleeF6a.win_shad_rng R dst n
}.

Lemma parts m dst old n :
  (n<=length old)%nat -> rw_cells image m dst [CB (length old) old] ->
  rw_cells image m dst [CB n (firstn n old)] /\
  rw_cells image m (dst+Z.of_nat n) [CB (length old-n) (skipn n old)].
Proof.
  intros fits data. assert (two:rw_cells image m dst [CB n (firstn n old);CB (length old-n) (skipn n old)]).
  { eapply rw_cells_recast;[exact data| | |].
    - cbn [cells_wf cell_wf];rewrite firstn_length_le,skipn_length by lia;auto.
    - cbn [cells_bytes cbytes];rewrite !app_nil_r,firstn_skipn;reflexivity.
    - cbn [cells_size csize];lia. }
  pose proof (GzqRepCellsP.rw_cells_slice image m dst _ 0 1 two) as first.
  pose proof (GzqRepCellsP.rw_cells_slice image m dst _ 1 1 two) as rest.
  cbn [firstn skipn cells_size csize] in first,rest. rewrite Z.add_0_r in first;rewrite Nat.add_0_r in rest. auto.
Qed.

Definition buffer_locations (table:N->option (AsanCtrl.aptr*Z*Z)) (g:gzst) src dst :=
  exists bi ii bo oo inc outc off,
    gz_in g=Some (bi,ii) /\ gz_out g=Some (bo,oo) /\
    table bi=Some inc /\ table bo=Some outc /\ gz_next_in g=GpBuf off /\
    src=ab3_addr inc+off /\ dst=ab3_addr outc /\
    0<=off /\ off+gz_avail_in g<=ab3_size inc /\ 2*gz_size g<=ab3_size outc.

Theorem extract_blocks {rc:runConstT} L R m st bl lb lib fk p g :
  heap L R st (GzCallAU.gz_blocksA lb lib fk) m -> rep m (bmapA bl lib) p g ->
  GzStateBlkA.gz_in_heapA (bmapA bl lib) g (lb++lib) -> GzReadM.gz_rhinv g -> gz_have g=0 -> 0<gz_avail_in g ->
  exists src dst oldptr old, buffers m R p (gz_avail_in g) src dst oldptr (GzStateP.zbytes (GzReadM.gz_in_bytes g)) old /\
    Z.of_nat (length old)=2*gz_size g /\ buffer_locations (bmapA bl lib) g src dst.
Proof.
  intros hp physical owned rh empty positive. pose proof rh as (mode & _ & alloc & _ & _ & avail & points & _).
  destruct alloc as [(sz & _)|(sz & bi & ii & bo & oo & input & ilen & output & olen)];[lia|].
  destruct (points positive) as (off & cursor & low & hi).
  destruct physical as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
      self & fields & _ & _ & _ & _ & ranges & (_ & _ & _ & _ & buf & _) & _ & _ & separate & block).
  assert (buffers_on:GzStateP.gz_bufs g=true) by (unfold GzStateP.gz_bufs;apply Bool.negb_true_iff,Z.eqb_neq;lia).
  destruct (buf buffers_on) as [ins outs];unfold GzLeafStateAU.buf_okA in ins,outs;rewrite input in ins;rewrite output in outs.
  assert (window:gz_in_live g=(off,off+gz_avail_in g)) by (unfold gz_in_live;rewrite cursor,(proj2 (Z.eqb_neq (gz_avail_in g) 0) ltac:(lia));reflexivity).
  assert (inactive:gz_out_live g=(0,0)) by (unfold gz_out_live;rewrite mode,Z.eqb_refl,empty;reflexivity).
  rewrite window in ins;rewrite inactive in outs;cbn [fst snd] in ins,outs.
  destruct ins as ((inc & infind & inaddr & insize) & iwin & ibd & (prev & tail & data) & insh).
  destruct outs as ((outc & outfind & outaddr & outsize) & owin & obd & (pad & junk & old0) & outsh).
  assert (listed:forall id k,bmapA bl lib id=Some k -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk)).
  { intros id k mapped;apply in_or_app;left;apply in_map;apply in_or_app;right;eapply bmapA_In;exact mapped. }
  pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp (listed _ _ infind)) as ilo.
  pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp (listed _ _ outfind)) as olo.
  change (AddrAUS.img_hi<=ab3_addr inc) in ilo;change (AddrAUS.img_hi<=ab3_addr outc) in olo.
  destruct (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp (listed _ _ infind)) as (_ & _ & iend).
  destruct (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp (listed _ _ outfind)) as (_ & _ & oend).
  change (ab3_addr inc+ab3_size inc<=ATOP) in iend;change (ab3_addr outc+ab3_size outc<=ATOP) in oend.
  assert (iowned:In bi (GzStateBlkA.gz_ownedA g)) by (unfold GzStateBlkA.gz_ownedA,gz_blks;rewrite input,output;cbn;tauto).
  assert (oowned:In bo (GzStateBlkA.gz_ownedA g)) by (unfold GzStateBlkA.gz_ownedA,gz_blks;rewrite input,output;cbn;tauto).
  pose proof (separate _ _ iowned infind) as isep;pose proof (separate _ _ oowned outfind) as osep.
  assert (ne:bi<>bo) by (eapply (proj1 (GzDcV.blks_parts g bi ii bo oo (proj1 (stdpp.base.NoDup_ListNoDup _) (proj1 owned)) input output))).
  assert (sep:GzCallAU.to_ablockS inc<>GzCallAU.to_ablockS outc).
  { intros equal;apply ne;eapply (proj2 (proj2 owned));[right;exact iowned|right;exact oowned|exact infind|exact outfind|].
    destruct inc as [[pi ai] ni1],outc as [[po aoo] no1];injection equal;intuition. }
  pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ hp (listed _ _ infind) (listed _ _ outfind) sep) as dis.
  change (ab3_addr inc+ab3_size inc<=ab3_addr outc \/ ab3_addr outc+ab3_size outc<=ab3_addr inc) in dis.
  assert (live:GzReadM.gz_in_bytes g=gz_slice ii off (off+gz_avail_in g)).
  { unfold GzReadM.gz_in_bytes,gz_slice;rewrite input,cursor;replace (off+gz_avail_in g-off) with (gz_avail_in g) by ring;reflexivity. }
  rewrite <-live in data;replace (off+gz_avail_in g-off) with (gz_avail_in g) in data by ring.
  pose proof (GzqRepCellsP.rw_cells_slice image m ia _ 1 1 data) as middle.
  cbn [firstn skipn cells_size csize] in middle. rewrite Nat.add_0_r in middle.
  change (rw_cells image m (ia+Z.of_nat (Z.to_nat off)) [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (GzReadM.gz_in_bytes g))]) in middle.
  rewrite Z2Nat.id in middle by lia.
  pose proof (u8arr_of_rw_cells _ _ _ _ _ middle) as (source & _). pose proof (proj1 (proj1 middle)) as [matches _].
  change (length (GzStateP.zbytes (GzReadM.gz_in_bytes g))=Z.to_nat (gz_avail_in g)) in matches.
  destruct (GzipAvailInputAU.flatten _ _ _ _ _ _ _ _ old0) as (flat & l1 & l2 & l3).
  set (old:=pad++GzStateP.zbytes (gz_slice oo 0 0)++junk) in *.
  assert (oldlen:Z.of_nat (length old)=Z.of_nat (length oo)) by (unfold old;rewrite !length_app,l1,l2,l3;cbn;lia).
  assert (ptr:rw_cells image m (p+136) [C8 (wz (ia+off))]).
  { pose proof (GzqRepCellsP.rw_cells_slice image m p _ 26 1 fields) as field.
    change (rw_cells image m (p+136) [C8 (wz (if gz_avail_in g=?0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)))]) in field.
    rewrite cursor,(proj2 (Z.eqb_neq (gz_avail_in g) 0) ltac:(lia)) in field;exact field. }
  assert (ahi:0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity).
  destruct (WriterAreasAU.destination L R st lb lib fk m inc off (gz_avail_in g) (Z.of_nat (length ii)) hp
    (bmapA_In _ _ _ _ infind) ltac:(lia) low ltac:(lia) ltac:(lia) insize iend ltac:(rewrite inaddr;exact insh)) as (_ & irng & iclean).
  destruct (WriterAreasAU.destination L R st lb lib fk m outc 0 (gz_avail_in g) (Z.of_nat (length oo)) hp
    (bmapA_In _ _ _ _ outfind) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) outsize oend ltac:(rewrite outaddr;exact outsh)) as (_ & orng & oclean).
  rewrite inaddr in ilo,iend,irng,iclean,isep,dis;rewrite outaddr in olo,oend,orng,oclean,osep,dis;rewrite Z.add_0_r in orng,oclean.
  pose proof (GzReadM.gz_rhinv_want g rh) as (_ & upper).
  exists (ia+off),oa,(wz (if GzStateP.gz_next_live g then oa+gz_next g else nx)),old. split.
  2:{ split;[lia|]. exists bi,ii,bo,oo,inc,outc,off.
      repeat split; first [assumption | lia]. }
  constructor.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - exact ptr.
  - exact (GzqRepCellsP.rw_cells_slice image m p _ 10 1 fields).
  - exact (GzqRepCellsP.rw_cells_slice image m p _ 2 1 fields).
  - exact source.
  - exact flat.
  - exact irng.
  - exact orng.
  - exact (iclean positive).
  - exact (oclean positive).
Qed.

Theorem extract_extent {rc:runConstT} L R m st bl lb lib fk p g :
  heap L R st (GzCallAU.gz_blocksA lb lib fk) m -> rep m (bmapA bl lib) p g ->
  GzStateBlkA.gz_in_heapA (bmapA bl lib) g (lb++lib) -> GzReadM.gz_rhinv g -> gz_have g=0 -> 0<gz_avail_in g ->
  exists src dst oldptr old, buffers m R p (gz_avail_in g) src dst oldptr (GzStateP.zbytes (GzReadM.gz_in_bytes g)) old /\ Z.of_nat (length old)=2*gz_size g.
Proof.
  intros hp physical owned rh empty positive.
  destruct (extract_blocks L R m st bl lb lib fk p g hp physical owned rh empty positive)
    as (src & dst & ptr & old & data & extent & _).
  exists src,dst,ptr,old;auto.
Qed.

Theorem extract {rc:runConstT} L R m st bl lb lib fk p g :
  heap L R st (GzCallAU.gz_blocksA lb lib fk) m -> rep m (bmapA bl lib) p g ->
  GzStateBlkA.gz_in_heapA (bmapA bl lib) g (lb++lib) -> GzReadM.gz_rhinv g -> gz_have g=0 -> 0<gz_avail_in g ->
  exists src dst oldptr old, buffers m R p (gz_avail_in g) src dst oldptr (GzStateP.zbytes (GzReadM.gz_in_bytes g)) old.
Proof.
  intros hp physical owned rh empty positive.
  destruct (extract_extent L R m st bl lb lib fk p g hp physical owned rh empty positive) as (src & dst & oldptr & old & full & _).
  exists src,dst,oldptr,old;exact full.
Qed.
