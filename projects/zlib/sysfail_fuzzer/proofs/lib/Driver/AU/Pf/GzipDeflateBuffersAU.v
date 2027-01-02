(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require base.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA GzWrite_m GzCompModelL GzDinvDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzWriteSAU GzDeflCvSAU GzDeflCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDirectInputAU GzipStreamWindowAU.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.
Import ListNotations.
Local Open Scope Z_scope.

 
Definition input_ok map l r m lo pv ds sp a src :=
  let len := ZIface.zlength src in
  bytes_at psegsAUS m a (GzStateP.zbytes src) /\ GzWrite_m.byte_list src /\ len < 2^31 /\
  (src <> [] -> 0 < a /\ AddrAUS.img_hi <= a-1 /\ a+len <= 2^47 /\
   (sp <= a-1 \/ a+len <= lo) /\
   (forall x, a-1 <= x < a+len -> ~ MemRel.in_franges (GzDeflCallSAU.gzd_strm_rngsA map pv ds) x) /\
   (forall x, a-1 <= x < a+len -> ~ MemRel.in_franges (Fake.fake_out l) x)) /\
  (0 < len -> GzDeflCallSAU.gzd_slice_okA r m a len).

Definition output_ok map l r m lo pv ds sp a cap tail lbl :=
  rw_cells psegsAUS m a [CB (Z.to_nat cap) tail] /\ 0 <= cap < 2^31 /\
  0 < a /\ AddrAUS.img_hi <= a-1 /\ a+cap <= 2^47 /\ (sp <= a-1 \/ a+cap <= lo) /\
  (forall x, a-1 <= x < a+cap -> ~ MemRel.in_franges (GzDeflCallSAU.gzd_strm_rngsA map pv ds) x) /\
  (forall x, a-1 <= x < a+cap -> ~ MemRel.in_franges (Fake.fake_out l) x) /\
  GzDeflCallSAU.gzd_slice_okA r m a cap /\
  (exists k, In k lbl /\ ab3_addr k <= a /\ a+cap <= ab3_addr k + ab3_size k).

Section Prepare.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  Lemma output_arguments map l r st lb lbl fk m g p lo sp z ds b bytes k q n tail :
    GzStateBlkA.gz_in_heapA map g lbl -> GzStateBlkA.blk_isA map (gz_self g) p 248 ->
    Heap.AHEAP AI l r st (GzCallAU.gz_blocksA lb lbl fk) m -> ATOP <= lo ->
    gz_strm g = GzDef z ds -> gz_out g = Some (b,bytes) -> map b = Some k -> In k lbl ->
    0 <= q -> q+n <= ab3_size k -> 0 <= n < 2^31 ->
    rw_cells psegsAUS m (ab3_addr k+q) [CB (Z.to_nat n) tail] ->
    output_ok map l r m lo (p+136) ds sp (ab3_addr k+q) n tail (lb++lbl).
  Proof.
    intros owned self heap floor state out lookup listed start end_ bound room.
    assert (member : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lbl fk)).
    { apply in_or_app. left. apply in_map. apply in_or_app. now right. }
    destruct (GzipStreamWindowAU.buffer_location l r st _ m k heap member) as (above & upper & fake).
    pose proof (@ATOP_hi rc) as top.
    unfold output_ok. split; [exact room|]. split; [exact bound|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [right; lia|].
    split; [eapply GzipStreamWindowAU.buffer_misses_stream; [exact owned|exact heap|exact self|exact state|right;exact out|exact lookup|lia|lia]|].
    split; [intros addr haddr; apply fake; lia|]. split.
    - eapply GzipStreamWindowAU.output_shadow; [exact heap|exact member|lia|lia].
    - exists k. split; [apply in_or_app; now right|lia].
  Qed.

  Lemma prepare dr ir l r st d lb lbl fk m g p lo sp ext :
    let map := bmapA (DState.d_blocks d) lbl in
    let src := GzWrite_m.in_src g ext in
    GzWriteSAU.gz_whandle_cAU dr ir m d lbl p g -> gz_size g <> 0 -> gz_direct g = 0 ->
    Heap.AHEAP AI l r st (GzCallAU.gz_blocksA lb lbl fk) m -> ATOP <= lo ->
    (gz_avail_in g = 0 \/ exists q, gz_next_in g = GpBuf q) ->
    exists z ds input output tail,
      (exists b bytes k q, gz_out g = Some (b,bytes) /\ map b = Some k /\ gz_next_out g = GpBuf q /\ output = ab3_addr k + q) /\
      gz_strm g = GzDef z ds /\ GzDinvDef.gz_dinv z ds /\ DeflateState.ds_gzhead ds = 0 /\
      GzDeflCvSAU.gzd_cv_strmA dr m d lb lbl (p+136) z ds /\ ZIface.zlength src = gz_avail_in g /\
      GzDeflCallSAU.gzd_cursorsA m (p+136) input (ZIface.zlength src) output (gz_avail_out g) /\
      input_ok map l r m lo (p+136) ds sp input src /\
      output_ok map l r m lo (p+136) ds sp output (gz_avail_out g) tail (lb++lbl) /\
      (forall x, output-1 <= x < output+gz_avail_out g -> src <> [] ->
        ~ (input-1 <= x < input+ZIface.zlength src)).
  Proof.
    intros map src handle size direct heap floor internal.
    destruct (GzipStreamWindowAU.buffers dr ir m d lb lbl p g handle size direct)
       as (z & ds & b & bytes & k & q & raw & tail & state & invariant & nohead & stream & out &
       lookup & listed & next & q0 & qhi & fits & cap & bound & cursor & _ & _ & room).
    pose proof handle as (_ & rep & _ & _ & owned).
    destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
    change (map b = Some k) in lookup.
    assert (as_listed : forall j, In j lbl -> In (GzCallAU.to_ablockS j) (GzCallAU.gz_blocksA lb lbl fk)).
    { intros j member. apply in_or_app. left. apply in_map. apply in_or_app. now right. }
    pose proof (@ATOP_hi rc) as top.
    set (output := ab3_addr k + q) in *.
    assert (out_addr : exists b bytes k q, gz_out g = Some (b,bytes) /\ map b = Some k /\ gz_next_out g = GpBuf q /\ output = ab3_addr k+q).
    { exists b,bytes,k,q. repeat split; assumption. }
    assert (output_args : output_ok map l r m lo (p+136) ds sp output (gz_avail_out g) tail (lb++lbl)).
    { unfold output. eapply output_arguments; [exact owned|exact self|exact heap|exact floor|exact state|exact out|exact lookup|exact listed|lia|lia|exact bound|exact room]. }
    destruct (Z.eq_dec (gz_avail_in g) 0) as [empty|active].
    - assert (none : src = []) by (unfold src, GzWrite_m.in_src; rewrite empty; now destruct (gz_next_in g)).
      exists z, ds, (bv_unsigned (wa raw)), output, tail. rewrite none.
      split; [exact out_addr|]. split; [exact state|]. split; [exact invariant|]. split; [exact nohead|]. split; [exact stream|].
      cbn [ZIface.zlength length]. rewrite empty in cursor |- *. split; [reflexivity|].
      split; [unfold GzDeflCallSAU.gzd_cursorsA,wa in *; now rewrite Z_to_bv_bv_unsigned|].
      split; [|split; [exact output_args|congruence]]. unfold input_ok,ZIface.zlength.
      cbn [length]. pose proof (bv_unsigned_in_range _ (wa raw)) as raw_range. unfold bv_modulus in raw_range.
      split; [unfold bytes_at; cbn; split; [lia|split; [lia|intros i hi; lia]]|].
      split; [constructor|]. split; [lia|]. split; [congruence|lia].
    - destruct internal as [wrong|(qi & at_q)]; [contradiction|].
      assert (available : 0 < gz_avail_in g).
      { destruct handle as (_ & rep & _). destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & ranges & _).
        destruct ranges as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [a _] & _). lia. }
      destruct (GzipDirectInputAU.internal_input dr ir m d lbl p g qi ext handle size at_q available)
        as (bi & ib & ki & input_b & mapped & in_list & qi0 & in_fits & in_bound & _ & len & vals & field & physical).
      change (map bi = Some ki) in mapped.
      set (inp := ab3_addr ki + qi) in *.
      assert (count : ZIface.zlength src = gz_avail_in g) by (unfold ZIface.zlength,src; rewrite len, Z2Nat.id; lia).
      destruct (GzipStreamWindowAU.buffer_location l r st _ m ki heap (as_listed ki in_list)) as (above_i & top_i & fake_i).
      exists z, ds, inp, output, tail. split; [exact out_addr|]. split; [exact state|]. split; [exact invariant|]. split; [exact nohead|].
      split; [exact stream|]. split; [exact count|]. rewrite count.
      split; [destruct cursor as (_ & rest); split; [now rewrite Z.add_0_r|exact rest]|].
      split.
      + unfold input_ok. rewrite count. split; [exact physical|]. split; [exact vals|]. split; [exact in_bound|]. split.
        * intros _. unfold inp. split; [lia|]. split; [lia|]. split; [lia|]. split; [right; lia|]. split.
          -- eapply GzipStreamWindowAU.buffer_misses_stream; [exact owned|exact heap|exact self|exact state|left;exact input_b|exact mapped|lia|lia].
          -- intros addr haddr. apply fake_i. lia.
        * intros _. unfold inp. eapply GzipStreamWindowAU.output_shadow; [exact heap|exact (as_listed ki in_list)|lia|lia].
      + split; [exact output_args|]. intros addr outside _ inside.
        assert (distinct : List.NoDup (gz_blks g)) by (apply base.NoDup_ListNoDup; exact (proj1 owned)).
        pose proof (GzCompModelL.comp_in_ne_out g bi ib b bytes distinct input_b out) as ne.
        destruct (GzipStreamWindowAU.listed_gap l r st lb lbl fk m map g bi b ki k owned heap
          (or_intror (GzStateP.in_owned_in g bi ib input_b)) (or_intror (GzStateP.in_owned_out g b bytes out))
          ne mapped lookup); unfold inp,output in *; lia.
  Qed.
End Prepare.
