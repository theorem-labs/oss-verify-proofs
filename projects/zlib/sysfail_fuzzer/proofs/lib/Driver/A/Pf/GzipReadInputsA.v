(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Mem RunConst FP Cells Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedRead GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA AddrAS GzReadSA GzRepsCA GzStateA GzWriteSA GzCallA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA ShadowKitA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadSourceA GzipReadTransferA GzipReadFrameA GzRdOpsNrPfA
  GzipGetcRangeA GzipGetcBufferA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module P := GzStateP.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation image := psegsAS.
Local Notation wz := (Z_to_bv 64).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation heap := (H.AHEAP AI).
Local Notation buffer := (GzReadSA.buf_preA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA).

Lemma intervals a n b k :
  0<n -> 0<k -> (forall x,a<=x<a+n -> ~ (b<=x<b+k)) -> a+n<=b \/ b+k<=a.
Proof. intros an bk disjoint. destruct (Z_le_gt_dec (a+n) b);[now left|right].
  destruct (Z_le_gt_dec (b+k) a);[assumption|]. exfalso. apply (disjoint (Z.max a b));lia.
Qed.

Lemma owned_in_footprint lm g lib p a :
  gz_in_heapA lm g lib -> gz_blks_fpA lm (gz_ownedA g) a -> gzfpA lm p g a.
Proof.
  intros (uniq & _) (id & k & live & mapped & within).
  apply (proj1 (stdpp.base.NoDup_ListNoDup _)) in uniq.
  change (List.NoDup (gz_self g::gz_ownedA g)) in uniq.
  apply NoDup_cons_iff in uniq as (outside & _).
  right. exists id,k. split;[right;exact live|]. split;[intros ->;contradiction|]. now split.
Qed.

Section Inputs.
Context {rc:runConstT}.
Variable resv : list (Z*Z).
Variables depth ticks : Z.
Local Notation pre := (@GzCallA.gz_call_preA rc image AddrAS.img_lo AddrAS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun l => H.aresv_ok l resv) depth ticks).

Lemma prepare L R m st d lb lib fk ra sp tp fc lo B a0 p g dest n :
  let len:=Z.of_nat n in
  4368<=depth -> pre L R m st d lb lib fk ra sp tp fc lo B -> bv_unsigned a0=p ->
  handle m d lib p g -> gz_mode g=GZ_READ -> gz_skip g=0 -> 0<len<=gz_have g ->
  buffer p g dest len m (bmapA (DState.d_blocks d) lib) tp ->
  (forall x,dest<=x<dest+len -> x<bv_unsigned sp-depth \/ bv_unsigned sp<=x) ->
  rng R dest len -> Callee6a.asan_win m dest len -> CalleeF6a.win_shad_rng R dest len ->
  exists cursor junk,
    GzipReadFrameA.grd_entry_preA a0 sp p 0 m R lo /\
    GzipReadTransferA.copy_pre R (bv_unsigned sp) dest cursor n (P.zbytes (GzipBufferedRead.bytes g len)) junk m /\
    GzipReadTransferA.separation p (bv_unsigned sp) dest cursor n /\
    cursor+len<=bv_unsigned sp-272 /\ rw_cells image m p [C4 (wz (gz_have g))] /\
    rw_cells image m (p+8) [C8 (wz cursor)] /\ rw_cells image m (p+16) [C8 (wz (gz_pos g))] /\
    rw_cells image m (p+120) [C4 (wz (gz_err g))] /\ -2^31<=gz_err g<2^31 /\ gz_have g<2^31.
Proof.
  cbv zeta. intros deep orig file hand read skip take ((junk & dst) & dst_shadow & dst_apart) frame dest_fp win win_fp.
  pose proof (proj1 (proj1 orig)) as hp. pose proof (proj2 hand) as ih.
  set (lm:=bmapA (DState.d_blocks d) lib) in *.
  assert (owned:gz_in_heapA lm g (lb++lib)).
  { destruct ih as (uniq & listed & ids). split;[exact uniq|]. split;[|exact ids].
    intros b member. destruct (listed b member) as (k & map & inside). exists k;split;[exact map|now apply in_or_app;right]. }
  destruct (GzRdOpsNrPfA.nr_entryA (C.gzc_AHEAPA AI) C.gzc_sched_repA C.gzc_rauxv_okA
      C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA
      C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L => H.aresv_ok L resv)
      GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
      ltac:(apply C.gzc_sys_pre_lawA) ltac:(apply C.gzc_aheap_below_lawA)
      ltac:(apply C.gzc_aheap_fp_lawA) ltac:(apply C.gzc_rt_shbase_lawA)
      depth ticks 272 L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) orig (proj1 (proj1 hand)) owned)
      as (inv & stack & geo & fp & p_stack & shadow & (p0 & ptop) & floor & room & blocks).
  destruct (GzipReadSourceA.output L R _ lb lib fk m d p g (Z.of_nat n) hp hand read take) as
    (fits & error & block & have & offset & skip_cell & err_cell & cursor & id & k & member & mapped & base & size &
     ptr & src & src_shadow & src_fp & src_win & src_win_fp).
  pose proof (GzStateA.gz_in_heapA_blk lm g lib id k ih (or_intror member) mapped) as listed.
  pose proof (blocks k (in_or_app _ _ _ (or_intror listed))) as (k0 & ks & ktop).
  pose proof (GzipBufferedRead.bytes_length g (Z.of_nat n) (proj1 ((proj1 (proj2 (proj1 hand))) read)) take) as size_eq.
  assert (length_ok:length (P.zbytes (GzipBufferedRead.bytes g (Z.of_nat n)))=n).
  { unfold P.zbytes. rewrite length_map. lia. }
  specialize (dst_shadow ltac:(lia)) as (ds & dr).
  assert (hs:dest+Z.of_nat n<=p \/ p+248<=dest).
  { apply intervals;[lia|lia|]. intros x inside state. apply (proj1 (dst_apart x inside)). now left. }
  assert (ss:dest+Z.of_nat n<=cursor \/ cursor+Z.of_nat n<=dest).
  { apply intervals;[lia|lia|]. intros x inside source. apply (proj1 (dst_apart x inside)).
    eapply owned_in_footprint;[exact ih|]. exists id,k. split;[exact member|]. split;[exact mapped|lia]. }
  assert (df:dest+Z.of_nat n<=bv_unsigned sp-depth \/ bv_unsigned sp<=dest).
  { pose proof (intervals dest (Z.of_nat n) (bv_unsigned sp-depth) depth ltac:(lia) ltac:(lia)
                  ltac:(intros x inside;specialize (frame x inside);lia)). lia. }
  pose proof orig as [(_ & _ & _ & _ & _ & _ & _ & _ & high & _ & rt & _ & stack_shadow & _ & (stack_fp & _) & _)
                      (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & cap & _)].
  change (ATOP+4096<=lo) in high. pose proof (@RunDraw.atop_range rc).
  pose proof geo as (_ & _ & spmax & _ & image_lo).
  assert (hi:HIGHMEM_LO<=bv_unsigned sp-depth) by (unfold HIGHMEM_LO;lia).
  rewrite Nat2Z.id in dst.
  exists cursor,junk. split.
  - destruct shadow as [null|(shbase & handle_fp)].
    { destruct (proj1 (proj1 hand)) as (pa & ma & ia & oa & nx & s0 & jk & hw & ef & rs & fn & ni & no & ao
        & pad & pad2 & zr1 & zr2 & (self & self_map & addr & extent) & _).
      pose proof (GzStateA.gz_in_heapA_blk lm g lib (gz_self g) self ih (or_introl eq_refl) self_map) as member_self.
      assert (entry:In (GzCallA.to_ablockS self) (GzCallA.gz_blocksA lb lib fk))
        by (apply in_or_app;left;apply in_map,in_or_app;right;exact member_self).
      pose proof (H.AI_block_bounds AI _ _ _ _ _ _ hp entry) as (above & _).
      change (ABase.AIMG_HI<=ab3_addr self) in above. unfold ABase.AIMG_HI in above. lia. }
    rewrite skip in skip_cell. assert (sk:0<=0<2^63) by lia. exact (conj file (conj sk (conj skip_cell (conj block (conj inv
      (conj stack (conj geo (conj fp (conj p_stack (conj shbase handle_fp)))))))))).
  - split.
    + unfold GzipReadTransferA.copy_pre. split;[exact src|]. split;[exact length_ok|]. split;[exact dst|].
      split;[exact src_shadow|]. split;[exact ds|]. split;[exact src_win|]. split;[exact win|]. split;[exact (proj1 rt)|].
      split;[unfold stk_shz0 in *;eapply ShadowKitA.shz0_sub;[| | | | |exact stack_shadow];unfold HIGHMEM_LO in hi;lia|].
      split;[eapply A_zallocA.stk_mapped;[exact stack|exact image_lo|lia|lia]|].
      split;[eapply rng_sub;[exact stack_fp|lia|lia]|]. exact (conj src_fp (conj dest_fp (conj src_win_fp win_fp))).
    + split.
      * unfold GzipReadTransferA.separation. split;[exact dr|]. split;[lia|]. split;[lia|]. split;[exact ss|].
        split;[exact hs|]. split;[lia|]. split;[left;lia|]. split;[left;lia|lia].
      * assert (before:cursor+Z.of_nat n<=bv_unsigned sp-272) by lia.
        exact (conj before (conj have (conj ptr (conj offset (conj err_cell (conj error fits)))))).
Qed.
Lemma unchanged L R m mf st d lb lib fk ra sp tp fc lo B p g dest n :
  4368<=depth -> pre L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g -> 0<n ->
  buffer p g dest n m (bmapA (DState.d_blocks d) lib) tp ->
  munch [(dest,dest+n);(bv_unsigned sp-4368,bv_unsigned sp);(p,p+4);(p+8,p+24)] m mf ->
  GzipGetcRangeA.kept m mf (bmapA (DState.d_blocks d) lib) p g.
Proof.
  intros deep orig hand positive (_ & ds & away) changes.
  set (lm:=bmapA (DState.d_blocks d) lib) in *.
  pose proof (proj1 (proj1 orig)) as hp.
  pose proof (proj2 hand) as ih.
  pose proof orig as [(_ & _ & _ & _ & _ & sys & _ & _ & floor & _) _].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (ATOP+4096<=lo) in floor.
  pose proof (@RunDraw.atop_range rc) as atop.
  pose proof (proj1 (proj1 hand)) as (pa & ma & ia & oa & nx & s0 & jk & hw & ef & rs & fn & ni & no & ao
        & pad & pad2 & zr1 & zr2 & (self & sm & loc & sz) & _).
  assert (bound:forall b k,In b (gz_blks g) -> lm b=Some k ->
     0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k + ab3_size k <= ATOP).
  { intros b k member mapped.
    pose proof (GzStateA.gz_in_heapA_blk lm g lib b k ih member mapped) as listed.
    assert (present:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk))
      by (apply in_or_app;left;apply in_map,in_or_app;right;exact listed).
    exact (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp present). }
  pose proof (bound _ _ (or_introl eq_refl) sm) as self_range.
  assert (region:forall a,p<=a<p+248 \/ gz_blks_fpA lm (gz_ownedA g) a -> 0<=a<ATOP).
  { intros a [inside|(b & k & member & mapped & within)];[lia|].
    specialize (bound b k (or_intror member) mapped). lia. }
  specialize (ds positive) as (_ & dest_range).
  assert (as_shadow:forall a,0<=a<=ATOP -> mf (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a z. assert (band:SHB<=shadow_of a<HIGHMEM_LO)
      by (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    pose proof (proj1 (proj1 hand)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
       _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & pr)).
    apply changes. rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in band;lia).
    clear -dest_range band floor room deep atop pr;cbn [outside fst snd];unfold amem_rng,HIGHMEM_LO,SHB in *;intuition lia. }
  split.
  - intros a member others. apply changes. pose proof (region _ member) as ar.
    rewrite wa_unsigned by lia. assert (disj:~ (dest<=a<dest+n)).
    { intros belongs. apply (proj1 (away _ belongs)). destruct member as [at_file|owned];[now left|].
      eapply owned_in_footprint;[exact ih|exact owned]. }
    clear -others disj ar floor room deep. cbn [GzipGetcBufferA.stores outside fst snd] in *. intuition lia.
  - split;[intros a member;apply as_shadow;pose proof (region _ member);lia|]. intros b k member mapped.
    specialize (bound b k (or_intror member) mapped).
    apply as_shadow. lia.
Qed.
End Inputs.
