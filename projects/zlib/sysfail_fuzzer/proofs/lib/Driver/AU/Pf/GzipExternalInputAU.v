(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require base.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.Pf.GzDeflCvPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzWriteSAU GzDeflCallSAU
  TrampSysStmt2SAU LayoutA ShadowA WriteKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDirectInputAU.
Import ListNotations.
Local Open Scope Z_scope.

Lemma slices m rng a n : 0 < a -> 0 < n -> TrampSysStmt2SAU.buf_asanA m rng a n ->
  a+n <= 2^47 /\ GzDeflCallSAU.gzd_slice_okA rng m a n.
Proof.
  intros pos count [zero|(shadow & window & footprint & area)]; [lia|].
  pose proof (proj1 window) as bounds. change (LayoutA.amem_rng a (n+8)) in bounds.
  assert (limit : a+n <= 2^47) by (unfold LayoutA.amem_rng, ShadowA.SHB in bounds; lia).
  split; [exact limit|]. intros b k start stop positive.
  split; [apply (WriteKitA.wk_shz_sub m a n b k); [lia|exact start|exact positive|exact stop|lia|exact shadow]|].
  split; [eapply WriteKitA.wk_asan_win_sub; [exact window|lia|lia|lia]|].
  split; [eapply rng_sub; [exact area|lia|lia]|].
  eapply WriteKitA.wk_win_shad_rng_sub; [exact footprint|lia|lia|lia|lia].
Qed.

Lemma stream_owned map lbl p g z ds x :
  GzStateBlkA.gz_in_heapA map g lbl -> gz_strm g = GzDef z ds ->
  MemRel.in_franges (GzDeflCallSAU.gzd_strm_rngsA map (p+136) ds) x ->
  GzStateBlkA.gzfpA map p g x.
Proof.
  intros (distinct & _) state physical.
  destruct (GzDeflCvPfA.dcv_strm_inA map (p+136) ds x physical) as [self|(b & k & live & mapped & range)].
  - left. lia.
  - assert (owned : In b (GzStateP.gz_owned g)).
    { apply GzStateP.in_owned_strm. now rewrite state. }
    right. exists b,k. split; [now right|]. split; [|exact (conj mapped range)].
    apply base.NoDup_ListNoDup in distinct. apply List.NoDup_cons_iff in distinct as [fresh _].
    intros ->. exact (fresh owned).
Qed.

Lemma output_owned map lbl p g b bytes k q n x :
  GzStateBlkA.gz_in_heapA map g lbl -> gz_out g = Some (b,bytes) -> map b = Some k ->
  0 <= q -> q+n <= ab3_size k -> ab3_addr k+q <= x < ab3_addr k+q+n ->
  GzStateBlkA.gzfpA map p g x.
Proof.
  intros (distinct & _) out mapped start stop range.
  pose proof (GzStateP.in_owned_out g b bytes out) as owned. right. exists b,k.
  split; [now right|]. split; [|split; [exact mapped|lia]].
  apply base.NoDup_ListNoDup in distinct. apply List.NoDup_cons_iff in distinct as [fresh _].
  intros ->. exact (fresh owned).
Qed.

Section External.
Context {rc : runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation kept := (GzCallAU.gz_str_keptA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA
  GzCallInstSAU.gzc_sys_fpA (GzCallInstSAU.gzc_aclientA AI)).
Lemma prepare dr ir m d lb lbl fk p g lo sp tp ext l rng st a :
  let map := bmapA (DState.d_blocks d) lbl in
  let blocks := GzCallAU.gz_blocksA lb lbl fk in
  let n := gz_avail_in g in let src := GzWrite_m.in_src g ext in
  GzWriteSAU.gz_whandle_cAU dr ir m d lbl p g -> gz_size g <> 0 -> 0 < n -> gz_next_in g = GpAt a ->
  AMalloc_iface.AHEAP AI l rng st blocks m -> ATOP <= lo -> lo < bv_unsigned sp -> tp = wa GzCallInstSAU.gzc_RATPA ->
  0 < a -> n < 2^31 -> bytes_at psegsAUS m a (GzStateP.zbytes (GzWrite_m.zfirst n ext)) ->
  GzWrite_m.byte_list ext -> n <= Z.of_nat (length ext) -> kept blocks sp tp a n ->
  TrampSysStmt2SAU.buf_asanA m rng a n -> (forall x, a<=x<a+n -> ~ GzStateBlkA.gzfpA map p g x) ->
  ZIface.zlength src = n /\ GzWrite_m.byte_list src /\ bytes_at psegsAUS m a (GzStateP.zbytes src) /\
  rw_cells psegsAUS m (p+136) [C8 (wa a)] /\ (a+n <= lo \/ bv_unsigned sp <= a) /\ a+n <= 2^47 /\
  GzDeflCallSAU.gzd_slice_okA rng m a n /\
  (forall z ds x, gz_strm g = GzDef z ds -> a<=x<a+n ->
     ~ MemRel.in_franges (GzDeflCallSAU.gzd_strm_rngsA map (p+136) ds) x) /\
  (forall b os k q cap x, gz_out g = Some (b,os) -> map b = Some k -> 0<=q -> q+cap<=ab3_size k ->
     ab3_addr k+q <= x < ab3_addr k+q+cap -> ~ (a<=x<a+n)).
Proof.
  intros map blocks n src handle size positive ptr heap floor stack tls pos bound data vals enough client window disjoint.
  pose proof (GzipDirectInputAU.at_entry AI dr ir m d lb lbl fk p g lo sp tp ext l rng st
    handle size positive heap floor stack tls) as raw.
  specialize (raw ltac:(intros b found _; rewrite ptr in found; injection found as <-;
     exact (conj pos (conj bound (conj data (conj vals (conj enough (conj client (conj window disjoint))))))))).
  destruct raw as (bi & ib & ki & facts). rewrite ptr in facts.
  cbn [GzStateP.gz_ptr_val GzWrite_m.ptr_off] in facts.
  destruct facts as (_ & _ & _ & _ & _ & _ & stack_gap & _ & _ & len & valid & field & physical & _).
  destruct (slices m rng a n pos positive window) as [top intervals].
  split; [unfold ZIface.zlength, src; rewrite len, Z2Nat.id; unfold n in *; lia|].
  split; [exact valid|]. split; [exact physical|]. split; [exact field|]. split; [exact stack_gap|].
  split; [exact top|]. split; [exact intervals|].
  destruct handle as (_ & _ & _ & _ & owned). split.
  - intros z ds x state inside live. apply (disjoint x inside). eapply stream_owned; eassumption.
  - intros b os k q cap x output mapped start end_ out_x in_x. apply (disjoint x in_x).
    eapply output_owned; eassumption.
Qed.
End External.
