(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem RunConst Step InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion Shadow ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipDecompSlices.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzDpostSeqA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzInflCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_uwhookA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompBuffersA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image:=psegsAS. Local Notation AI:=AInstanceFSA.AI_SA.
Local Notation buf:=GzStateA.buf_okA.
Section Live.
Context {rc:runConstT}.
Variables (L:ABase.alayout) (R:ExecF.footprint) (st:AsanCtrl.astate)
  (bl:list (N*(AsanCtrl.aptr*Z))) (lb lib:list (AsanCtrl.aptr*Z*Z)) (fk:list ABase.ablock)
  (mf:word->option byte).
Local Notation table:=(bmapA bl lib).
Local Notation bs:=(GzCallA.gz_blocksA lb lib fk).
Hypothesis heap:AMalloc_iface.AHEAP AI L R st bs mf.

Lemma bytes id a n : blk_isA table id a n -> 0<n ->
  wr_at image mf a n /\ GzStateA.blk_shA mf a n /\ AddrAS.img_hi<=a.
Proof.
  intros (obj & hit & start & room) positive.
  assert (listed:In (GzCallA.to_ablockS obj) bs) by
    (apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit).
  destruct obj as [[ptr base] len]. change (base=a) in start;subst base.
  change (n<=len) in room.
  destruct (AMalloc_iface.AI_block AI L R st bs mf ptr a len heap listed) as (_ & _ & _ & _ & _ & write & _).
  assert (ins:GzInflCallSA.gzi_in_blocksA (lb++lib) a n).
  { exists (ptr,a,len);split;[apply in_or_app;right;eapply bmapA_In;exact hit|];change (a<=a /\ a+n<=a+len);lia. }
  destruct (GzipDecompBuffersA.placed L R st mf lb lib fk _ _ heap ins) as [range slice].
  destruct (slice a n (Z.le_refl _) (Z.le_refl _) positive) as (shadow & _).
  pose proof (GzCallInstSA.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap listed) as above.
  exact (conj (GzDpostSeqA.wr_at_subA image mf a len a n write (Z.le_refl _) ltac:(lia))
              (conj (conj shadow range) above)).
Qed.

Lemma inactive b s a : blk_isA table b a (Z.of_nat (length s)) -> (0<length s)%nat ->
  buf mf table (Some (b,s)) a 0 0.
Proof.
  intros obj size. destruct (bytes _ _ _ obj ltac:(lia)) as (wr & sh & low).
  destruct (Shadow.rw_cells_of_wr_at image mf _ _ wr (RtCells.no_image_asan _ _ low) ltac:(lia))
    as (fresh & len & contents).
  rewrite Nat2Z.id in contents. split;[exact obj|]. split;[lia|]. split;[lia|]. split;[|exact sh].
  exists [],fresh. eapply rw_cells_recast;[exact contents| | |].
  - cbn [cells_wf cell_wf]. rewrite Nat.sub_0_r in *. rewrite Nat2Z.id in len. auto.
  - cbn [cells_bytes cbytes gz_slice GzStateP.zbytes]. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Theorem input m old b s a off count k :
  blk_isA table b a (Z.of_nat (length s)) -> 0<count -> 0<=k<=count ->
  buf m old (Some (b,s)) a off (off+count) ->
  LazyCallRegion.agrees image (fun x=>a<=x<a+Z.of_nat (length s)) m mf ->
  let bounds:=if count-k =? 0 then (0,0) else (off+k,off+k+(count-k)) in
  buf mf table (Some (b,s)) a (fst bounds) (snd bounds).
Proof.
  intros block positive used (_ & off_fit & fits & (prefix & suffix & old_cells) & old_shadow) kept.
  assert (full:0<Z.of_nat (length s)) by lia.
  destruct (Z.eqb_spec (count-k) 0) as [exhausted|pending].
  - apply inactive;[exact block|lia].
  - cbn [fst snd]. split;[exact block|]. split;[lia|]. split;[lia|]. split.
    + eapply GzipDecompSlices.inbuf_reslice;[lia|exact used|exact fits|].
      eapply A_uwhookA.rw_cells_eqonU;[exact old_cells|].
      intros x window. apply kept. cbn [cells_size csize] in window;lia.
    + exact (proj1 (proj2 (bytes _ _ _ block full))).
Qed.
End Live.
