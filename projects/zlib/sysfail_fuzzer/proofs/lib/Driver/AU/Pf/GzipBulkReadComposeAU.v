(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzKeepTransAU
  GzPostFoldAU GzFpKeepSAU GzRclientInstSAU GzCallInstFkSAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcCallerAU GzipGetcIdleAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU.
Module Heap:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation tab d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g:=(gzfpA (tab d lib) p g).
Definition disjoint lib (region:Z->Prop) := forall k,In k lib -> forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> ~region a.
Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre:=(GzipGetcCallerAU.pre resv).
Local Notation post:=GzipGetcIdleAU.native_post.

Lemma static lib L R st lb fk m base n :
  Heap.AHEAP AI L R st (GzCallAU.gz_blocksA lb lib fk) m -> base+n<=AddrAUS.img_hi ->
  disjoint lib (GzReadP.in_buf base n).
Proof.
  intros hp small k listed a inside hit.
  assert (mapped:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk)).
  { apply in_or_app;left;apply in_map,in_or_app;now right. }
  pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp mapped) as above.
  change (AddrAUS.img_hi<=ab3_addr k) in above. unfold GzReadP.in_buf in hit;lia.
Qed.

Lemma fake lib L R st lb fk m fb :
  let frame:=B.mkABlock (B.ABFake 0) fb 64 in
  Heap.AHEAP AI L R st (GzCallAU.gz_blocksA lb lib fk) m -> In frame fk -> disjoint lib (GzReadP.in_buf (fb+32) 1).
Proof.
  intros frame hp current k listed a inside hit.
  assert (live:In frame (GzCallAU.gz_blocksA lb lib fk)) by (apply in_or_app;now right).
  assert (mapped:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk)).
  { apply in_or_app;left;apply in_map,in_or_app;now right. }
  pose proof (Heap.AI_blocks_disjoint AI _ _ _ _ _ _ _ hp live mapped ltac:(destruct k as [[id addr] size];discriminate)) as gap.
  change (fb+64<=ab3_addr k \/ ab3_addr k+ab3_size k<=fb) in gap. unfold GzReadP.in_buf in hit;lia.
Qed.

Lemma through_handle (region Y K:Z->Prop) D T L R R1 R2 m st d lb lib fk ra sp tp fc lo B p g st1 d1 now lib1 fc1 h st2 d2 final lib2 fc2 :
  0<D -> disjoint lib region -> pre D T L R m st d lb lib fk ra sp tp fc lo B ->
  post D sp tp L R lb lib fk (fun a=>fp d lib p g a \/ region a) lo m st1 d1 now lib1 fc1 B R1 ->
  GzCallAU.gz_bkeepA d d1 lib (fp d lib p g) -> GzCallAU.gz_lkeepA d d1 lib lib1 ->
  gz_self h=gz_self g ->
  (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b) ->
  (forall a,Y a -> fp d1 lib1 p h a \/ region a) -> (forall a,K a -> fp d1 lib1 p h a) ->
  post D sp tp L R1 lb lib1 fk Y lo now st2 d2 final lib2 fc2 B R2 ->
  GzCallAU.gz_bkeepA d1 d2 lib1 K -> GzCallAU.gz_lkeepA d1 d2 lib1 lib2 ->
  (forall x e,ZHooksD.blk_lookup x (DState.d_blocks d)=Some e ->
    ZHooksD.blk_lookup x (DState.d_blocks d2)=Some e ->
    ZHooksD.blk_lookup x (DState.d_blocks d1)=Some e) ->
  post D sp tp L R lb lib fk (fun a=>fp d lib p g a \/ region a) lo m st2 d2 final lib2 fc2 B R2 /\
  GzCallAU.gz_bkeepA d d2 lib (fp d lib p g) /\ GzCallAU.gz_lkeepA d d2 lib lib2.
Proof.
  intros deep outside entry first b1 k1 self owner writes touches second b2 k2 middle.
  pose proof entry as [(hp & rel & nd & _ & _ & sys & _ & _ & above & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ids & _)].
  pose proof first as [(_ & _ & _ & _ & hp1 & rel1 & _ & _ & _ & _ & live & _) (_ & nd1 & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor). unfold GzCallAU.GZA_PAGE in above.
  assert (listed:forall k,In k lib -> In k lib1 \/ forall a,LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k -> fp d lib p g a).
  { intros k old. destruct (live k old) as [kept|touched];[now left|right].
    intros a band;destruct (touched a band) as [val|buf];[exact val|exfalso;exact (outside k old a band buf)]. }
  set (old:=fp d lib p g). set (later:=fp d1 lib1 p h).
  assert (cover:forall a,later a -> old a \/ ~ C.gzc_aclientA AI (GzCallAU.gz_blocksA lb lib fk) (bv_unsigned sp) a).
  { intros a changed. apply (GzPostFoldAU.gz_win_premiseA (Heap.AHEAP AI) (C.gzc_aclientA AI)
      (GzFpKeepSAU.fpk_a_of (Heap.AHEAP AI) (C.gzc_aheap_blk_eqA AI) (GzCallInstFkSAU.gzc_aheap_ptr_nodupA AI))
      (GzRclientInstSAU.gzc_aclient_freshA AI) (GzCallInstFkSAU.gzc_aheap_fk_apartA AI) (C.gzc_aheap_below_lawA AI)
      L L R R1 _ _ d d1 lb lib lib1 fk m now p g h old old (bv_unsigned sp) hp hp1 rel nd rel1 nd1 listed b1 ids self owner
      (fun _ a=>a) (fun _ a=>a) ltac:(lia)).
    exact changed. }
  split.
  - eapply GzPostFoldAU.gz_call_post_foldA with (aclientS:=C.gzc_aclientA AI)(Y:=Y);
      first [exact (GzRclientInstSAU.gzc_apres_nonclientA AI)|exact (C.gzc_aclient_heapA AI)|idtac].
    + eapply GzDpostSeqAU.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact first|exact second].
    + intros a touched. destruct (writes a touched) as [inside|buf];[|left;now right].
      destruct (cover a inside) as [reused|off];[left;now left|now right].
  - split.
    + apply (GzPostFoldAU.gz_bkeep_foldA (C.gzc_aclientA AI) (C.gzc_aclient_heapA AI) d d2 lb lib fk old later (bv_unsigned sp));[|exact cover].
      eapply GzKeepTransAU.gz_bkeep_transA;[exact b1|exact b2|exact listed|intros;now left|intros a member;right;exact (touches a member)].
    + eapply (GzKeepTransAU.gz_lkeep_transA (Heap.AHEAP AI) (C.gzc_aheap_id_eqA AI) d d1 d2 lib lib1 lib2 lb fk L R1 (ModelA.psa_m st1) now);
        eassumption.
Qed.
End Frame.
