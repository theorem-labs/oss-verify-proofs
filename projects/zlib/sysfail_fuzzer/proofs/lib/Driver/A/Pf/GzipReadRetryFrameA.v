(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallInstSA GzCallA
  GzWriteSA GzRepsCA GzDpostSeqA GzStateKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrPfA WriterHandleA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module Heap := AMalloc_iface.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2 GzOpenSA GzKeepTransA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require KillKeepSA AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcRetryComposeA PublicWriteFrameA.
Local Notation tab d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (tab d lib) p g).
Local Notation cleared g := (gz_error_m g 0 None None).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzPostFoldA GzFpKeepSA GzRclientInstSA GzCallInstFkSA GzDpostMonoA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadRetryFactsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
Local Notation io := AddrAS.d_sc_io.
Local Notation X d lib p g n := (fun a=>fp d lib p g a \/ GzReadP.in_buf io n a).
Section Nested.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi (Heap.AHEAP AI) C.gzc_sched_repA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun l=>Heap.aresv_ok l resv)).
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (Heap.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).
Lemma cleared_blocks D T L R R1 m st d lb lib fk ra sp tp fc lo B p g st1 d1 now lib1 fc1 d2 :
  pre D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m st1 d1 now lib1 fc1 B R1 ->
  GzCallA.gz_lkeepA d d1 lib lib1 -> GzOpenSA.gz_error_lookup_keepA g d d1 ->
  GzCallA.gz_bkeepA d d1 lib (GzOpenSA.gz_error_xA (tab d lib) p g) ->
  GzCallA.gz_bkeepA d1 d2 lib1 (fp d1 lib1 p (cleared g)) ->
  GzCallA.gz_bkeepA d d2 lib (fp d lib p g).
Proof.
  intros entry hand first keep lookup b1 b2.
  pose proof entry as [(_ & rel & _) _]. pose proof first as [(_ & _ & _ & _ & heap & rel' & _ & _ & _ & _ & member & _) _].
  eapply GzKeepTransA.gz_bkeep_transA with (X1:=fp d lib p g)(X2:=fp d1 lib1 p (cleared g));try eassumption.
  - intros x e old. destruct (b1 x e old) as [kept|lost];[now left|right].
    intros k live ptr a hit;eapply PublicWriteFrameA.w0_errx_fpA;[exact (proj1 (proj2 hand))|exact (lost k live ptr a hit)].
  - intros;assumption.
  - exact (GzipGetcRetryComposeA.error_footprint L R1 now (ModelA.psa_m st1) d d1 lb lib lib1 fk p g rel rel' heap (proj2 hand) keep lookup).
Qed.

Lemma through_handle (Y K:Z->Prop) D T L R R1 R2 m st d lb lib fk ra sp tp fc lo B p g n st1 d1 now lib1 fc1 h st2 d2 final lib2 fc2 :
  0<D -> 0<=n<=32768 -> pre D T L R m st d lb lib fk ra sp tp fc lo B ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st1 d1 now lib1 fc1 B R1 ->
  GzCallA.gz_bkeepA d d1 lib (fp d lib p g) -> GzCallA.gz_lkeepA d d1 lib lib1 ->
  gz_self h=gz_self g ->
  (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b) ->
  (forall a,Y a -> fp d1 lib1 p h a \/ GzReadP.in_buf io n a) -> (forall a,K a -> fp d1 lib1 p h a) ->
  post D sp tp L R1 lb lib1 fk Y lo now st2 d2 final lib2 fc2 B R2 ->
  GzCallA.gz_bkeepA d1 d2 lib1 K -> GzCallA.gz_lkeepA d1 d2 lib1 lib2 ->
  (forall x e,ZHooksD.blk_lookup x (DState.d_blocks d)=Some e ->
    ZHooksD.blk_lookup x (DState.d_blocks d2)=Some e ->
    ZHooksD.blk_lookup x (DState.d_blocks d1)=Some e) ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st2 d2 final lib2 fc2 B R2 /\
  GzCallA.gz_bkeepA d d2 lib (fp d lib p g) /\ GzCallA.gz_lkeepA d d2 lib lib2.
Proof.
  intros deep width entry first b1 k1 self owner writes touches second b2 k2 middle.
  pose proof entry as [(hp & rel & nd & _ & _ & sys & _ & _ & above & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ids & _)].
  pose proof first as [(_ & _ & _ & _ & hp1 & rel1 & _ & _ & _ & _ & live & _) (_ & nd1 & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor). unfold GzCallA.GZA_PAGE in above.
  assert (no_io:forall k,In k lib -> forall a,LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k -> ~GzReadP.in_buf io n a).
  { intros k listed a bound buf.
    assert (member:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;right;exact listed).
    pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp member) as high. change (AddrAS.img_hi<=LibBlkMapA.ab3_addr k) in high.
    assert (io+32768<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity). unfold GzReadP.in_buf in buf;lia. }
  assert (listed:forall k,In k lib -> In k lib1 \/ forall a,LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k -> fp d lib p g a).
  { intros k old. destruct (live k old) as [kept|touched];[now left|right].
    intros a band;destruct (touched a band) as [val|buf];[exact val|exfalso;exact (no_io k old a band buf)]. }
  set (old:=fp d lib p g). set (later:=fp d1 lib1 p h).
  assert (cover:forall a,later a -> old a \/ ~ C.gzc_aclientA AI (GzCallA.gz_blocksA lb lib fk) (bv_unsigned sp) a).
  { intros a changed. apply (GzPostFoldA.gz_win_premiseA (Heap.AHEAP AI) (C.gzc_aclientA AI)
      (GzFpKeepSA.fpk_a_of (Heap.AHEAP AI) (C.gzc_aheap_blk_eqA AI) (GzCallInstFkSA.gzc_aheap_ptr_nodupA AI))
      (GzRclientInstSA.gzc_aclient_freshA AI) (GzCallInstFkSA.gzc_aheap_fk_apartA AI) (C.gzc_aheap_below_lawA AI)
      L L R R1 _ _ d d1 lb lib lib1 fk m now p g h old old (bv_unsigned sp) hp hp1 rel nd rel1 nd1 listed b1 ids self owner
      (fun _ a=>a) (fun _ a=>a) ltac:(lia)).
    exact changed. }
  split.
  - eapply GzPostFoldA.gz_call_post_foldA with (aclientS:=C.gzc_aclientA AI)(Y:=Y);
      first [exact (GzRclientInstSA.gzc_apres_nonclientA AI)|exact (C.gzc_aclient_heapA AI)|idtac].
    + eapply GzDpostSeqA.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact first|exact second].
    + intros a touched. destruct (writes a touched) as [inside|buf];[|left;now right].
      destruct (cover a inside) as [reused|off];[left;now left|now right].
  - split.
    + apply (GzPostFoldA.gz_bkeep_foldA (C.gzc_aclientA AI) (C.gzc_aclient_heapA AI) d d2 lb lib fk old later (bv_unsigned sp));[|exact cover].
      eapply GzKeepTransA.gz_bkeep_transA;[exact b1|exact b2|exact listed|intros;now left|intros a member;right;exact (touches a member)].
    + eapply (GzKeepTransA.gz_lkeep_transA (Heap.AHEAP AI) (C.gzc_aheap_id_eqA AI) d d1 d2 lib lib1 lib2 lb fk L R1 (ModelA.psa_m st1) now);
        eassumption.
Qed.
Lemma diagnostic D T L R R1 R2 m st d lb lib fk ra sp tp fc lo B p g n st1 d1 now lib1 fc1 h st2 d2 final lib2 fc2 :
  0<D -> 0<=n<=32768 -> pre D T L R m st d lb lib fk ra sp tp fc lo B ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st1 d1 now lib1 fc1 B R1 ->
  GzCallA.gz_bkeepA d d1 lib (fp d lib p g) -> GzCallA.gz_lkeepA d d1 lib lib1 ->
  handle now d1 lib1 p h -> gz_self h=gz_self g ->
  (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b) -> DState.d_alloc_n d<=DState.d_alloc_n d1 ->
  post D sp tp L R1 lb lib1 fk (GzOpenSA.gz_error_xA (tab d1 lib1) p h) lo now st2 d2 final lib2 fc2 B R2 ->
  GzCallA.gz_bkeepA d1 d2 lib1 (GzOpenSA.gz_error_xA (tab d1 lib1) p h) -> GzCallA.gz_lkeepA d1 d2 lib1 lib2 ->
  GzipReadRetryFactsA.fresh d1 d2 ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st2 d2 final lib2 fc2 B R2 /\
  GzCallA.gz_bkeepA d d2 lib (fp d lib p g) /\ GzCallA.gz_lkeepA d d2 lib lib2.
Proof.
  intros deep width entry first b1 k1 hand self owner clock second b2 k2 fresh.
  eapply through_handle;[exact deep|exact width|exact entry|exact first|exact b1|exact k1|exact self|exact owner| | |exact second|exact b2|exact k2|].
  - intros a write. left;eapply PublicWriteFrameA.w0_errx_fpA;[exact (proj1 (proj2 hand))|exact write].
  - intros a write. eapply PublicWriteFrameA.w0_errx_fpA;[exact (proj1 (proj2 hand))|exact write].
  - intros x e was now'. destruct (fresh x e now') as [same|high];[exact same|].
    pose proof entry as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [ids _] & _)].
    apply GzLiftSeqP.gzl_lookup_in in was. rewrite Forall_forall in ids. specialize (ids _ was);cbn [fst] in ids;lia.
Qed.
End Nested.
