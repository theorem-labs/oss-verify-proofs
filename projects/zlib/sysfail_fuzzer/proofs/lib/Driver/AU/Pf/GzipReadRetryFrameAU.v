(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU
  GzWriteSAU GzRepsCAU GzDpostSeqAU GzStateKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrPfAU WriterHandleAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 GzOpenSAU GzKeepTransAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcRetryComposeAU PublicWriteFrameAU.
Local Notation tab d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (tab d lib) p g).
Local Notation cleared g := (gz_error_m g 0 None None).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzPostFoldAU GzFpKeepSAU GzRclientInstSAU GzCallInstFkSAU GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadRetryFactsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
Local Notation io := AddrAUS.d_sc_io.
Local Notation X d lib p g n := (fun a=>fp d lib p g a \/ GzReadP.in_buf io n a).
Section Nested.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pre := (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi (AMalloc_iface.AHEAP AI) GzCallInstSAU.gzc_sched_repA
  GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc psegsAUS (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
  GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
  GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
Lemma cleared_blocks D T L R R1 m st d lb lib fk ra sp tp fc lo B p g st1 d1 now lib1 fc1 d2 :
  pre D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m st1 d1 now lib1 fc1 B R1 ->
  GzCallAU.gz_lkeepA d d1 lib lib1 -> GzOpenSAU.gz_error_lookup_keepA g d d1 ->
  GzCallAU.gz_bkeepA d d1 lib (GzOpenSAU.gz_error_xA (tab d lib) p g) ->
  GzCallAU.gz_bkeepA d1 d2 lib1 (fp d1 lib1 p (cleared g)) ->
  GzCallAU.gz_bkeepA d d2 lib (fp d lib p g).
Proof.
  intros entry hand first keep lookup b1 b2.
  pose proof entry as [(_ & rel & _) _]. pose proof first as [(_ & _ & _ & _ & heap & rel' & _ & _ & _ & _ & member & _) _].
  eapply GzKeepTransAU.gz_bkeep_transA with (X1:=fp d lib p g)(X2:=fp d1 lib1 p (cleared g));try eassumption.
  - intros x e old. destruct (b1 x e old) as [kept|lost];[now left|right].
    intros k live ptr a hit;eapply PublicWriteFrameAU.w0_errx_fpA;[exact (proj1 (proj2 hand))|exact (lost k live ptr a hit)].
  - intros;assumption.
  - exact (GzipGetcRetryComposeAU.error_footprint L R1 now (ModelA.psa_m st1) d d1 lb lib lib1 fk p g rel rel' heap (proj2 hand) keep lookup).
Qed.

Lemma through_handle (Y K:Z->Prop) D T L R R1 R2 m st d lb lib fk ra sp tp fc lo B p g n st1 d1 now lib1 fc1 h st2 d2 final lib2 fc2 :
  0<D -> 0<=n<=32768 -> pre D T L R m st d lb lib fk ra sp tp fc lo B ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st1 d1 now lib1 fc1 B R1 ->
  GzCallAU.gz_bkeepA d d1 lib (fp d lib p g) -> GzCallAU.gz_lkeepA d d1 lib lib1 ->
  gz_self h=gz_self g ->
  (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b) ->
  (forall a,Y a -> fp d1 lib1 p h a \/ GzReadP.in_buf io n a) -> (forall a,K a -> fp d1 lib1 p h a) ->
  post D sp tp L R1 lb lib1 fk Y lo now st2 d2 final lib2 fc2 B R2 ->
  GzCallAU.gz_bkeepA d1 d2 lib1 K -> GzCallAU.gz_lkeepA d1 d2 lib1 lib2 ->
  (forall x e,ZHooksD.blk_lookup x (DState.d_blocks d)=Some e ->
    ZHooksD.blk_lookup x (DState.d_blocks d2)=Some e ->
    ZHooksD.blk_lookup x (DState.d_blocks d1)=Some e) ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st2 d2 final lib2 fc2 B R2 /\
  GzCallAU.gz_bkeepA d d2 lib (fp d lib p g) /\ GzCallAU.gz_lkeepA d d2 lib lib2.
Proof.
  intros deep width entry first b1 k1 self owner writes touches second b2 k2 middle.
  pose proof entry as [(hp & rel & nd & _ & _ & sys & _ & _ & above & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ids & _)].
  pose proof first as [(_ & _ & _ & _ & hp1 & rel1 & _ & _ & _ & _ & live & _) (_ & nd1 & _)].
  destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor). unfold GzCallAU.GZA_PAGE in above.
  assert (no_io:forall k,In k lib -> forall a,LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k -> ~GzReadP.in_buf io n a).
  { intros k listed a bound buf.
    assert (member:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;right;exact listed).
    pose proof (GzCallInstSAU.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp member) as high. change (AddrAUS.img_hi<=LibBlkMapA.ab3_addr k) in high.
    assert (io+32768<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity). unfold GzReadP.in_buf in buf;lia. }
  assert (listed:forall k,In k lib -> In k lib1 \/ forall a,LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k -> fp d lib p g a).
  { intros k old. destruct (live k old) as [kept|touched];[now left|right].
    intros a band;destruct (touched a band) as [val|buf];[exact val|exfalso;exact (no_io k old a band buf)]. }
  set (old:=fp d lib p g). set (later:=fp d1 lib1 p h).
  assert (cover:forall a,later a -> old a \/ ~ GzCallInstSAU.gzc_aclientA AI (GzCallAU.gz_blocksA lb lib fk) (bv_unsigned sp) a).
  { intros a changed. apply (GzPostFoldAU.gz_win_premiseA (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_aclientA AI)
      (GzFpKeepSAU.fpk_a_of (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_aheap_blk_eqA AI) (GzCallInstFkSAU.gzc_aheap_ptr_nodupA AI))
      (GzRclientInstSAU.gzc_aclient_freshA AI) (GzCallInstFkSAU.gzc_aheap_fk_apartA AI) (GzCallInstSAU.gzc_aheap_below_lawA AI)
      L L R R1 _ _ d d1 lb lib lib1 fk m now p g h old old (bv_unsigned sp) hp hp1 rel nd rel1 nd1 listed b1 ids self owner
      (fun _ a=>a) (fun _ a=>a) ltac:(lia)).
    exact changed. }
  split.
  - eapply GzPostFoldAU.gz_call_post_foldA with (aclientS:=GzCallInstSAU.gzc_aclientA AI)(Y:=Y);
      first [exact (GzRclientInstSAU.gzc_apres_nonclientA AI)|exact (GzCallInstSAU.gzc_aclient_heapA AI)|idtac].
    + eapply GzDpostSeqAU.gz_call_post_transA;[apply GzCallInstSAU.gzc_apres_transA|apply GzCallInstSAU.gzc_apres_monoA|apply GzCallInstSAU.gzc_apres_listA|exact first|exact second].
    + intros a touched. destruct (writes a touched) as [inside|buf];[|left;now right].
      destruct (cover a inside) as [reused|off];[left;now left|now right].
  - split.
    + apply (GzPostFoldAU.gz_bkeep_foldA (GzCallInstSAU.gzc_aclientA AI) (GzCallInstSAU.gzc_aclient_heapA AI) d d2 lb lib fk old later (bv_unsigned sp));[|exact cover].
      eapply GzKeepTransAU.gz_bkeep_transA;[exact b1|exact b2|exact listed|intros;now left|intros a member;right;exact (touches a member)].
    + eapply (GzKeepTransAU.gz_lkeep_transA (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_aheap_id_eqA AI) d d1 d2 lib lib1 lib2 lb fk L R1 (ModelA.psa_m st1) now);
        eassumption.
Qed.
Lemma diagnostic D T L R R1 R2 m st d lb lib fk ra sp tp fc lo B p g n st1 d1 now lib1 fc1 h st2 d2 final lib2 fc2 :
  0<D -> 0<=n<=32768 -> pre D T L R m st d lb lib fk ra sp tp fc lo B ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st1 d1 now lib1 fc1 B R1 ->
  GzCallAU.gz_bkeepA d d1 lib (fp d lib p g) -> GzCallAU.gz_lkeepA d d1 lib lib1 ->
  handle now d1 lib1 p h -> gz_self h=gz_self g ->
  (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b) -> DState.d_alloc_n d<=DState.d_alloc_n d1 ->
  post D sp tp L R1 lb lib1 fk (GzOpenSAU.gz_error_xA (tab d1 lib1) p h) lo now st2 d2 final lib2 fc2 B R2 ->
  GzCallAU.gz_bkeepA d1 d2 lib1 (GzOpenSAU.gz_error_xA (tab d1 lib1) p h) -> GzCallAU.gz_lkeepA d1 d2 lib1 lib2 ->
  GzipReadRetryFactsAU.fresh d1 d2 ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st2 d2 final lib2 fc2 B R2 /\
  GzCallAU.gz_bkeepA d d2 lib (fp d lib p g) /\ GzCallAU.gz_lkeepA d d2 lib lib2.
Proof.
  intros deep width entry first b1 k1 hand self owner clock second b2 k2 fresh.
  eapply through_handle;[exact deep|exact width|exact entry|exact first|exact b1|exact k1|exact self|exact owner| | |exact second|exact b2|exact k2|].
  - intros a write. left;eapply PublicWriteFrameAU.w0_errx_fpA;[exact (proj1 (proj2 hand))|exact write].
  - intros a write. eapply PublicWriteFrameAU.w0_errx_fpA;[exact (proj1 (proj2 hand))|exact write].
  - intros x e was now'. destruct (fresh x e now') as [same|high];[exact same|].
    pose proof entry as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [ids _] & _)].
    apply GzLiftSeqP.gzl_lookup_in in was. rewrite Forall_forall in ids. specialize (ids _ was);cbn [fst] in ids;lia.
Qed.
End Nested.
