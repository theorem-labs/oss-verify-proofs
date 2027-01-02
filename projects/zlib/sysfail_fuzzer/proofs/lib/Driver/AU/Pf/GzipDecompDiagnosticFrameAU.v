(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem ZBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzOpenSAU GzDpostSeqAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailOuterAU PublicWriteFrameAU GzipGetcCallerAU GzipGetcIdleAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU.
Module Seq:=GzDpostSeqAU.
Module Frame:=PublicWriteFrameAU.
Local Notation img:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation gd:=GzRepsCAU.gz_defrepCA.
Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation rep:=(GzLeafStateAU.gzrepA gd gi).
Local Notation tab d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation errx d lib p g:=(GzOpenSAU.gz_error_xA (tab d lib) p g).
Local Notation fp d lib p g:=(GzStateBlkA.gzfpA (tab d lib) p g).
Local Notation pre:=GzipGetcCallerAU.pre.
Local Notation post:=GzipGetcIdleAU.native_post.
Section Error.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI:=AInstanceFSAU.AI_SA.
Lemma narrow D T L R m st d lb lib fk ra sp tp fc lo B :
  depth<=D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  pre resv depth T L R m st d lb lib fk ra sp tp fc lo B.
Proof.
  intros bound entry. pose proof (proj1 (proj2 (proj2 (proj2 entry)))) as aligned.
  pose proof (GzipAvailOuterAU.push resv D T depth L R st d lb lib fk lo B ra sp tp fc m (bv_unsigned sp) ra
    entry ltac:(apply Z.ltb_lt;reflexivity) ltac:(lia) ltac:(lia) ltac:(rewrite Z.sub_diag;reflexivity) aligned) as inner.
  now rewrite Z_to_bv_bv_unsigned in inner.
Qed.
Lemma writes D T L R m st d lb lib fk ra sp tp fc lo B p g :
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  rep m (tab d lib) p g -> GzStateBlkA.gz_in_heapA (tab d lib) g lib ->
  (forall a,errx d lib p g a -> AddrAUS.img_hi<=a) /\
  (forall a,0<=a<2^47 -> ~errx d lib p g (shadow_of a)).
Proof.
  intros prepared physical owned. pose proof (proj1 (proj1 prepared)) as heap.
  assert (block:forall a,errx d lib p g a -> exists k,In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk) /\
    ab3_addr k<=a<ab3_addr k+ab3_size k).
  { intros a in_range. destruct (Frame.w0_errx_blkA gd gi _ p g lib m a physical owned in_range) as (k & member & range).
    exists k;split;[apply in_or_app;left;apply in_map,in_or_app;now right|exact range]. }
  split.
  - intros a touch;destruct (block _ touch) as (k & listed & range).
    pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap listed) as low;change (AddrAUS.img_hi<=ab3_addr k) in low;lia.
  - intros a band touch;destruct (block _ touch) as (k & listed & range).
    exact (C.gzc_aheap_off_shadowA AI _ _ _ _ _ k a heap listed band range).
Qed.
Lemma widen D T L R m st d lb lib fk ra sp tp fc lo B p g sx dx mx libx fc' Rx :
  depth<=D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  rep m (tab d lib) p g -> GzStateBlkA.gz_in_heapA (tab d lib) g lib ->
  post depth sp tp L R lb lib fk (errx d lib p g) lo m sx dx mx libx fc' B Rx ->
  post D sp tp L R lb lib fk (errx d lib p g) lo m sx dx mx libx fc' B Rx.
Proof.
  intros bound entry physical owned returned.
  pose proof entry as [(_ & _ & _ & _ & upper & sys & _ & _ & page & _ & _ & _ & sh0 & writable & _)
    (thread & aligned & _ & _ & high & _)]. change (ATOP+4096<=lo) in page.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  pose proof (proj2 (writes D T L R m st d lb lib fk ra sp tp fc lo B p g entry physical owned)) as shadow.
  eapply Seq.gz_call_post_depthA with (aclientS:=C.gzc_aclientA AI)(RATPA:=C.gzc_RATPA)(Dk':=depth);
    [apply C.gzc_apres_clientA|apply C.gzc_aclient_stkshA|apply C.gzc_xsys_off_stkshA|
     change depth with 32768;lia|exact bound|change depth with 32768;Z.div_mod_to_equations;lia|lia|lia|exact thread| |exact returned|].
  - intros larger; eapply (Seq.shok_sub img m (bv_unsigned sp-D) D);[exact (conj sh0 writable)| | | |];change depth with 32768 in *;lia.
  - intros a band;apply shadow;pose proof (@ATOP_lo rc);change depth with 32768 in *;lia.
Qed.
End Error.
