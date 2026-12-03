(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells SysStep Mem Step Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg GzCallAU GzCallInstSAU GzReadSAU GzStateAU GzWriteSAU GzRepsCAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFake_iface AMalloc_iface FsKit AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcHeadAU GzipGetcBufferedFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Fk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Local Notation image := DAUSImg.psegsAUS.
Local Notation wz := (Z_to_bv 64).
Local Notation sh := ShadowA.shadow_of.
Local Notation fake fb := (B.mkABlock (B.ABFake 0) fb 64).
Local Notation bs := GzCallAU.gz_blocksA.
Local Notation thread := (wz C.gzc_RATPA).
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation marker z := (C1 (Z_to_bv 8 z)).

Section Scratch.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSAU.AI_SA.
Lemma shadow m fb : fb mod 64=0 -> B.ablk fb (fb+64) ->
  rw_cells image m (sh fb) (map (fun z=>marker z) [241;241;241;241;1;243;243;243]) ->
  GzStateAU.blk_shA m (fb+32) 1.
Proof.
  intros al geo bytes. pose proof (B.ablk_lin _ _ geo) as (_ & nonneg & _ & high).
  split.
  - exists 1. split.
    + unfold ShadowA.shz_last_ok. right;Z.div_mod_to_equations;lia.
    + pose proof (proj2 (proj1 (Stdio_pure.rw_cells_app image m (sh fb)
        [marker 241;marker 241;marker 241;marker 241] [marker 1;marker 243;marker 243;marker 243]) bytes)) as suffix.
      pose proof (proj1 (proj1 (Stdio_pure.rw_cells_app image m (sh fb+4) [marker 1] [marker 243;marker 243;marker 243]) suffix)) as one.
      unfold ShadowA.shz_bytes,ShadowA.nshz. replace (fb+32+1-1) with (fb+32) by lia.
      rewrite Z.sub_diag. change (Arr.u8ro image m (sh (fb+32)) [Z_to_bv 8 1]).
      replace (sh (fb+32)) with (sh fb+4) by (unfold sh;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
      exact (rw_cells_bytes_at image m _ _ one).
  - clear -geo nonneg high. unfold LayoutA.amem_rng,B.ablk,ShadowA.SHB,LayoutA.HIGHMEM_LO,B.AIMG_HI,B.KLS in *.
    destruct geo;[left|right];lia.
Qed.

Theorem buffer_live L R mm st lb lib fk fb d p g q depth bound :
  0<fb -> fb mod 64=0 -> B.ablk fb (fb+64) -> H.AHEAP AI L R st (fake fb::bs lb lib fk) mm ->
  rw_cells image mm (sh fb) (map (fun z=>marker z) [241;241;241;241;1;243;243;243]) ->
  handle mm d lib p g -> ATOP<=q-depth -> ATOP<=bound ->
  GzReadSAU.buf_preA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA p g (fb+32) 1 mm (table d lib) thread /\
  (forall a, GzReadP.in_buf (fb+32) 1 a -> ~ (bv_unsigned thread-48<=a<bv_unsigned thread-40)) /\ 0<fb+32 /\
  (forall a, GzReadP.in_buf (fb+32) 1 a -> ~ GzCallAU.gz_locale_fpA loc thread a) /\
  (forall a, GzReadP.in_buf (fb+32) 1 a -> (a<q-depth \/ q<=a) /\ a<bound) /\
  (forall a, GzReadP.in_buf (fb+32) 1 a -> C.gzc_aclientA AI (bs lb lib (fake fb::fk)) q a).
Proof.
  intros pos al geo heap marked hand floor limit.
  pose proof heap as native. rewrite AInstanceFSAU.AI_SA_E in native. destruct native as (_ & _ & _ & active).
  assert (live:In (fake fb) (fake fb::bs lb lib fk)) by now left.
  pose proof (Fk.afake_lb _ _ _ 0 fb 64 active live) as (_ & _ & _ & _ & lower & upper & _ & ceiling & _).
  assert (locale:forall a, GzReadP.in_buf (fb+32) 1 a -> ~ GzCallAU.gz_locale_fpA loc thread a).
  { intros a inside. eapply (C.gzc_aheap_off_localeA AI loc ltac:(split;apply Z.leb_le;reflexivity) _ _ _ _ _ _ _ heap live).
    change (fb<=a<fb+64);unfold GzReadP.in_buf in *;lia. }
  split.
  - split.
    + destruct active as (_ & _ & _ & _ & _ & data & _).
      eapply FsKit.dc_sub;[exact data|lia|lia|lia].
    + split;[intros _;exact (shadow mm fb al geo marked)|].
      intros a within. assert (inside:fb<=a<fb+64) by (unfold GzReadP.in_buf in within;lia).
      split;[|exact (C.gzc_aheap_off_xsysA AI _ _ _ _ _ _ _ heap live inside)].
      intros gz. assert (there:exists k, In k lib /\ LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k).
      { destruct gz as [window|(b & k & _ & _ & map & cell)].
        - destruct (GzipGetcBufferedFrameAU.block mm d lib p g hand) as (k & member & address & size).
          exists k;split;[exact member|lia].
        - exists k;split;[eapply LibBlkMapA.bmapA_In;exact map|exact cell]. }
      destruct there as (k & member & cell).
      assert (listed:In (GzCallAU.to_ablockS k) (fake fb::bs lb lib fk)).
      { right;apply in_or_app;left;apply in_map,in_or_app;now right. }
      pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap live listed ltac:(destruct k as [[id base] n];discriminate)) as apart.
      change (fb+64<=LibBlkMapA.ab3_addr k \/ LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=fb) in apart;lia.
  - split;[intros a inside tls;apply (locale a inside);now left|]. split;[lia|]. split;[exact locale|].
    split;intros a within;unfold GzReadP.in_buf in within.
    + split;[left;lia|lia].
    + right;right;left;exists (fake fb);split;[apply in_or_app;right;now left|change (fb<=a<fb+64);lia].
Qed.

Theorem buffer L R m mm st lb lib fk top lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 d p g q depth bound :
  GzipGetcHeadAU.ready L R m mm st (bs lb lib fk) top lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ->
  handle mm d lib p g -> ATOP<=q-depth -> ATOP<=bound ->
  GzReadSAU.buf_preA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA p g (fb+32) 1 mm (table d lib) thread /\
  (forall a, GzReadP.in_buf (fb+32) 1 a -> ~ (bv_unsigned thread-48<=a<bv_unsigned thread-40)) /\ 0<fb+32 /\
  (forall a, GzReadP.in_buf (fb+32) 1 a -> ~ GzCallAU.gz_locale_fpA loc thread a) /\
  (forall a, GzReadP.in_buf (fb+32) 1 a -> (a<q-depth \/ q<=a) /\ a<bound) /\
  (forall a, GzReadP.in_buf (fb+32) 1 a -> C.gzc_aclientA AI (bs lb lib (fake fb::fk)) q a).
Proof.
  intros (pos & al & geo & _ & _ & heap & _ & _ & _ & _ & _ & _ & marked & _) hand floor limit.
  exact (buffer_live L R mm st lb lib fk fb d p g q depth bound pos al geo heap marked hand floor limit).
Qed.
End Scratch.
