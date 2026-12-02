(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem PropExec InitMem Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqLocalsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailInputAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image:=psegsAUS.
Local Notation buffer:=GzLeafStateAU.buf_okA.

Lemma inactive m table b contents base lo hi :
  buffer m table (Some (b,contents)) base lo hi -> buffer m table (Some (b,contents)) base 0 0.
Proof.
  intros (block & band & limit & (prefix & suffix & cells) & clean). split;[exact block|].
  split;[lia|]. split;[lia|]. split;[|exact clean].
  destruct (GzipAvailInputAU.flatten _ _ _ _ _ _ _ _ cells) as (flat & l1 & l2 & l3).
  set (all:=prefix++GzStateP.zbytes (gz_slice contents lo hi)++suffix) in *.
  assert (len:length all=length contents) by (unfold all;rewrite !length_app,l1,l2,l3;lia).
  exists [],all. eapply rw_cells_recast;[exact flat| | |].
  - cbn [cells_wf cell_wf];rewrite Nat.sub_0_r;auto.
  - cbn [cells_bytes cbytes GzStateP.zbytes gz_slice];rewrite !app_nil_r;reflexivity.
  - cbn [cells_size csize];lia.
Qed.

Lemma output m mf table bo oo base n bytes old :
  buffer m table (Some (bo,oo)) base 0 0 -> 0<n -> Z.of_nat (length bytes)=n -> length old=length oo -> n<=Z.of_nat (length oo) ->
  (forall a,0<=a<2^47 -> mf (wa (shadow_of a))=m (wa (shadow_of a))) ->
  rw_cells image mf base [CB (length (GzStateP.zbytes bytes)) (GzStateP.zbytes bytes)] ->
  rw_cells image mf (base+n) [CB (length old-length (GzStateP.zbytes bytes)) (skipn (length (GzStateP.zbytes bytes)) old)] ->
  buffer mf table (Some (bo,GzReadM.write_at oo 0 bytes)) base 0 n.
Proof.
  intros (block & _ & _ & _ & (shadow & app)) pos len extent fit agree copied suffix.
  unfold buffer. rewrite GzReadFacts.write_at_length. split;[exact block|]. split;[lia|]. split;[lia|]. split.
  - exists [],(skipn (length (GzStateP.zbytes bytes)) old).
    assert (model:gz_slice (GzReadM.write_at oo 0 bytes) 0 n=bytes).
    { replace n with (Z.of_nat (0+length bytes)) by lia;apply GzReadFacts.write_at_slice0;lia. }
    rewrite model,Z.sub_0_r. unfold GzStateP.zbytes in copied,suffix |- *;rewrite !length_map in copied,suffix |- *.
    replace (Z.to_nat n) with (length bytes) by lia.
    assert (both:=GzqLocalsP.rw_cells_app2 image mf base [CB (length bytes) (map (Z_to_bv 8) bytes)]
       [CB (length oo-length bytes) (skipn (length bytes) old)] copied).
    cbn [cells_size csize] in both;rewrite Nat.add_0_r,len in both;rewrite extent in suffix;specialize (both suffix).
    eapply rw_cells_recast;[exact both| |reflexivity|reflexivity]. cbn [cells_wf cell_wf];rewrite length_map,skipn_length,extent;auto.
  - split;[|exact app]. assert (bound:0<=base /\ base+Z.of_nat (length oo)<=2^47) by (unfold amem_rng,SHB,HIGHMEM_LO in app;lia).
    eapply GzLeafStateAU.shz_agreeA;[lia|exact shadow|apply agree;lia|intros;apply agree;lia].
Qed.
