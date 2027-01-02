(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateGz GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzWriteRun GzCompModelL GzDinvFacts GzCompRunCPf GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDeflBridgeP.
Module GD := GzCompRunCPf.GD.
Import ListNotations.
Local Open Scope Z_scope.

Lemma keep g ext flush z ds ds' zr :
  let src := GzWrite_m.in_src g ext in
  let g' := GzDeflBridgeP.gz_dupd g (zr_strm zr) ds' (zr_output zr) (zr_consumed zr) in
  GzWriteRun.gz_wokwc g -> gz_size g <> 0 -> gz_direct g = 0 -> gz_strm g = GzDef z ds ->
  zlength src = gz_avail_in g -> zlength src < 2^31 -> GzWrite_m.byte_list src ->
  0 <= flush <= 5 -> deflate_gm gz_header_zero ds (mkZCall src (gz_avail_out g) z) flush = (ds',zr) ->
  GzWriteRun.gz_wokwc g' /\ (GzWriteRun.gz_wokw g -> GzWriteRun.gz_wokw g').
Proof.
  intros src g' (relaxed & extra) size compressed stream len bound bytes flags call.
  assert (step : forall data, GzWrite_m.in_src g data = src ->
    GzWrite_m.defl_step g data flush = (g',snd (GzWrite_m.in_adv g data (zr_consumed zr)),zr_rc zr,GzWrite_m.zlen (zr_output zr))).
  { intros data same. rewrite (GzCompModelL.defl_step_dupd _ _ _ _ _ stream),same,call. reflexivity. }
  split.
  - destruct (gz_next_in g) as [q|a] eqn:cursor.
    + assert (same : GzWrite_m.in_src g [] = src) by (unfold src,GzWrite_m.in_src; now rewrite cursor).
      assert (well : GzCompRunCPf.wokBw g).
      { split; [apply GzCompRunCPf.wokB_of_wokc; [exact relaxed|congruence]|exact extra]. }
      destruct (GzCompRunCPf.ds_keep _ _ _ _ _ _ well flags (step [] same)) as (((well' & extra') & _) & _).
      exact (conj (GzCompRunCPf.wokc_of_wokB _ well') extra').
    + assert (same : GzWrite_m.in_src g src = src).
      { unfold GzWrite_m.in_src at 1. rewrite cursor. unfold GzWrite_m.zfirst.
        apply firstn_all2. unfold zlength in len. lia. }
      assert (well : GD.dwok g src).
      { split; [exact (GzCompRunCPf.wokr_of_wokc _ relaxed)|]. split; [exact extra|]. split; [now exists a|].
        unfold zlength,GzWrite_m.zlen in *. split; [lia|]. split; [lia|exact bytes]. }
      destruct (GD.ds_keep_d _ _ _ _ _ _ _ well flags (step src same)) as ((well' & extra' & at' & _) & _).
      exact (conj (GzCompRunCPf.wokc_of_wokr_at _ well' size at') extra').
  - intros strict. assert (same : GzWrite_m.in_src g [] = src).
    { unfold src,GzWrite_m.in_src. destruct (gz_next_in g) as [q|a] eqn:ptr; [reflexivity|].
      pose proof (proj1 strict) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & init).
      destruct (init size) as (_ & _ & [(none & _)|(q & next & _)] & _); [now rewrite none|congruence]. }
    exact (proj1 (proj1 (GzCompRunPf.ds_keep _ _ _ _ _ _ strict flags (step [] same)))).
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZDefKeepG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvBk Deflate.

Lemma blocks ds zc flush ds' zr :
  Deflate.deflateStateCheck ds = false ->
  deflate_gm gz_header_zero ds zc flush = (ds',zr) -> gz_def_blks ds' = gz_def_blks ds.
Proof.
  intros checked call. pose proof (proj1 (ZDefKeepG.deflate_gm_facts _ _ _ _ _ _ call checked)) as same.
  unfold DeflInvBk.bk in same. injection same as self window prev head pending _ _ _.
  unfold gz_def_blks. now rewrite self,window,prev,head,pending.
Qed.
