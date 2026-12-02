(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
Import ListNotations. Local Open Scope nat_scope.

Definition replace_bytes (old:list byte) (i:nat) (bs:list Z) :=
  firstn i old++map (Z_to_bv 8) bs++skipn (i+length bs) old.
Lemma empty old i : replace_bytes old i []=old.
Proof. unfold replace_bytes. cbn [length map app]. rewrite Nat.add_0_r. apply firstn_skipn. Qed.
Lemma size old i bs : i+length bs<=length old -> length (replace_bytes old i bs)=length old.
Proof. unfold replace_bytes;rewrite !length_app,length_firstn,length_map,length_skipn;lia. Qed.
Lemma append old i acc more : i+length acc<=length old ->
  replace_bytes (replace_bytes old i acc) (i+length acc) more=replace_bytes old i (acc++more).
Proof.
  intros fit. unfold replace_bytes. set (prefix:=firstn i old++map (Z_to_bv 8) acc).
  assert (plen:length prefix=i+length acc) by (unfold prefix;rewrite length_app,length_firstn,length_map;lia).
  rewrite (app_assoc (firstn i old) (map (Z_to_bv 8) acc)). fold prefix.
  rewrite <-plen at 1. rewrite firstn_app_exact.
  rewrite skipn_app,skipn_skipn. replace (skipn (i+length acc+length more) prefix) with (@nil byte)
    by (symmetry;apply skipn_all2;lia). cbn [app].
  rewrite length_app,map_app. rewrite <-!app_assoc. rewrite (app_assoc (firstn i old) (map (Z_to_bv 8) acc)). fold prefix.
  f_equal. f_equal. f_equal. lia.
Qed.
