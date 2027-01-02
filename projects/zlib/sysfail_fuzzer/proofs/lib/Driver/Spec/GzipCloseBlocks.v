(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts ZLiftFactsA ZLiftBridgeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS LibBlkMap LibBlkMapA ZliftBremsS GzipCloseTables.
Import ListNotations.
Open Scope Z_scope.

Local Notation block := (N * (AsanCtrl.aptr * Z))%type.
Local Notation plain := (N * (ProgDeps.bptr * Z))%type.
Module Facts := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.
Local Notation pointer := ZLiftBridgeA.a2bZBA.
Local Notation entry := (ZLiftBridgeA.rnZBA pointer).
Local Lemma lookup b l :
  ZHooksD.blk_lookup b (map entry l) =
  option_map (fun k => (pointer (fst k), snd k)) (ZHooksD.blk_lookup b l).
Proof.
  induction l as [|[id [p n]] l IH]; cbn; [reflexivity|].
  destruct (id =? b)%N; [reflexivity|exact IH].
Qed.
Local Lemma remove_one b l : LibBlkMap.brem b (map entry l) = map entry (LibBlkMapA.bremA b l).
Proof. unfold LibBlkMap.brem, LibBlkMapA.bremA. rewrite lookup. destruct (ZHooksD.blk_lookup b l); [apply ZLiftBridgeA.blk_remove_rnZBA|reflexivity]. Qed.
Local Lemma remove_many ids l : LibBlkMap.brems ids (map entry l) = map entry (LibBlkMapA.bremsA ids l).
Proof. revert l. induction ids as [|b ids IH]; intros l; cbn; [reflexivity|]. rewrite remove_one. apply IH. Qed.
Theorem closed own l t log ps :
  List.NoDup own -> (forall b, In b own -> In b (map fst l)) -> List.NoDup (map fst l) ->
  (forall x, In x (map fst l) -> Z.of_N x < t) -> 0 <= t ->
  GzRunS.gz_events_ok t own [] (rev log) -> length ps = Facts.nZA log ->
  t + Z.of_nat (GzRunS.gz_ntick log) < 2^32 -> GzRunS.gz_kept own (rev log) = [] ->
  ZLiftFactsA.rapplyA (rev log) ps l = LibBlkMapA.bremsA own l.
Proof.
  intros distinct contained ids old nonnegative events grants ticks freed.
  assert (same : map fst (map entry l) = map fst l) by (rewrite map_map; reflexivity).
  pose proof (ZliftBremsS.rapply_brems_kept0_log own (map entry l) t log (map pointer ps)) as H.
  rewrite same, length_map in H.
  specialize (H distinct contained ids old nonnegative events grants ticks freed).
  rewrite remove_many in H. rewrite ZLiftBridgeA.rapplyA_rgenZBA.
  apply (ZLiftBridgeA.map_rn_injZBA pointer ZLiftBridgeA.a2b_injZBA).
  rewrite <- ZLiftBridgeA.rgen_rnZBA, <- ZLiftBridgeA.rapply_rgenZBA. exact H.
Qed.


Lemma mapped_id (bl : list block) lbl b k :
  LibBlkMapA.bmapA bl lbl b = Some k -> In b (map fst bl).
Proof.
  revert lbl. induction bl as [|[i v] bl IH]; intros [|x lbl] h; cbn in h; try discriminate.
  destruct (N.eqb_spec i b); [subst; now left|right; exact (IH lbl h)].
Qed.

Theorem outside_survivors bl lbl own (X : Z -> Prop) :
  LibBlkMapA.lbl_relA bl lbl -> List.NoDup (map fst bl) ->
  List.NoDup (map (fun k => fst (fst k)) lbl) ->
  (forall b c, In b lbl -> In c lbl -> b <> c ->
     LibBlkMapA.ab3_addr b + LibBlkMapA.ab3_size b <= LibBlkMapA.ab3_addr c \/
     LibBlkMapA.ab3_addr c + LibBlkMapA.ab3_size c <= LibBlkMapA.ab3_addr b) ->
  (forall a, X a -> exists b k, In b own /\ LibBlkMapA.bmapA bl lbl b = Some k /\
      LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
  forall a, LibBlkMapA.in_ablk3 (LibBlkMapA.lremsA own bl lbl) a -> ~ X a.
Proof.
  intros rel distinct ptrs disjoint region a (p & survived & range) x.
  destruct (region a x) as (b & k & inside & lookup & bounds).
  assert (p <> k) by (intros ->; exact (GzipCloseTables.lrems_notK own bl lbl k b rel distinct ptrs survived inside lookup)).
  pose proof (disjoint p k (GzipCloseTables.in_lremsK own bl lbl p survived) (LibBlkMapA.bmapA_In _ _ _ _ lookup) H).
  lia.
Qed.
