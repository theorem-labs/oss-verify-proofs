(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferPendingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA ZtRepLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Import ListNotations. Local Open Scope Z_scope.
Module Full := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.
Module Tables := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepLawsA.
Module Handles := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.
Module Rep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.
Definition names (d:DS) ps pv := forall j,(j<16)%nat -> nth j ps 0=pv -> h_p (nth j (d_h d) h_empty)<>None ->
  exists z st,h_p (nth j (d_h d) h_empty)=Some (ZO_inf z st).
Definition tracks pv (d:DS) ps la ha := in_lib_arenaA la pv 112 /\ pv mod 8=0 /\
  (forall a,fp_strmA pv a -> ~Tables.tfpA (d_t d) la ha a) /\ names d ps pv.
Definition filed pv m d ps la lbl := exists ha,Full.librepFullAH ha m d ps la lbl /\ tracks pv d ps la ha.
Definition pending pv bytes q m d ps la lbl := exists ha,Full.librepFullAH ha m d ps la lbl /\ in_lib_arenaA la q (zlength bytes) /\
  bytes_at psegsAUS m q (to_bytes bytes) /\
  (forall a,q<=a<q+zlength bytes -> ~Tables.tfpA (d_t d) la ha a) /\
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferPendingAU.distinct d ps q /\ tracks pv d ps la ha.

Lemma of_selected m d ps la lbl ha i pv z ist :
  Full.librepFullAH ha m d ps la lbl -> (i<16)%nat -> nth i ps 0=pv ->
  h_p (nth i (d_h d) h_empty)=Some (ZO_inf z ist) -> pv mod 8=0 -> tracks pv d ps la ha.
Proof.
  intros (_ & [_ slots] & _ & _ & table & _ & _ & _ & distinct & _) small word selected aligned.
  pose proof (slots i small) as (_ & _ & current). rewrite selected,word in current.
  split;[exact (proj1 current)|]. split;[exact aligned|]. split.
  - intros a inside used. eapply (table i a small);[right;now exists z,ist|now rewrite word|exact used].
  - intros j bound pointer live. destruct (Nat.eq_dec j i) as [->|other];[now exists z,ist|].
    exfalso;apply (distinct j i bound small other live ltac:(rewrite selected;discriminate));
      [intros (_ & fd & eq);rewrite selected in eq;discriminate|now rewrite pointer,word].
Qed.

Lemma grant m d ps la lbl ha pv new :
  Full.librepFullAH ha m d ps la lbl -> tracks pv d ps la ha -> tracks pv d ps (new::la) ha.
Proof.
  intros (_ & [tables _] & _ & _ & _ & len & _) ((b & old & addr & size) & aligned & apart & pointers).
  split;[exists b;split;[|tauto]|].
  - unfold Handles.pay_arenaA in *. cbn [length]. replace (S (length la)-4)%nat with (S (length la-4)) by lia. now right.
  - split;[exact aligned|]. split;[|exact pointers]. intros a inside use.
    apply (apart a inside). exact (proj2 (Laws.trepA_arena m (d_t d) la ha new tables ltac:(lia)) a use).
Qed.

Lemma vm pv (d dx:DS) ps la ha : d_h dx=d_h d -> d_t dx=d_t d -> tracks pv d ps la ha -> tracks pv dx ps la ha.
Proof. unfold tracks,names;intros handles tables;now rewrite handles,tables. Qed.

Lemma clear pv (d:DS) ps la ha i : tracks pv d ps la ha -> tracks pv (hclr i d) (set_nthN i ps 0) la ha.
Proof.
  intros (owner & aligned & tables & known). split;[exact owner|]. split;[exact aligned|]. split;[exact tables|].
  unfold names,hclr;cbn [sd_h d_h];rewrite !set_nthN_set_nth. intros j bound word live.
  destruct (Nat.eq_dec j (N.to_nat i)) as [->|other].
  - exfalso;apply live. destruct (Nat.lt_ge_cases (N.to_nat i) (length (d_h d))) as [inside|outside].
    + rewrite nth_set_nth_same by assumption;reflexivity.
    + rewrite nth_overflow;[reflexivity|rewrite length_set_nth;exact outside].
  - rewrite !nth_set_nth_other in * by exact other;now apply known.
Qed.

Lemma insert pv q (d:DS) ps la ha i (e:DslState.handle zobj) :
  tracks pv d ps la ha -> q<>pv -> (i<N.of_nat (length ps))%N ->
  tracks pv (sd_h d (set_nthN i (d_h d) e)) (set_nthN i ps q) la ha.
Proof.
  intros (owner & aligned & tables & known) fresh index.
  split;[exact owner|]. split;[exact aligned|]. split;[exact tables|].
  unfold names;cbn [sd_h d_h];rewrite !set_nthN_set_nth;intros j bound word live.
  destruct (Nat.eq_dec j (N.to_nat i)) as [->|other].
  - rewrite nth_set_nth_same in word by lia;contradiction.
  - rewrite !nth_set_nth_other in * by exact other;now apply known.
Qed.

Definition lookup (d:DS) ps pv (j:nat) :=
  match h_p (nth j (d_h d) h_empty) with None=>false | Some _=>nth j ps 0=?pv end.
Lemma find_address (d:DS) ps pv : names d ps pv ->
  (exists j,(j<16)%nat /\ nth j ps 0=pv /\ exists z ist,h_p (nth j (d_h d) h_empty)=Some (ZO_inf z ist)) \/
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferPendingAU.distinct d ps pv.
Proof.
  intros known. destruct (existsb (lookup d ps pv) (seq 0 16)) eqn:found.
  - apply existsb_exists in found as (j & member & hit). apply in_seq in member. unfold lookup in hit.
    destruct (h_p (nth j (d_h d) h_empty)) eqn:value;[|discriminate].
    apply Z.eqb_eq in hit. left;exists j. split;[lia|]. split;[exact hit|].
    apply known;[lia|exact hit|now rewrite value].
  - right;intros j small live equal.
    assert (hit:existsb (lookup d ps pv) (seq 0 16)=true).
    { apply existsb_exists;exists j;split;[apply in_seq;lia|].
      unfold lookup;destruct (h_p (nth j (d_h d) h_empty));[now apply Z.eqb_eq|contradiction]. }
    congruence.
Qed.
