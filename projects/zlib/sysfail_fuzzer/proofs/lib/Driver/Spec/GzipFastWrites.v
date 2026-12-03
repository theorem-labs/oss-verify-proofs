(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia FMapPositive.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
Local Open Scope Z_scope.

Definition binding (a:arr) i :=
  if arr_inb a i then PositiveMap.find (arr_key i) (snd a) else None.

Lemma empty n f i : binding (arr_init n f) i=None.
Proof. unfold binding; cbn [snd arr_init]; rewrite PositiveMap.gempty. now destruct (arr_inb _ i). Qed.

Lemma binding_set_other a i j v : i<>j -> binding (arr_set a i v) j = binding a j.
Proof.
  destruct a as [[n default] contents]. intros different. unfold binding, arr_set, arr_inb, arr_len.
  cbn [fst snd]. destruct ((0<=?i) && (i<?n)) eqn:live; cbn [fst snd]; [|reflexivity].
  destruct ((0<=?j) && (j<?n)) eqn:other; [|reflexivity]. apply PositiveMap.gso.
  apply Bool.andb_true_iff in live as [low _]. apply Bool.andb_true_iff in other as [low' _].
  apply Z.leb_le in low. apply Z.leb_le in low'. intros eq;apply different;apply arr_key_inj;congruence.
Qed.

Lemma binding_set_self a i v : 0<=i<arr_len a -> binding (arr_set a i v) i=Some v.
Proof.
  intros range. pose proof (proj2 (arr_inb_spec a i) range) as live.
  destruct a as [[n default] contents]. unfold binding, arr_inb, arr_set, arr_len in *.
  cbn [fst snd] in *. rewrite live; cbn [fst snd];rewrite live. apply PositiveMap.gss.
Qed.

Definition untouched (before after:word->option byte) p n ob :=
  forall x, p<=bv_unsigned x<p+n -> binding ob (bv_unsigned x-p)=None -> after x=before x.

Lemma initial m p n ob : untouched m m p n ob.
Proof. intros x range absent;reflexivity. Qed.

Lemma disjoint before m m' p n ob F : untouched before m p n ob -> agree_out F m m' ->
  disj_franges F p n -> untouched before m' p n ob.
Proof. intros prior frame apart x range absent;rewrite frame;[exact (prior x range absent)|now apply apart]. Qed.

Lemma store_other before m p n ob addr values : untouched before m p n ob ->
  0<=addr -> addr+Z.of_nat (length values)<=2^64 ->
  (addr+Z.of_nat (length values)<=p \/ p+n<=addr) ->
  untouched before (wbytes m (zw addr) values) p n ob.
Proof. intros prior low bound separate x inside absent;rewrite wbytes_inside by lia;now apply prior. Qed.

Lemma write before m p n ob i v represented : untouched before m p n ob -> arr_len ob=n ->
  0<=p -> p+n<=2^64 -> 0<=i<n ->
  untouched before (wbytes m (zw (p+i)) (Z_to_le_bytes 1 v)) p n (arr_set ob i represented).
Proof.
  intros prior size low bound fits x range absent.
  assert (different:i<>bv_unsigned x-p).
  { intros same;rewrite <- same, binding_set_self in absent by lia;discriminate. }
  rewrite binding_set_other in absent by exact different.
  rewrite wbytes_inside; [now apply prior|lia|rewrite length_Z_to_le_bytes;cbn;lia|].
  rewrite length_Z_to_le_bytes;cbn;lia.
Qed.
