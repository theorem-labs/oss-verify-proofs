(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Footprint.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.WindowUpdate Require Import Core Spec.
Local Open Scope Z_scope.

Lemma ready s src e len width :
  width = uw_ws s -> 1 <= is_wbits s <= 23 ->
  (is_wsize s = 0 \/ is_wsize s = width) ->
  (0 <= is_wnext s /\ (is_wsize s <> 0 -> is_wnext s <= is_wsize s)) ->
  (0 <= is_whave s /\ (is_wsize s <> 0 -> is_whave s <= is_wsize s)) ->
  0 <= len < 2 ^ 31 -> valid (input s src e len).
Proof.
  intros -> Bits Size Next Have Len.
  exact (conj (conj (Z.le_trans _ 1 _ (Z.le_0_1) (proj1 Bits)) (proj2 Bits))
    (conj Size (conj Next (conj Have (proj1 Len))))).
Qed.

Section Link.
Context {s : inflate_state} {src : arr} {e len : Z} {install : inflate_state -> heap -> Prop} {W : region} {m n : heap}.
Local Abbreviation q := (input s src e len).

Lemma evaluate : valid q -> model q = uwc s src e len.
Proof.
  intros (Bits & Size & Next & Have & Len).
  exact (uw_core_eq s src e len Bits Size Next Have Len).
Qed.

Lemma finish : valid q -> install (uwc s src e len) n ->
  Footprint.grows m n -> Footprint.preserves W m n -> updated q install W m n.
Proof.
  intros Good Rep Live Keep. split; [exact Good|].
  rewrite (evaluate Good). exact (conj Rep (conj Live Keep)).
Qed.

Lemma read : updated q install W m n ->
  install (uwc s src e len) n /\ modifies W m n /\ Footprint.grows m n.
Proof.
  intros (Good & Rep & Live & Keep). rewrite (evaluate Good) in Rep.
  exact (conj Rep (conj (Footprint.outside _ _ _ Keep) Live)).
Qed.
End Link.

Lemma direct {s src e len install stack state window m n} :
  updated (input s src e len) install (Footprint.areas stack state window) m n ->
  install (uwc s src e len) n /\ Footprint.grows m n /\
  (forall x, ~ stack x -> ~ state x -> ~ window x -> n x = m x).
Proof.
  intros (Good & Rep & Live & Keep). rewrite (evaluate Good) in Rep.
  exact (conj Rep (conj Live (Footprint.outside3 _ _ _ _ _ Keep))).
Qed.
