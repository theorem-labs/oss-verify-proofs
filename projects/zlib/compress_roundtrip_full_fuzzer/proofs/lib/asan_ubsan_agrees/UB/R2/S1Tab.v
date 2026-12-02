(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.S1Tab — TabOK (S1Fast) for the fixed tables, and the boolean check behind it (            ,           ).

    The fixed tables (fixedtables: lenfix with 9 root bits, distfix with 5) have no links, so the check is the
    root-only one: every entry is a leaf of the right class with code_bits <= root, and every pair of indices that
    agree on the first one's code_bits low bits holds the same entry.  Decided by vm_compute (512 x 512 pairs for
    lenfix).  This is also the non-vacuity       of S1's table premise. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Fast.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition upto (n : Z) : list Z := map Z.of_nat (seq 0 (Z.to_nat n)).

Lemma in_upto : forall n i, 0 <= i < n -> In i (upto n).
Proof.
  intros n i H. unfold upto. apply in_map_iff. exists (Z.to_nat i). split; [lia|]. apply in_seq. lia.
Qed.

Definition leaf_okb (lens : bool) (op : Z) : bool :=
  (if lens then (op =? 0) || ((16 <=? op) && (op <=? 21)) else (16 <=? op) && (op <=? 29))
  || ((Z.land op 16 =? 0) && negb (Z.land op 64 =? 0)).

Lemma leaf_okb_ok : forall lens op, leaf_okb lens op = true -> leaf_ok lens op.
Proof.
  intros lens op H. unfold leaf_okb, leaf_ok in *. apply orb_prop in H. destruct H as [H|H].
  - left. destruct lens.
    + apply orb_prop in H. destruct H as [H|H]; [left; apply Z.eqb_eq; exact H|].
      right. apply andb_prop in H. destruct H as [H1 H2]. apply Z.leb_le in H1, H2. lia.
    + apply andb_prop in H. destruct H as [H1 H2]. apply Z.leb_le in H1, H2. lia.
  - right. apply andb_prop in H. destruct H as [H1 H2]. split; [apply Z.eqb_eq; exact H1|].
    apply negb_true_iff, Z.eqb_neq in H2. exact H2.
Qed.

Definition lenval_b (lens : bool) (e : Z) : bool :=
  negb lens || negb ((16 <=? code_op e) && (code_op e <=? 21))
  || ((3 <=? code_val e) && (code_val e + 2 ^ (code_op e - 16) - 1 <=? 258)).

Lemma lenval_b_ok : forall lens e, lenval_b lens e = true -> lenval_ok lens e.
Proof.
  intros lens e H L R. subst lens. unfold lenval_b in H. cbn [negb orb] in H.
  replace ((16 <=? code_op e) && (code_op e <=? 21)) with true in H
    by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
  cbn [negb orb] in H. apply andb_prop in H. destruct H as [H1 H2]. apply Z.leb_le in H1, H2. lia.
Qed.

(** The root-only check of a table given as a function. *)
Definition fixb (g : Z -> Z) (root : Z) (lens : bool) : bool :=
  forallb (fun i => leaf_okb lens (code_op (g i)) && lenval_b lens (g i) && (code_bits (g i) <=? root))
          (upto (2 ^ root))
  && forallb (fun j => forallb (fun j' => negb (j' mod 2 ^ code_bits (g j) =? j mod 2 ^ code_bits (g j))
                                          || (g j' =? g j)) (upto (2 ^ root))) (upto (2 ^ root)).

Lemma TabOK_of_fixb : forall s p root lens g,
  1 <= root <= 15 -> (forall i, code_at s p i = g i) -> fixb g root lens = true -> TabOK s p root lens.
Proof.
  intros s p root lens g Hr Hg H. unfold fixb in H. apply andb_prop in H. destruct H as [H1 H2].
  rewrite forallb_forall in H1, H2. unfold TabOK. split; [exact Hr|]. split.
  - intros j j' Hj Hj' Heq. rewrite !Z.add_0_l in *. rewrite !Hg in *.
    specialize (H2 j (in_upto _ _ Hj)). rewrite forallb_forall in H2. specialize (H2 j' (in_upto _ _ Hj')).
    apply orb_prop in H2. destruct H2 as [H2|H2].
    + rewrite Heq, Z.eqb_refl in H2. discriminate H2.
    + apply Z.eqb_eq. exact H2.
  - intros i Hi. left. rewrite !Hg. specialize (H1 i (in_upto _ _ Hi)). apply andb_prop in H1.
    destruct H1 as [H1a H1b]. apply andb_prop in H1a. destruct H1a as [H1a H1v].
    split; [split; [apply leaf_okb_ok; exact H1a | apply lenval_b_ok; exact H1v] | apply Z.leb_le; exact H1b].
Qed.

Lemma lenfix_fixb : fixb (fun i => arr_get lenfix_a i) 9 true = true.
Proof. vm_compute. reflexivity. Qed.

Lemma distfix_fixb : fixb (fun i => arr_get distfix_a i) 5 false = true.
Proof. vm_compute. reflexivity. Qed.

Theorem TabOK_lenfix : forall s, TabOK s CLenfix 9 true.
Proof. intros s. apply (TabOK_of_fixb s CLenfix 9 true (fun i => arr_get lenfix_a i)); [lia | reflexivity | exact lenfix_fixb]. Qed.

Theorem TabOK_distfix : forall s, TabOK s CDistfix 5 false.
Proof. intros s. apply (TabOK_of_fixb s CDistfix 5 false (fun i => arr_get distfix_a i)); [lia | reflexivity | exact distfix_fixb]. Qed.

(** At any state after fixedtables, both tables satisfy S1's premise. *)
Corollary TabOK_fixedtables : forall s,
  TabOK (fixedtables s) (is_lencode (fixedtables s)) (is_lenbits (fixedtables s)) true
  /\ TabOK (fixedtables s) (is_distcode (fixedtables s)) (is_distbits (fixedtables s)) false.
Proof. intros s. split; [apply TabOK_lenfix | apply TabOK_distfix]. Qed.

End RtBudS.
