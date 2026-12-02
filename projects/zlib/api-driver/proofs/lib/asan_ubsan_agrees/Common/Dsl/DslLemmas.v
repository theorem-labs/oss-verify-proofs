(* [comment removed for export]

 *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Lemma lengthN_app {A} (l r : list A) : lengthN (l ++ r) = (lengthN l + lengthN r)%N.
Proof. induction l as [|x t IH]; cbn; [reflexivity|rewrite IH; lia]. Qed.

Lemma lengthN_length {A} (l : list A) : lengthN l = N.of_nat (length l).
Proof. induction l as [|x t IH]; cbn; [reflexivity|rewrite IH; lia]. Qed.

Lemma lsplitN_0 {A} (r : list A) : lsplitN 0 r = ([], r).
Proof. destruct r; reflexivity. Qed.

(** The clamp never bites when the count is the prefix's own length. *)
Lemma lsplitN_app_exact {A} (l r : list A) : lsplitN (lengthN l) (l ++ r) = (l, r).
Proof.
  induction l as [|x t IH]; cbn.
  - apply lsplitN_0.
  - destruct (N.succ (lengthN t) =? 0)%N eqn:E; [apply N.eqb_eq in E; lia|].
    rewrite N.pred_succ, IH. reflexivity.
Qed.

Lemma ltakeN_app_exact {A} (l r : list A) : ltakeN (lengthN l) (l ++ r) = l.
Proof. unfold ltakeN. rewrite lsplitN_app_exact. reflexivity. Qed.

Lemma ldropN_app_exact {A} (l r : list A) : ldropN (lengthN l) (l ++ r) = r.
Proof. unfold ldropN. rewrite lsplitN_app_exact. reflexivity. Qed.

Lemma ldropN_2 {A} (a b : A) r : ldropN 2 (a :: b :: r) = r.
Proof. unfold ldropN. cbn. rewrite lsplitN_0. reflexivity. Qed.

Lemma lsplitN_4 {A} (a b c d : A) : lsplitN 4 [a; b; c; d] = ([a; b; c; d], []).
Proof. reflexivity. Qed.

(** cli.c's [cfg_word = buf[0] | buf[1] << 8] recovers a 16-bit value
    from its two little-endian bytes. *)
Lemma word_of_le2 (x : Z) : 0 <= x < 65536 -> x mod 256 + 256 * ((x / 256) mod 256) = x.
Proof.
  intros Hx. rewrite (Z.mod_small (x / 256) 256).
  - pose proof (Z_div_mod_eq_full x 256). lia.
  - split. apply Z.div_pos; lia. apply Z.div_lt_upper_bound; lia.
Qed.

Lemma le_bytes_2 (x : Z) : le_bytes 2 x = [x mod 256; (x / 256) mod 256].
Proof. reflexivity. Qed.

(** Bounded enumeration, for proofs by exhaustive evaluation over byte
    ranges ([vm_compute] on [allZ lo n f] runs [f] on lo .. lo+n-1). *)
Fixpoint allZ (lo : Z) (n : nat) (f : Z -> bool) : bool :=
  match n with O => true | S k => f lo && allZ (lo + 1) k f end.

Lemma allZ_spec : forall n lo f, allZ lo n f = true -> forall z, lo <= z < lo + Z.of_nat n -> f z = true.
Proof.
  induction n as [|k IH]; intros lo f H z Hz; cbn in H.
  - lia.
  - apply andb_prop in H as [H1 H2].
    destruct (Z.eq_dec z lo) as [->|NE]; [exact H1|].
    apply (IH (lo + 1) f H2). lia.
Qed.

Lemma allZ_256 : forall f, allZ 0 256 f = true -> forall z, 0 <= z < 256 -> f z = true.
Proof. intros f H z Hz. apply (allZ_spec 256 0 f H). lia. Qed.

Lemma allZ_256x256 : forall f : Z -> Z -> bool,
  allZ 0 256 (fun x => allZ 0 256 (f x)) = true ->
  forall x y, 0 <= x < 256 -> 0 <= y < 256 -> f x y = true.
Proof. intros f H x y Hx Hy. exact (allZ_256 (f x) (allZ_256 _ H x Hx) y Hy). Qed.
