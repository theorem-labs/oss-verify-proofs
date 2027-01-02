(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate DslBytes to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ZIface.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Bool.
From Stdlib Require Import Strings.String Strings.Ascii.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

 
 
 

Definition byte := Z.

Definition two8  : Z := 256.
Definition two16 : Z := 65536.
Definition two32 : Z := 4294967296.
Definition two64 : Z := 18446744073709551616.



Definition ones8  : Z := 255.
Definition ones32 : Z := 4294967295.
Definition ones64 : Z := 18446744073709551615.
Definition m8  (x : Z) : Z := Z.land x ones8.
Definition m32 (x : Z) : Z := Z.land x ones32.
Definition m64 (x : Z) : Z := Z.land x ones64.

Lemma m8_mod x : m8 x = x mod two8.
Proof. unfold m8, ones8. change 255 with (Z.ones 8). rewrite Z.land_ones by (compute; discriminate). reflexivity. Qed.
Lemma m32_mod x : m32 x = x mod two32.
Proof. unfold m32, ones32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by (compute; discriminate). reflexivity. Qed.
Lemma m64_mod x : m64 x = x mod two64.
Proof. unfold m64, ones64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by (compute; discriminate). reflexivity. Qed.

 
Definition shr64 (x : Z) (k : Z) : Z := Z.shiftr x k.
Definition shl64 (x : Z) (k : Z) : Z := m64 (Z.shiftl x k).

 
 
 



Definition fnv_basis : Z := 1469598103934665603.
Definition fnv_prime : Z := 1099511628211.



Definition fnv_step (h : Z) (b : byte) : Z := m64 (fnv_prime * Z.lxor h b).

Lemma fnv_step_spec h b : fnv_step h b = (Z.lxor h b * fnv_prime) mod two64.
Proof. unfold fnv_step. rewrite m64_mod, Z.mul_comm. reflexivity. Qed.

Definition fnv_fold (h : Z) (l : list byte) : Z := fold_left fnv_step l h.

Definition fnv64 (l : list byte) : Z := fnv_fold fnv_basis l.

 
 
 



Fixpoint le_bytes (k : nat) (v : Z) : list byte :=
  match k with
  | O => []
  | S k' => (v mod 256) :: le_bytes k' (v / 256)
  end.

 
Fixpoint le_value (l : list byte) : Z :=
  match l with
  | [] => 0
  | b :: t => b + 256 * le_value t
  end.

 
 
 



Fixpoint udigits_aux (v : Z) (fuel : nat) : list Z :=
  match fuel with
  | O => []
  | S f => if v =? 0 then []
           else udigits_aux (v / 10) f ++ [48 + v mod 10]
  end.

Definition dec_fuel : nat := 24%nat.

 
Definition udecZ (v : Z) : list Z :=
  if v =? 0 then [48] else udigits_aux v dec_fuel.

 
Definition sdecZ (v : Z) : list Z :=
  if v <? 0 then 45 :: udecZ (- v) else udecZ v.

Definition udecN (n : N) : list Z := udecZ (Z.of_N n).

 
Definition hexdigit (d : Z) : Z := if d <? 10 then 48 + d else 87 + d.



Fixpoint hex_aux (k : nat) (v : Z) (acc : list Z) : list Z :=
  match k with
  | O => acc
  | S k' => hex_aux k' (Z.shiftr v 4) (hexdigit (Z.land v 15) :: acc)
  end.

Lemma hex_aux_step k v acc :
  hex_aux (S k) v acc = hex_aux k (v / 16) (hexdigit (v mod 16) :: acc).
Proof.
  cbn [hex_aux]. rewrite Z.shiftr_div_pow2 by discriminate.
  change 15 with (Z.ones 4). rewrite Z.land_ones by discriminate. reflexivity.
Qed.

Definition hex16 (v : Z) : list Z := hex_aux 16 (m64 v) [].



Fixpoint s (str : string) : list Z :=
  match str with
  | EmptyString => []
  | String c rest => Z.of_N (N_of_ascii c) :: s rest
  end.

 
 
 

Fixpoint lengthN {A} (l : list A) : N :=
  match l with
  | [] => 0%N
  | _ :: t => N.succ (lengthN t)
  end.



Fixpoint lsplitN {A} (n : N) (l : list A) : list A * list A :=
  match l with
  | [] => ([], [])
  | x :: t => if (n =? 0)%N then ([], l)
              else let '(a, b) := lsplitN (N.pred n) t in (x :: a, b)
  end.

Definition ltakeN {A} (n : N) (l : list A) : list A := fst (lsplitN n l).
Definition ldropN {A} (n : N) (l : list A) : list A := snd (lsplitN n l).

Fixpoint nthN {A} (n : N) (l : list A) (d : A) : A :=
  match l with
  | [] => d
  | x :: t => if (n =? 0)%N then x else nthN (N.pred n) t d
  end.

 
Fixpoint set_nthN {A} (n : N) (l : list A) (v : A) : list A :=
  match l with
  | [] => []
  | x :: t => if (n =? 0)%N then v :: t else x :: set_nthN (N.pred n) t v
  end.

Fixpoint repeatN_aux {A} (k : nat) (v : A) (acc : list A) : list A :=
  match k with O => acc | S k' => repeatN_aux k' v (v :: acc) end.
Definition repeatN {A} (n : N) (v : A) : list A := repeatN_aux (N.to_nat n) v [].



Definition concat_rev (chunks : list (list byte)) : list byte :=
  fold_left (fun acc c => c ++ acc) chunks [].

 
 
 

Example hex16_ex : hex16 1469598103934665603 = s "14650fb0739d0383".
Proof. vm_compute. reflexivity. Qed.
Example udecZ_ex : udecZ 4096 = s "4096". Proof. reflexivity. Qed.
Example sdecZ_ex : sdecZ (-12) = s "-12". Proof. reflexivity. Qed.
Example fnv_ex : hex16 (fnv64 (s "a")) = s "44bd8ad473cd9906".
Proof. vm_compute. reflexivity. Qed.
Example lsplitN_ex : lsplitN 2 [1;2;3] = ([1;2],[3]) /\ lsplitN 5 [1;2;3] = ([1;2;3],[]).
Proof. split; reflexivity. Qed.
Example le_ex : le_bytes 4 0x01020304 = [4;3;2;1] /\ le_value [4;3;2;1] = 0x01020304.
Proof. split; reflexivity. Qed.
