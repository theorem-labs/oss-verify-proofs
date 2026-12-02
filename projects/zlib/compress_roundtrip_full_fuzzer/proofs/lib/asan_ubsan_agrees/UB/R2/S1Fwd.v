(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.S1Fwd — the fast trip's decode, read off by the table classes (            ,           ; S1 of Z1)

    - Op-class bit facts, decided over their (finite) ranges.
    - [dolen] / [dodist] at a leaf do not depend on their fuel; at a root link they take one sub-table step.
    - [fast_trip] = [dolen 1] at the leaf the two-level lookup reaches. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Fast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Bits.
Local Open Scope Z_scope.

(** ** Finite range checks *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma range_check : forall (P : Z -> bool) lo n,
  forallb P (map (fun i => lo + Z.of_nat i) (seq 0 n)) = true -> forall a, lo <= a < lo + Z.of_nat n -> P a = true.
Proof.
  intros P lo n H a Ha. rewrite forallb_forall in H. apply H. apply in_map_iff.
  exists (Z.to_nat (a - lo)). split; [lia|]. apply in_seq. lia.
Qed.

Definition link_b (op : Z) : bool :=
  (Z.land op 16 =? 0) && (Z.land op 64 =? 0) && (Z.land op 240 =? 0) && (Z.land op 32 =? 0).
Lemma link_bits : forall op, 1 <= op <= 15 ->
  Z.land op 16 = 0 /\ Z.land op 64 = 0 /\ Z.land op 240 = 0 /\ Z.land op 32 = 0.
Proof.
  intros op H. assert (B : link_b op = true) by (apply (range_check link_b 1 15); [vm_compute; reflexivity | lia]).
  unfold link_b in B. repeat rewrite andb_true_iff in B. rewrite !Z.eqb_eq in B. tauto.
Qed.

Definition base_b (op : Z) : bool :=
  (Z.land op 16 =? 16) && (Z.land op 32 =? 0) && (Z.land op 64 =? 0) && negb (Z.land op 240 =? 0)
  && (Z.land op 15 =? op - 16) && negb (op =? 0).
Lemma base_bits : forall op, 16 <= op <= 31 ->
  Z.land op 16 = 16 /\ Z.land op 32 = 0 /\ Z.land op 64 = 0 /\ Z.land op 240 <> 0 /\ Z.land op 15 = op - 16
  /\ op <> 0.
Proof.
  intros op H. assert (B : base_b op = true) by (apply (range_check base_b 16 16); [vm_compute; reflexivity | lia]).
  unfold base_b in B. repeat rewrite andb_true_iff in B. rewrite !negb_true_iff, !Z.eqb_eq, !Z.eqb_neq in B. tauto.
Qed.

Definition inv_b (op : Z) : bool :=
  negb ((Z.land op 16 =? 0) && negb (Z.land op 64 =? 0)) || (negb (op =? 0) && negb (Z.land op 240 =? 0)).
Lemma inv_bits : forall op, 0 <= op <= 255 -> Z.land op 16 = 0 -> Z.land op 64 <> 0 ->
  op <> 0 /\ Z.land op 240 <> 0.
Proof.
  intros op H H16 H64. assert (B : inv_b op = true) by (apply (range_check inv_b 0 256); [vm_compute; reflexivity | lia]).
  unfold inv_b in B. rewrite H16 in B. apply Z.eqb_neq in H64. rewrite H64 in B. cbn [Z.eqb negb andb orb] in B.
  rewrite andb_true_iff, !negb_true_iff, !Z.eqb_neq in B. exact B.
Qed.

(** ** dolen / dodist at a leaf and at a link *)

Lemma dolen_leaf : forall k x s e g, leaf_ok true (code_op e) -> dolen (S k) x s e g = dolen 1 x s e g.
Proof.
  intros k x s e g L. pose proof (code_op_range e) as R. cbn [dolen].
  destruct (code_op e =? 0) eqn:E0; [reflexivity|]. apply Z.eqb_neq in E0.
  destruct (negb (Z.land (code_op e) 16 =? 0)) eqn:E16; [reflexivity|].
  rewrite negb_false_iff, Z.eqb_eq in E16.
  assert (H64 : Z.land (code_op e) 64 <> 0).
  { destruct L as [[L|L]|[_ L]]; [contradiction | | exact L].
    destruct (base_bits (code_op e) ltac:(lia)) as (B16 & _). lia. }
  apply Z.eqb_neq in H64. rewrite H64. reflexivity.
Qed.

Lemma dodist_leaf : forall k x s e g, leaf_ok false (code_op e) -> dodist (S k) x s e g = dodist 1 x s e g.
Proof.
  intros k x s e g L. pose proof (code_op_range e) as R. cbn [dodist].
  destruct (negb (Z.land (code_op e) 16 =? 0)) eqn:E16; [reflexivity|].
  rewrite negb_false_iff, Z.eqb_eq in E16.
  assert (H64 : Z.land (code_op e) 64 <> 0).
  { destruct L as [L|[_ L]]; [| exact L]. destruct (base_bits (code_op e) ltac:(lia)) as (B16 & _). lia. }
  apply Z.eqb_neq in H64. rewrite H64. reflexivity.
Qed.

Lemma dolen_link : forall k x s L g, is_link (code_op L) ->
  dolen (S k) x s L g
  = dolen k x s (code_at s (is_lencode s) (code_val L + Z.land (f_hold (fdrop g (code_bits L))) (zmask (code_op L))))
               (fdrop g (code_bits L)).
Proof.
  intros k x s L g H. destruct (link_bits (code_op L) H) as (B16 & B64 & _).
  cbn [dolen]. replace (code_op L =? 0) with false by (symmetry; apply Z.eqb_neq; unfold is_link in H; lia).
  rewrite B16, B64. reflexivity.
Qed.

Lemma dodist_link : forall k x s L g, is_link (code_op L) ->
  dodist (S k) x s L g
  = dodist k x s (code_at s (is_distcode s) (code_val L + Z.land (f_hold (fdrop g (code_bits L))) (zmask (code_op L))))
                (fdrop g (code_bits L)).
Proof.
  intros k x s L g H. destruct (link_bits (code_op L) H) as (B16 & B64 & _).
  cbn [dodist]. rewrite B16, B64. reflexivity.
Qed.

(** ** The fast two-level lookup *)

(** The leaf the fast lookup reaches from [g] (bits not yet dropped), and the state before the leaf's own drop. *)
Definition fdec (s : inflate_state) (p : codeptr) (root : Z) (g : ffs) : Z * ffs :=
  let here := code_at s p (f_hold g mod 2 ^ root) in
  if (1 <=? code_op here) && (code_op here <=? 15) then
    (code_at s p (code_val here + (f_hold g / 2 ^ code_bits here) mod 2 ^ code_op here), fdrop g (code_bits here))
  else (here, g).

Lemma fdec_link : forall s p root g, is_link (code_op (code_at s p (f_hold g mod 2 ^ root))) ->
  fdec s p root g = (code_at s p (code_val (code_at s p (f_hold g mod 2 ^ root))
                                  + (f_hold g / 2 ^ code_bits (code_at s p (f_hold g mod 2 ^ root)))
                                    mod 2 ^ code_op (code_at s p (f_hold g mod 2 ^ root))),
                     fdrop g (code_bits (code_at s p (f_hold g mod 2 ^ root)))).
Proof.
  intros s p root g H. unfold fdec, is_link in *.
  replace ((1 <=? code_op (code_at s p (f_hold g mod 2 ^ root))) && (code_op (code_at s p (f_hold g mod 2 ^ root)) <=? 15))
    with true by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
  reflexivity.
Qed.

Lemma fdec_leaf : forall s p root g, ~ is_link (code_op (code_at s p (f_hold g mod 2 ^ root))) ->
  fdec s p root g = (code_at s p (f_hold g mod 2 ^ root), g).
Proof.
  intros s p root g H. unfold fdec, is_link in *.
  replace ((1 <=? code_op (code_at s p (f_hold g mod 2 ^ root))) && (code_op (code_at s p (f_hold g mod 2 ^ root)) <=? 15))
    with false by (symmetry; apply andb_false_iff; destruct (Z_le_dec 1 (code_op (code_at s p (f_hold g mod 2 ^ root))));
                   [right; apply Z.leb_gt; lia | left; apply Z.leb_gt; lia]).
  reflexivity.
Qed.

Lemma fdrop_hold : forall g c, f_hold (fdrop g c) = Z.shiftr (f_hold g) c.
Proof. reflexivity. Qed.

(** The root index of the fast lookup is the hold's low [root] bits. *)
Lemma land_root : forall a n, 0 <= n <= 32 -> Z.land a (zmask n) = a mod 2 ^ n.
Proof. exact land_zmask. Qed.

(** The fast length decode: [dolen 4] from the root entry is [dolen 1] at the leaf [fdec] reaches. *)
Lemma dolen_dec : forall x s g, TabOK s (is_lencode s) (is_lenbits s) true -> x_lmask x = zmask (is_lenbits s) ->
  0 <= f_hold g ->
  dolen 4 x s (code_at s (is_lencode s) (Z.land (f_hold g) (x_lmask x))) g
  = dolen 1 x s (fst (fdec s (is_lencode s) (is_lenbits s) g)) (snd (fdec s (is_lencode s) (is_lenbits s) g)).
Proof.
  intros x s g T Hm H0. destruct T as (Hr & Hrep & Hent).
  rewrite Hm, land_root by lia.
  assert (Ri : 0 <= f_hold g mod 2 ^ is_lenbits s < 2 ^ is_lenbits s)
    by (apply Z.mod_pos_bound; apply pow2_pos; lia).
  destruct (Hent _ Ri) as [[[Lf _] Cb] | (Lk & Cb & Ro & Rs & Sub)].
  - assert (NL : ~ is_link (code_op (code_at s (is_lencode s) (f_hold g mod 2 ^ is_lenbits s)))).
    { unfold is_link. intros C. destruct Lf as [[L|L]|[_ L]]; [lia|lia|].
      destruct (link_bits _ C) as (_ & B64 & _). contradiction. }
    rewrite fdec_leaf by exact NL. cbn [fst snd]. apply dolen_leaf. exact Lf.
  - rewrite fdec_link by exact Lk. cbn [fst snd].
    rewrite dolen_link by exact Lk. rewrite dolen_leaf.
    + f_equal. f_equal. f_equal. rewrite fdrop_hold, Z.shiftr_div_pow2 by (pose proof (code_bits_range
        (code_at s (is_lencode s) (f_hold g mod 2 ^ is_lenbits s))); lia).
      unfold is_link in Lk. apply land_root. lia.
    + rewrite fdrop_hold, Z.shiftr_div_pow2 by (pose proof (code_bits_range
        (code_at s (is_lencode s) (f_hold g mod 2 ^ is_lenbits s))); lia).
      unfold is_link in Lk. rewrite land_root by lia.
      refine (proj1 (proj1 (Sub _ _))). apply Z.mod_pos_bound. apply pow2_pos. lia.
Qed.

(** The fast distance decode, likewise. *)
Lemma dodist_dec : forall x s g, TabOK s (is_distcode s) (is_distbits s) false -> x_dmask x = zmask (is_distbits s) ->
  0 <= f_hold g ->
  dodist 4 x s (code_at s (is_distcode s) (Z.land (f_hold g) (x_dmask x))) g
  = dodist 1 x s (fst (fdec s (is_distcode s) (is_distbits s) g)) (snd (fdec s (is_distcode s) (is_distbits s) g)).
Proof.
  intros x s g T Hm H0. destruct T as (Hr & Hrep & Hent).
  rewrite Hm, land_root by lia.
  assert (Ri : 0 <= f_hold g mod 2 ^ is_distbits s < 2 ^ is_distbits s)
    by (apply Z.mod_pos_bound; apply pow2_pos; lia).
  destruct (Hent _ Ri) as [[[Lf _] Cb] | (Lk & Cb & Ro & Rs & Sub)].
  - assert (NL : ~ is_link (code_op (code_at s (is_distcode s) (f_hold g mod 2 ^ is_distbits s)))).
    { unfold is_link. intros C. destruct Lf as [L|[_ L]]; [lia|].
      destruct (link_bits _ C) as (_ & B64 & _). contradiction. }
    rewrite fdec_leaf by exact NL. cbn [fst snd]. apply dodist_leaf. exact Lf.
  - rewrite fdec_link by exact Lk. cbn [fst snd].
    rewrite dodist_link by exact Lk. rewrite dodist_leaf.
    + f_equal. f_equal. f_equal. rewrite fdrop_hold, Z.shiftr_div_pow2 by (pose proof (code_bits_range
        (code_at s (is_distcode s) (f_hold g mod 2 ^ is_distbits s))); lia).
      unfold is_link in Lk. apply land_root. lia.
    + rewrite fdrop_hold, Z.shiftr_div_pow2 by (pose proof (code_bits_range
        (code_at s (is_distcode s) (f_hold g mod 2 ^ is_distbits s))); lia).
      unfold is_link in Lk. rewrite land_root by lia.
      refine (proj1 (proj1 (Sub _ _))). apply Z.mod_pos_bound. apply pow2_pos. lia.
Qed.

End RtBudS.
