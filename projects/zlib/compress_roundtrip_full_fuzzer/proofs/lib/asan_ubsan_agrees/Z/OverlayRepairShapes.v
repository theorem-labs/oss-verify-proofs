(*                         (B2b): a count condition on zlib's overflow repair of the bit-length tree (max length 7,
   at most 19 leaves), checked by vm_compute over every depth-count tuple and stated for every tuple.

   A tuple: c = [c_1; ..; c_7] (leaves at depth d <= 7) and mo (leaves deeper than 7), with Kraft gap
   eps = 128 - sum c_d 2^(7-d) >= 1, 2 eps <= mo, and sum c + mo <= 19.  With h = the clamped depth histogram
   (hclamp c mo) and h' = repair 7 h (OverlayIface's model of gen_bitlen's repair), the condition [ovf_ok c mo] says:
   for every m in 0..19,
     sum_{b=1..7} max(0, N'(b) - m)  <=  sum_{b=1..9} max(0, D(b-1) - m)
   where N'(b) = sum_{b' >= b} h'(b') (repaired lengths >= b) and D(j) = leaves of depth >= j (j <= 8).
   OverlayHuffOvf turns it into: zlib's repaired cost is at most H + W.  NEW; pure Gallina; no axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeZ OverlayIface OverlayHuff1 OverlayHuff2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition hclamp (c : list Z) (mo : Z) : hist :=
  fun b => if (1 <=? b) && (b <=? 6) then nth (Z.to_nat (b - 1)) c 0 else if b =? 7 then nth 6 c 0 + mo else 0.
Definition Np (h : hist) (b : Z) : Z := lsum h (rangeZ b (Z.to_nat (8 - b))).
Definition Dc (c : list Z) (mo j : Z) : Z :=
  lsum (fun d => nth (Z.to_nat (d - 1)) c 0) (rangeZ (Z.max 1 j) (Z.to_nat (8 - Z.max 1 j))) + mo.

Definition ovf_ok (c : list Z) (mo : Z) : bool :=
  let h' := repair 7 (hclamp c mo) in
  forallb (fun m => lsum (fun b => Z.max 0 (Np h' b - m)) (rangeZ 1 7)
                    <=? lsum (fun b => Z.max 0 (Dc c mo (b - 1) - m)) (rangeZ 1 9)) (rangeZ 0 20).

Fixpoint enum (k : nat) (d rem n : Z) (acc : list Z) : bool :=
  match k with
  | O => if rem <? 1 then true
         else forallb (fun mo => ovf_ok (rev acc) mo) (rangeZ (2 * rem) (Z.to_nat (20 - n - 2 * rem)))
  | S k' => forallb (fun x => enum k' (d + 1) (rem - x * 2 ^ (7 - d)) (n + x) (x :: acc))
                    (rangeZ 0 (Z.to_nat (Z.min (rem / 2 ^ (7 - d)) (19 - n) + 1)))
  end.

Lemma enum_true : enum 7 1 128 0 [] = true.
Proof. vm_compute. reflexivity. Qed.

Fixpoint wsum (d : Z) (cs : list Z) : Z :=
  match cs with [] => 0 | x :: r => x * 2 ^ (7 - d) + wsum (d + 1) r end.

Lemma wsum_nonneg d cs : Forall (fun x => 0 <= x) cs -> d + Z.of_nat (length cs) <= 8 -> 0 <= wsum d cs.
Proof.
  revert d. induction cs as [|x r IH]; intros d F L; cbn; [lia|]. inversion F; subst.
  cbn [length] in L. pose proof (IH (d + 1) ltac:(assumption) ltac:(lia)).
  assert (0 <= 2 ^ (7 - d)) by (apply Z.pow_nonneg; lia). nia.
Qed.

Lemma lsum_id_nonneg cs : Forall (fun x => 0 <= x) cs -> 0 <= lsum (fun x => x) cs.
Proof. intros F. apply lsum_nonneg. intros x Ix. rewrite Forall_forall in F. exact (F x Ix). Qed.

Lemma enum_sound : forall k d rem n acc cs mo,
  enum k d rem n acc = true -> length cs = k -> Forall (fun x => 0 <= x) cs -> d + Z.of_nat k = 8 ->
  1 <= rem - wsum d cs -> 2 * (rem - wsum d cs) <= mo -> n + lsum (fun x => x) cs + mo <= 19 ->
  ovf_ok (rev acc ++ cs) mo = true.
Proof.
  induction k as [|k IH]; intros d rem n acc cs mo E L F D R1 R2 R3.
  - destruct cs as [|x r]; [|discriminate]. cbn [wsum lsum] in R1, R2, R3. rewrite app_nil_r.
    cbn [enum] in E. replace (rem <? 1) with false in E by (symmetry; apply Z.ltb_ge; lia).
    rewrite forallb_forall in E. apply E. apply rangeZ_in. lia.
  - destruct cs as [|x r]; [discriminate|]. cbn [length] in L. injection L as L.
    inversion F as [|x' r' Fx Fr]; subst x' r'.
    cbn [wsum lsum] in R1, R2, R3.
    assert (Hd : d <= 7) by lia.
    assert (HP : 0 < 2 ^ (7 - d)) by (apply Z.pow_pos_nonneg; lia).
    pose proof (wsum_nonneg (d + 1) r Fr ltac:(lia)) as W0.
    pose proof (lsum_id_nonneg r Fr) as S0.
    cbn [enum] in E. rewrite forallb_forall in E.
    assert (Ix : In x (rangeZ 0 (Z.to_nat (Z.min (rem / 2 ^ (7 - d)) (19 - n) + 1)))).
    { apply rangeZ_in. assert (x <= rem / 2 ^ (7 - d)) by (apply Z.div_le_lower_bound; [exact HP|nia]). lia. }
    specialize (E x Ix).
    replace (rev acc ++ x :: r) with (rev (x :: acc) ++ r) by (cbn [rev]; rewrite <- app_assoc; reflexivity).
    apply (IH (d + 1) (rem - x * 2 ^ (7 - d)) (n + x) (x :: acc) r mo E L Fr); lia.
Qed.

Theorem shapes_ok (cs : list Z) (mo : Z) :
  length cs = 7%nat -> Forall (fun x => 0 <= x) cs ->
  1 <= 128 - wsum 1 cs -> 2 * (128 - wsum 1 cs) <= mo -> lsum (fun x => x) cs + mo <= 19 ->
  ovf_ok cs mo = true.
Proof.
  intros L F R1 R2 R3. apply (enum_sound 7 1 128 0 [] cs mo enum_true L F eq_refl R1 R2). lia.
Qed.
