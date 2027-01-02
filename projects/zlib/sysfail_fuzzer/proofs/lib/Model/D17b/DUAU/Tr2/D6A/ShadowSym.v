(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate ShadowSym to the zlib scripted driver library. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

 
Lemma shadow_of_div : forall x, shadow_of x = x / 2 ^ 3 + 2147450880.
Proof. intros x. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

 
Lemma shr3_add_off : forall base off, base mod 8 = 0 -> (base + off) / 2 ^ 3 = base / 2 ^ 3 + off / 8.
Proof.
  intros base off Hb. change (2 ^ 3) with 8.
  rewrite (Z.div_mod base 8) at 1 by lia. rewrite Hb, Z.add_0_r.
  rewrite <- Z.add_comm, Z.mul_comm, Z.div_add by lia. lia.
Qed.



Lemma sh_apart_sub : forall a n b' m' x b c,
  amem_rng a n -> amem_rng b' m' -> a <= x < a + n -> b' <= b -> c <= b' + m' ->
  x / 2 ^ 3 + 2147450881 <= b \/ c <= x / 2 ^ 3 + 2147450880.
Proof.
  intros a n b' m' x b c Ha Hb Hx H1 H2. pose proof (shadow_apart_or a n b' m' x Ha Hb Hx) as H.
  rewrite shadow_of_div in H. lia.
Qed.
Lemma sh_apart_sub' : forall a n b' m' x b c,
  amem_rng a n -> amem_rng b' m' -> a <= x < a + n -> b' <= b -> c <= b' + m' ->
  c <= x / 2 ^ 3 + 2147450880 \/ x / 2 ^ 3 + 2147450881 <= b.
Proof. intros a n b' m' x b c Ha Hb Hx H1 H2. pose proof (sh_apart_sub a n b' m' x b c Ha Hb Hx H1 H2). lia. Qed.



Lemma shadow_rng_apart : forall a n P len, amem_rng a n -> amem_rng P len -> 0 < len ->
  disj_franges [(a, n)] (shadow_of P) (Z.of_nat (nshz P len)).
Proof.
  intros a n P len Ha HP Hl y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
  assert (HP0 : 0 <= P) by (unfold amem_rng, SHB, HIGHMEM_LO in HP; lia).
  unfold nshz in Hy. rewrite !Z.shiftr_div_pow2 in Hy by lia.
  assert (HN : 0 <= (P + len - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
  { pose proof (Z.div_le_mono P (P + len - 1) (2 ^ 3) ltac:(lia) ltac:(lia)). lia. }
  rewrite Z2Nat.id in Hy by exact HN.
  unfold shadow_of in Hy. rewrite Z.shiftr_div_pow2 in Hy by lia.
  set (x := Z.max P (8 * (y - SHB))).
  assert (Hx : P <= x < P + len /\ shadow_of x = y).
  { unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8 in *. subst x.
    pose proof (Z.div_mod (P + len - 1) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (P + len - 1) 8 ltac:(lia)).
    pose proof (Z.div_mod P 8 ltac:(lia)). pose proof (Z.mod_pos_bound P 8 ltac:(lia)).
    destruct (Z.max_spec P (8 * (y - SHB))) as [[Hm Hmx]|[Hm Hmx]]; rewrite Hmx.
    - split; [lia|]. rewrite Z.mul_comm, Z.div_mul by lia. lia.
    - split; [lia|]. Z.div_mod_to_equations. lia. }
  destruct Hx as (Hx & Hs).
  apply (shadow_apart P len a n x HP Ha Hx). rewrite Hs. exact Hin.
Qed.

 
Lemma land7_mod : forall x, 0 <= x -> Z.land x 7 = x mod 8.
Proof. intros x Hx. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.



Lemma addr_slow1 : forall x k, 0 <= x -> addr_ok x k -> k <> 0 -> x mod 2 ^ 3 < k /\ Z.land x 7 < k.
Proof.
  intros x k Hx [H|H] Hk; [contradiction|]. rewrite land7_mod by exact Hx. change (2 ^ 3) with 8. lia.
Qed.

Section WithSegs.
Variable segs : list Segment.

Lemma cell1_rd : forall (M : word -> option byte) a k, cell segs M a 1 k -> 0 <= k < 2 ^ 8 ->
  exists bs, rdn segs M (zw a) 1 = Some bs /\ bytes_le_to_Z bs = k.
Proof.
  intros M a k C Hk. unfold cell in C. eexists. split; [exact C|].
  rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 1) with 8. lia.
Qed.

 
Lemma sh0_rd : forall (M : word -> option byte) (P len x : Z),
  shz0 segs M P len -> 0 <= P -> 0 < len -> P + len <= 2 ^ 60 -> P <= x < P + len ->
  exists bs, rdn segs M (zw (x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0.
Proof.
  intros M P len x H HP Hl HT Hx. rewrite <- shadow_of_div.
  apply cell1_rd; [exact (shz0_cell segs M P len x HP Hl HT H Hx) | lia].
Qed.

 
Lemma sh_byte : forall (M : word -> option byte) (P len x : Z),
  shz segs M P len -> 0 <= P -> 0 < len -> P + len <= 2 ^ 60 -> P <= x < P + len ->
  exists k, 0 <= k < 8 /\ addr_ok x k
    /\ exists bs, rdn segs M (zw (x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k.
Proof.
  intros M P len x H HP Hl HT Hx. rewrite <- shadow_of_div.
  destruct (shz_cell segs M P len x HP Hl HT H Hx) as (k & C & Hok & Hk).
  exists k. split; [exact Hk|]. split; [exact Hok|]. apply cell1_rd; [exact C | lia].
Qed.

 
Lemma stk0_rd : forall (M : word -> option byte) (sp STK x : Z),
  StackA.stk_shz0 segs M sp STK -> 0 <= sp - STK -> 0 < STK -> sp <= 2 ^ 60 -> sp - STK <= x < sp ->
  exists bs, rdn segs M (zw (x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0.
Proof.
  intros M sp STK x H H0 H1 H2 Hx. rewrite <- shadow_of_div.
  apply cell1_rd; [exact (stk_shz0_cell segs M sp STK x H0 H1 H2 H Hx) | lia].
Qed.
End WithSegs.



Ltac sh_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with
              | H : shz0 segs m ?P ?len |- _ => apply (sh0_rd segs m P len x H); lia
              end
            | match goal with
              | H : StackA.stk_shz0 segs m ?sp ?STK |- _ => apply (stk0_rd segs m sp STK x H); lia
              end ]
  end.





Ltac sh_sep :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); lia
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); lia
              end ]
  end.
