(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ShadowSym.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
Local Open Scope Z_scope.

Definition fpsh (RNG : footprint) (P L : Z) : Prop :=
  rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

Lemma fpsh_of : forall RNG P L, 0 <= P -> rng RNG (shadow_of P) (Z.of_nat (nshz P L)) -> fpsh RNG P L.
Proof.
  intros RNG P L HP H. unfold fpsh. rewrite ShadowSym.shadow_of_div in H. unfold nshz in H.
  rewrite !Z.shiftr_div_pow2 in H by lia. eapply rng_sub; [exact H | lia | lia].
Qed.

Lemma fpsh_sub : forall RNG P L Q M, fpsh RNG P L -> P <= Q -> 0 <= M -> Q + M <= P + L -> fpsh RNG Q M.
Proof.
  unfold fpsh. intros RNG P L Q M H H1 H2 H3. apply (rng_sub RNG _ _ _ _ H); Z.div_mod_to_equations; lia.
Qed.

Lemma acc_base : forall RNG b L E (n : nat), rng RNG b L -> (1 <= n)%nat -> b <= E -> E + Z.of_nat n <= b + L ->
  acc_in RNG (zw E, n).
Proof. intros RNG b L E n H Hn H1 H2. eapply rng_acc_lit; [exact H | exact Hn | lia]. Qed.

Lemma acc_shf : forall RNG b L c X (n : nat),
  fpsh RNG b L -> c = 2147450880 -> n = 1%nat -> b <= X -> X < b + L ->
  acc_in RNG (zw (X / 2 ^ 3 + c), n).
Proof.
  unfold fpsh. intros RNG b L c X n H -> -> H1 H2. eapply (rng_acc_litZ RNG _ _ _ 1 1); [exact H | reflexivity | lia |].
  clear H. Z.div_mod_to_equations. lia.
Qed.

Lemma acc_base_mod : forall RNG b L E (n : nat), rng RNG b L -> (1 <= n)%nat -> b <= E -> E + Z.of_nat n <= b + L ->
  acc_in RNG (zw (E mod 2 ^ 64), n).
Proof.
  intros RNG b L E n H Hn H1 H2. pose proof (rng_bounds RNG b L H) as [B0 B1].
  rewrite Z.mod_small by lia. eapply rng_acc_lit; [exact H | exact Hn | lia].
Qed.

Lemma acc_shf_mod : forall RNG b L c X (n : nat),
  fpsh RNG b L -> c = 2147450880 -> n = 1%nat -> b <= X -> X < b + L -> 0 <= X < 2 ^ 64 ->
  acc_in RNG (zw (X mod 2 ^ 64 / 2 ^ 3 + c), n).
Proof.
  intros RNG b L c X n H Hc Hn H1 H2 H3. rewrite Z.mod_small by lia. exact (acc_shf RNG b L c X n H Hc Hn H1 H2).
Qed.

Ltac fp_base e :=
  lazymatch e with
  | ?a + _ => fp_base a
  | ?a - _ => fp_base a
  | _ => e
  end.

Ltac acc_fast :=
  lazymatch goal with
  | |- acc_in ?RNG (zw (shadow_of ?X), ?n) => rewrite (ShadowSym.shadow_of_div X); acc_fast
  | |- acc_in ?RNG (zw (?X mod 2 ^ 64 / 2 ^ 3 + ?c), ?n) =>
      let b := fp_base X in
      first [ match goal with
              | H : fpsh RNG b _ |- _ => eapply (acc_shf_mod RNG b _ c X n H); [reflexivity | reflexivity | lia | lia | lia]
              end
            | lazymatch goal with |- ?G => idtac "ACC-LEFT" G; fail end ]
  | |- acc_in ?RNG (zw (?E mod 2 ^ 64), ?n) =>
      let b := fp_base E in
      first [ match goal with
              | H : rng RNG b _ |- _ => eapply (acc_base_mod RNG b _ E n H); [lia | lia | lia]
              end
            | lazymatch goal with |- ?G => idtac "ACC-LEFT" G; fail end ]
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + ?c), ?n) =>
      let b := fp_base X in
      first [ match goal with
              | H : fpsh RNG b _ |- _ => eapply (acc_shf RNG b _ c X n H); [reflexivity | reflexivity | lia | lia]
              end
            | lazymatch goal with |- ?G => idtac "ACC-LEFT" G; fail end ]
  | |- acc_in ?RNG (zw ?E, ?n) =>
      let b := fp_base E in
      first [ match goal with
              | H : rng RNG b _ |- _ => eapply (acc_base RNG b _ E n H); [lia | lia | lia]
              end
            | match goal with
              | H : rng RNG AddrAS.img_lo _ |- _ => eapply (acc_base RNG AddrAS.img_lo _ E n H); [lia | lia | lia]
              end
            | lazymatch goal with |- ?G => idtac "ACC-LEFT" G; fail end ]
  | |- ?G => idtac "ACC-LEFT" G; fail
  end.
