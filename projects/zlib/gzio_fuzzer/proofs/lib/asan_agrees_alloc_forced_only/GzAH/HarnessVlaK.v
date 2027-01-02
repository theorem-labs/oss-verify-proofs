(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessVlaK — what HWALK's VLA cases share on gzio_fuzzer's PATCHED ASan harness (cases 1, 2, 3, 8, 11 and 19)

    A VLA case puts a cell of [S] bytes below the harness's sp: [vla_R S] (S rounded up to 32) between two 32-byte
    redzones, so its base is [sp - vla_R S - 64] and its data 32 above; __asan_alloca_poison(data, S) marks it, the
    call reads or writes it, __asan_allocas_unpoison(base, sp) clears it.
    - [vla_sz_eq]: the machine's size computation is [vla_R S + 64].
    - [apois_len] / [apois_ceil]: the shadow the poison puts on the stack shadow ([I_alloca.apois_vsh]) covers the
      VLA and its redzones exactly, so the ceiling drops to the VLA's base.
    - [apois_acc]: the VLA's [S] data bytes are addressable after the poison (their shadow is [ushadow S]).
    - [aunpois_restore]: the unpoison takes the poison's shadow off again, whole, when the shadow under it starts
      with a poisoned byte ([vsh_head], from hworldA's [vsh_okP]).
    - [aclient_sp_le]: client memory at an sp is client memory at any lower sp. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow RT_iface R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import I_alloca R_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessDefsP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** A VLA of [S] bytes on the stack: [S] rounded up to 32. *)
Definition vla_R (S : Z) : Z := 32 * ((S + 31) / 32).

(** The VLA's size on the stack, as the machine computes it (g14a: `li a0,32; and a2,a1,31; sub a0,a0,a2;
    add a2,a0,-32; seqz; add -1; and a0,a2,a0; add a0,a0,a1; add a0,a0,79; and a0,a0,2032`, with the cell's
    byte count in a1): [vla_R S] and two 32-byte redzones.  The g14a build masks with 2032 (0x7f0), not -16; the
    stepper writes a register's 64-bit wrap as [Z.land _ (2 ^ 64 - 1)] (the literal 18446744073709551615; [land_m64]). *)
(** The stepper's 64-bit wrap [Z.land x (2 ^ 64 - 1)] is [x mod 2 ^ 64]. *)
Lemma land_m64 : forall x, Z.land x 18446744073709551615 = x mod 18446744073709551616.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.

(** The same for a 32-bit wrap. *)
Lemma land_w32 : forall x, Z.land x 4294967295 = x mod 4294967296.
Proof. intros x. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity. Qed.

Definition vla_sz_expr (S : Z) : Z :=
  Z.land
    (Z.land (Z.land (Z.land (Z.b2z (Z.land (32 + - Z.land S 31 + -32) 18446744073709551615 <? 1) + -1) 18446744073709551615)
             (Z.land (32 + - Z.land S 31) 18446744073709551615) + S + 79) 18446744073709551615)
    2032.

Lemma land_w64 : forall x, Z.land x 18446744073709551615 = x mod 2 ^ 64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

Lemma land_m16 : forall x, 0 <= x < 2 ^ 64 -> Z.land x 18446744073709551600 = 16 * (x / 16).
Proof.
  intros x Hx. change 18446744073709551600 with (Z.ldiff (Z.ones 64) (Z.ones 4)).
  rewrite Z.ldiff_land, Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  change (2 ^ 4) with 16. lia.
Qed.

Lemma land_m7f0 : forall x, 0 <= x < 2 ^ 11 -> Z.land x 2032 = 16 * (x / 16).
Proof.
  intros x Hx. change 2032 with (Z.ldiff (Z.ones 11) (Z.ones 4)).
  rewrite Z.ldiff_land, Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  change (2 ^ 4) with 16. lia.
Qed.

Lemma vla_sz_eq : forall S, 0 <= S <= 1024 -> vla_sz_expr S = vla_R S + 64.
Proof.
  intros S HS. unfold vla_sz_expr, vla_R. rewrite ?land_m64. change 18446744073709551616 with (2 ^ 64).
  assert (E31 : Z.land S 31 = S mod 32) by (change 31 with (Z.ones 5); rewrite Z.land_ones by lia; reflexivity).
  rewrite E31.
  pose proof (Z.mod_pos_bound S 32 ltac:(lia)) as RB.
  pose proof (Z.div_mod S 32 ltac:(lia)) as DM.
  set (r := S mod 32) in *. set (q := S / 32) in *.
  destruct (Z.eq_dec r 0) as [E0|E0].
  - assert (X0 : (32 + - r + -32) mod 2 ^ 64 = 0) by (rewrite E0; reflexivity).
    rewrite X0. change (Z.b2z (0 <? 1) + -1) with 0. rewrite Z.mod_0_l, Z.land_0_l by lia.
    rewrite (Z.mod_small (0 + S + 79)) by lia. rewrite land_m7f0 by lia.
    rewrite E0 in DM. Z.div_mod_to_equations. lia.
  - assert (X1 : (32 + - r + -32) mod 2 ^ 64 = 2 ^ 64 - r).
    { replace (32 + - r + -32) with ((2 ^ 64 - r) + (-1) * 2 ^ 64) by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    rewrite X1. rewrite (proj2 (Z.ltb_ge (2 ^ 64 - r) 1)) by lia. change (Z.b2z false + -1) with (-1).
    assert (X2 : (-1) mod 2 ^ 64 = Z.ones 64) by reflexivity. rewrite X2.
    rewrite (Z.mod_small (32 + - r)) by lia. rewrite (Z.land_comm (Z.ones 64)), Z.land_ones by lia.
    rewrite (Z.mod_small (32 + - r)) by lia.
    rewrite (Z.mod_small (32 + - r + S + 79)) by lia. rewrite land_m7f0 by lia.
    Z.div_mod_to_equations. lia.
Qed.

(** Case 19's form (its cell is up to 65026 bytes): the same size, masked with 0x7fff0 (g14a: `lui a2,0x80;
    addw a2,a2,-16`) instead of 2032. *)
Definition vla_sz19_expr (S : Z) : Z :=
  Z.land
    (Z.land (Z.land (Z.land (Z.b2z (Z.land (32 + - Z.land S 31 + -32) 18446744073709551615 <? 1) + -1) 18446744073709551615)
             (Z.land (32 + - Z.land S 31) 18446744073709551615) + S + 79) 18446744073709551615)
    524272.

Lemma land_m7fff0 : forall x, 0 <= x < 2 ^ 19 -> Z.land x 524272 = 16 * (x / 16).
Proof.
  intros x Hx. change 524272 with (Z.ldiff (Z.ones 19) (Z.ones 4)).
  rewrite Z.ldiff_land, Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  change (2 ^ 4) with 16. lia.
Qed.

Lemma vla_sz19_eq : forall S, 0 <= S <= 65026 -> vla_sz19_expr S = vla_R S + 64.
Proof.
  intros S HS. unfold vla_sz19_expr, vla_R. rewrite ?land_m64. change 18446744073709551616 with (2 ^ 64).
  assert (E31 : Z.land S 31 = S mod 32) by (change 31 with (Z.ones 5); rewrite Z.land_ones by lia; reflexivity).
  rewrite E31.
  pose proof (Z.mod_pos_bound S 32 ltac:(lia)) as RB.
  pose proof (Z.div_mod S 32 ltac:(lia)) as DM.
  set (r := S mod 32) in *. set (q := S / 32) in *.
  destruct (Z.eq_dec r 0) as [E0|E0].
  - assert (X0 : (32 + - r + -32) mod 2 ^ 64 = 0) by (rewrite E0; reflexivity).
    rewrite X0. change (Z.b2z (0 <? 1) + -1) with 0. rewrite Z.mod_0_l, Z.land_0_l by lia.
    rewrite (Z.mod_small (0 + S + 79)) by lia. rewrite land_m7fff0 by lia.
    rewrite E0 in DM. Z.div_mod_to_equations. lia.
  - assert (X1 : (32 + - r + -32) mod 2 ^ 64 = 2 ^ 64 - r).
    { replace (32 + - r + -32) with ((2 ^ 64 - r) + (-1) * 2 ^ 64) by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    rewrite X1. rewrite (proj2 (Z.ltb_ge (2 ^ 64 - r) 1)) by lia. change (Z.b2z false + -1) with (-1).
    assert (X2 : (-1) mod 2 ^ 64 = Z.ones 64) by reflexivity. rewrite X2.
    rewrite (Z.mod_small (32 + - r)) by lia. rewrite (Z.land_comm (Z.ones 64)), Z.land_ones by lia.
    rewrite (Z.mod_small (32 + - r)) by lia.
    rewrite (Z.mod_small (32 + - r + S + 79)) by lia. rewrite land_m7fff0 by lia.
    Z.div_mod_to_equations. lia.
Qed.

Lemma vla_R_facts : forall S, 1 <= S -> S <= vla_R S < S + 32 /\ vla_R S mod 32 = 0.
Proof. intros S HS. unfold vla_R. Z.div_mod_to_equations. lia. Qed.

(** Client memory at an sp is client memory at any lower sp. *)
Lemma aclient_sp_le : forall live frames sp sp' a, aclient live frames sp a -> sp' <= sp -> aclient live frames sp' a.
Proof. intros live frames sp sp' a H L. unfold aclient in *. destruct H as [H|H]; [left; lia | right; exact H]. Qed.


(** The poison's shadow covers the VLA and its two redzones, up to the old ceiling [c]. *)
Lemma apois_len : forall A S c, A mod 32 = 0 -> 1 <= S -> apois_R A S + 32 <= c -> c mod 8 = 0 ->
  Z.of_nat (length (apois_vsh A S c)) = (c - A + 32) / 8.
Proof.
  intros A S c HA HS HC H8. unfold apois_vsh, apois_n, zrun.
  rewrite !length_app, !repeat_length, pbytes_len.
  assert (P0 : 0 <= (apois_P A S - A) / 8) by (unfold apois_P; Z.div_mod_to_equations; lia).
  assert (P1 : 0 <= (apois_R A S - apois_P A S) / 8) by (unfold apois_R, apois_P; Z.div_mod_to_equations; lia).
  assert (P2 : 0 <= (c - (apois_R A S + 32)) / 8) by (Z.div_mod_to_equations; lia).
  rewrite !Nat2Z.inj_add, !Z2Nat.id by assumption.
  unfold apois_R, apois_P in *. Z.div_mod_to_equations. lia.
Qed.

(** The ceiling under more stack shadow. *)
Lemma rt_ceil_app : forall (RT : rt_sig) (Σ Σ' : rts RT) (w : list byte),
  rt_vsh RT Σ' = w ++ rt_vsh RT Σ -> rt_ceil RT Σ' = rt_ceil RT Σ - 8 * Z.of_nat (length w).
Proof. intros RT Σ Σ' w E. unfold rt_ceil. rewrite E, length_app, Nat2Z.inj_add. lia. Qed.

(** The ceiling after the poison of a VLA whose top redzone ends at the old ceiling: the VLA's base. *)
Lemma apois_ceil : forall (RT : rt_sig) (Σ Σ' : rts RT) A S,
  rt_vsh RT Σ' = apois_vsh A S (rt_ceil RT Σ) ++ rt_vsh RT Σ -> A mod 32 = 0 -> 1 <= S ->
  apois_R A S + 32 <= rt_ceil RT Σ -> rt_ceil RT Σ mod 8 = 0 -> rt_ceil RT Σ' = A - 32.
Proof.
  intros RT Σ Σ' A S E HA HS HC H8.
  pose proof (apois_len A S (rt_ceil RT Σ) HA HS HC H8) as L.
  rewrite (rt_ceil_app RT Σ Σ' _ E), L.
  unfold apois_R in HC. Z.div_mod_to_equations. lia.
Qed.

(** The VLA's [S] data bytes at [A] are addressable after the poison: their shadow is [ushadow S]. *)
Lemma apois_acc : forall (RT : rt_sig) (AF : art_facts RT) (Σ' : rts RT) (m : mem) A S c v,
  ART RT Σ' m -> rt_vsh RT Σ' = apois_vsh A S c ++ v -> rt_ceil RT Σ' = A - 32 ->
  A mod 32 = 0 -> 1 <= S -> 32 <= A -> apois_R A S + 32 <= c -> acc asegs m A S.
Proof.
  intros RT AF Σ' m A S c v HA E CE HA32 HS HA0 HC.
  pose proof (af_vsh_bytes RT AF Σ' m HA) as B. rewrite E, CE in B.
  unfold apois_vsh in B. rewrite <- !app_assoc in B.
  apply (bytes_at_app asegs) in B. destruct B as [_ B]. rewrite repeat_length in B.
  replace (shad (A - 32) + Z.of_nat 4) with (shad A) in B by (unfold shad; Z.div_mod_to_equations; lia).
  assert (K1 : (apois_P A S - A) / 8 = S / 8) by (unfold apois_P; Z.div_mod_to_equations; lia).
  rewrite K1 in B. unfold zrun in B.
  apply (bytes_at_app asegs) in B. destruct B as [B1 B2].
  apply (acc_ushadow asegs m A S); [Z.div_mod_to_equations; lia | lia | lia |].
  unfold ushadow.
  destruct (Z.eqb_spec (S mod 8) 0) as [E8|E8].
  - rewrite app_nil_r. exact B1.
  - apply (bytes_at_app asegs). split; [exact B1|].
    assert (N1 : (1 <= apois_n A S)%nat) by (unfold apois_n, apois_R, apois_P; Z.div_mod_to_equations; lia).
    destruct (apois_n A S) as [|n'] eqn:EN; [lia|].
    cbn [pbytes app] in B2.
    assert (EM : (A + S) mod 8 = S mod 8) by (Z.div_mod_to_equations; lia).
    rewrite EM in B2. rewrite (proj2 (Z.eqb_neq (S mod 8) 0) E8) in B2.
    change (Z_to_bv 8 (S mod 8) :: ?l) with ([Z_to_bv 8 (S mod 8)] ++ l) in B2.
    apply (bytes_at_app asegs) in B2. destruct B2 as [B3 _]. exact B3.
Qed.

(** The unpoison from the old ceiling [c] down to the VLA's base takes the poison's shadow off whole when the
    shadow under it starts with a poisoned byte. *)
Lemma aunpois_restore : forall A S c c' (b : byte) v, A mod 32 = 0 -> 1 <= S -> apois_R A S + 32 <= c ->
  c mod 8 = 0 -> c' = A - 32 -> bv_unsigned b <> 0 -> aunpois_vsh c c' (apois_vsh A S c ++ b :: v) = b :: v.
Proof.
  intros A S c c' b v HA HS HC H8 E NZ. unfold aunpois_vsh.
  pose proof (apois_len A S c HA HS HC H8) as L.
  replace (Z.to_nat ((c - c') / 8)) with (length (apois_vsh A S c))
    by (subst c'; replace (c - (A - 32)) with (c - A + 32) by lia; rewrite <- L; lia).
  rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app dropz].
  rewrite (proj2 (Z.eqb_neq _ _) NZ). reflexivity.
Qed.

(** hworldA's runtime stack shadow starts with the mode cell's poisoned left redzone. *)
Lemma vsh_head : forall (vsh w : list byte), vsh_okP vsh -> exists b v, vsh ++ w = b :: v /\ bv_unsigned b <> 0.
Proof.
  intros vsh w (L & N). destruct vsh as [|b v]; [discriminate L|].
  exists b, (v ++ w). split; [reflexivity | exact N].
Qed.
