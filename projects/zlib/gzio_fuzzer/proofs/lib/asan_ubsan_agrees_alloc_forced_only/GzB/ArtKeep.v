(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Lemma rt_ceil_mod8 : forall (RT : rt_sig) (Σ : rts RT), rt_ceil RT Σ mod 8 = 0.
Proof.
  intros RT Σ. unfold rt_ceil. apply Z.mod_divide; [lia|].
  exists (17592186044416 - Z.of_nat (length (rt_vsh RT Σ))). change (2 ^ 47) with 140737488355328. lia.
Qed.

Section Keep.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** the granule of [x] above the ceiling is element [(x - c) / 8] of the shadow list above it *)
Lemma shad_above : forall c x, c mod 8 = 0 -> c <= x -> shad x = shad c + (x - c) / 8.
Proof. intros c x C8 Hx. unfold shad. Z.div_mod_to_equations. lia. Qed.

Lemma art_acc_stack_keep : forall (Σ Σ' : rts RT) (m m' : mem) (B n : Z),
  ART RT Σ m -> ART RT Σ' m' -> rt_vsh RT Σ' = rt_vsh RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  rt_sp0 RT Σ - STACK_WIN <= B -> B + n <= USTACK_TOP -> acc bsegs m B n -> acc bsegs m' B n.
Proof using AF.
  intros Σ Σ' m m' B n HA HA' EV ES HB HN AC i Hi.
  assert (EC : rt_ceil RT Σ' = rt_ceil RT Σ) by (unfold rt_ceil; rewrite EV; reflexivity).
  pose proof (rt_ceil_mod8 RT Σ) as C8.
  destruct (Z_lt_le_dec (B + i) (rt_ceil RT Σ)) as [LT|GE].
  - destruct (af_acc_stack RT AF Σ' m' (B + i) 1 HA' ltac:(rewrite ES; lia) ltac:(rewrite EC; lia) 0 ltac:(lia))
      as (b & Hb & Ok).
    rewrite Z.add_0_r in Hb, Ok. exists b. split; assumption.
  - destruct (AC i Hi) as (b & Hb & Ok). exists b. split; [| exact Ok].
    pose proof (af_vsh_bytes RT AF Σ m HA) as V. pose proof (af_vsh_bytes RT AF Σ' m' HA') as V'.
    rewrite EC, EV in V'.
    assert (LEN : rt_ceil RT Σ + 8 * Z.of_nat (length (rt_vsh RT Σ)) = USTACK_TOP)
      by (unfold rt_ceil, USTACK_TOP; change (2 ^ 47) with 140737488355328; lia).
    set (c := rt_ceil RT Σ) in *. set (v := rt_vsh RT Σ) in *.
    pose proof (shad_above c (B + i) C8 GE) as SA.
    assert (D0 : 0 <= (B + i - c) / 8) by (apply Z.div_pos; lia).
    set (j := Z.to_nat ((B + i - c) / 8)).
    assert (SJ : shad (B + i) = shad c + Z.of_nat j) by (unfold j; rewrite Z2Nat.id by exact D0; exact SA).
    assert (JL : (j < length v)%nat).
    { unfold j. apply Nat2Z.inj_lt. rewrite Z2Nat.id by exact D0. apply Z.div_lt_upper_bound; lia. }
    destruct (nth_error v j) as [b'|] eqn:NJ; [| apply nth_error_None in NJ; lia].
    assert (EB : b' = b).
    { destruct V as (_ & _ & V). destruct Hb as (_ & _ & Hb).
      specialize (V j JL). specialize (Hb 0%nat ltac:(cbn; lia)). cbn [nth_error] in Hb.
      change (Z.of_nat 0) with 0 in Hb. rewrite Z.add_0_r, SJ, V, NJ in Hb. injection Hb as E. exact E. }
    subst b'. rewrite SJ. exact (bytes_at_nth1 bsegs m' (shad c) v j b V' NJ).
Qed.

End Keep.
