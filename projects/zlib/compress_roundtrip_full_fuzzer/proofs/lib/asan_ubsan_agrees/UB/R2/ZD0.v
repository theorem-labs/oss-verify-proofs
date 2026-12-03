(* U twin of          (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZD0 — UI of gz_look's handle (pc-inflate,           ; D's UI0)

    [UI0_ok : UB.R2.ZS2n.UI0]: the state of [i0 j p] (inflateInit2(31) on the junk bytes [j], then inflateReset at the
    magic) is UI for every junk [j].
    - UR: the two resets fix every field SRNGq bounds tightly (mode, last, havedict, flags, dmax, head, hold, bits,
      the code pointers, next, sane, back, total, the window fields); the others are the junk's u16 / u32 / u64
      reads, in range by construction.
    - sinv / binv_saved / cks: UB.spec.zmodel.InflateInvApi.reset_ok on the second reset. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2n.
Import ListNotations.
Local Open Scope Z_scope.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma init_u16_rng : forall g b i, 0 <= init_u16 g b i < 2 ^ 16.
Proof.
  intros. unfold init_u16. pose proof (wrap8_range (g (b + 2 * i))). pose proof (wrap8_range (g (b + 2 * i + 1))).
  change (2 ^ 8) with 256 in *. change (2 ^ 16) with 65536. lia.
Qed.

Lemma init_u32_rng : forall g b i, 0 <= init_u32 g b i < 2 ^ 32.
Proof.
  intros. unfold init_u32. pose proof (init_u16_rng g b (2 * i)). pose proof (init_u16_rng g b (2 * i + 1)).
  change (2 ^ 16) with 65536 in *. change (2 ^ 32) with 4294967296. lia.
Qed.

Lemma init_u64_rng : forall g b i, 0 <= init_u64 g b i < 2 ^ 64.
Proof.
  intros. unfold init_u64. pose proof (init_u32_rng g b (2 * i)). pose proof (init_u32_rng g b (2 * i + 1)).
  change (2 ^ 32) with 4294967296 in *. change (2 ^ 64) with 18446744073709551616. lia.
Qed.

(** One conjunct of UR at the computed state. *)
End RtBudS.
Ltac ur_close :=
  first
    [ match goal with |- context [init_u64 ?g ?b ?i] => pose proof (init_u64_rng g b i); lia end
    | match goal with |- context [init_u32 ?g ?b ?i] => pose proof (init_u32_rng g b i); lia end
    | (intros i Hi; unfold iarr_u16_of, iarr_u32_of; rewrite arr_get_init; first [apply init_u16_rng | apply init_u32_rng])
    | (unfold iarr_u16_of, iarr_u32_of; rewrite arr_get_init;
       first [ match goal with |- context [init_u16 ?g ?b ?k] => pose proof (init_u16_rng g b k); lia end
             | match goal with |- context [init_u32 ?g ?b ?k] => pose proof (init_u32_rng g b k); lia end ])
    | (intros i Hi; rewrite arr_len_make in Hi; lia)
    | (match goal with H : context [arr_len (arr_make _ _)] |- _ => rewrite arr_len_make in H; lia end)
    | (intros H; exfalso; apply H; reflexivity)
    | (right; unfold HEAD, SYNC; lia)
    | (rewrite arr_len_make; reflexivity)
    | reflexivity
    | lia
    | (unfold HEAD, SYNC; lia)
    | (vm_compute; first [reflexivity | (intros H; discriminate H)])
    | (match goal with |- ?G => idtac "URGOAL" G end; fail) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Theorem UI0_ok : UB.R2.ZS2n.UI0.
Proof.
  intros ptr j p. unfold i0, gi_reset_of. cbn [ii_x ii_z].
  destruct (inflateReset ivar_ref (fst (init31 j)) (snd (init31 j))) as [[s' z'] rc] eqn:E. cbn [ii_x].
  assert (Hm : is_mode (fst (init31 j)) = HEAD) by reflexivity.
  pose proof (ireset_head_ok ivar_ref (fst (init31 j)) (snd (init31 j)) Hm) as R. rewrite E in R. cbn [snd] in R.
  assert (A1 : arr_len (is_lens (fst (init31 j))) = 320) by reflexivity.
  assert (A2 : arr_len (is_work (fst (init31 j))) = 288) by reflexivity.
  assert (A3 : arr_len (is_codes (fst (init31 j))) = 1444) by reflexivity.
  destruct (reset_ok ivar_ref _ _ s' z' rc E R A1 A2 A3) as (SI & BS & CK).
  assert (Es : s' = fst (fst (inflateReset ivar_ref (fst (init31 j)) (snd (init31 j))))) by (rewrite E; reflexivity).
  split; [| exact (conj SI (conj BS CK))].
  rewrite Es. clear.
  unfold UR, SRNGq, init31, init31_pre, iinit_pre, inflateReset, inflateResetKeep, auxp.
  cbn -[init_u16 init_u32 init_u64 arr_init arr_make arr_len arr_get Z.pow iarr_u16_of iarr_u32_of].
  repeat split; ur_close.
Qed.

End RtBudS.
