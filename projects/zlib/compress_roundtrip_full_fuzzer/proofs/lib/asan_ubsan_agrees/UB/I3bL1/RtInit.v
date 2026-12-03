(* UB twin of                (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(** * I3bL1.RtInit — RT's fresh handle at the harness's inflate windowBits (              ,           ;        I3b
      link 1). NEW.

    [rt_iwb_iwb_ok]: every windowBits the harness agreement allows is one of I3Init's 35. [iw_class] / [iw_raw]: the
    wrap and window the init derives from it, by range. [rt_stW_fields]: the fresh state's fields RT's walk reads,
    computed at each of the 35 values. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import ZBitsIn.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.J1Frame.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.RtGlueIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3Init.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3Top.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma iw_class : forall iwb k, 16 * k <= iwb < 16 * k + 16 -> 0 <= k <= 2 ->
  I3Init.iwrap iwb = k + 5 /\ I3Init.iwbits iwb = iwb - 16 * k.
Proof.
  intros iwb k H Hk. unfold I3Init.iwrap, I3Init.iwbits.
  replace (iwb <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (iwb <? 48) with true by (symmetry; apply Z.ltb_lt; lia).
  split.
  - rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16.
    replace (iwb / 16) with k by (apply Z.div_unique with (iwb - 16 * k); lia). lia.
  - change 15 with (Z.ones 4). rewrite Z.land_ones by lia. change (2 ^ 4) with 16.
    symmetry. apply Z.mod_unique with k; lia.
Qed.

Lemma iw_raw : forall iwb, iwb < 0 -> I3Init.iwrap iwb = 0 /\ I3Init.iwbits iwb = - iwb.
Proof.
  intros iwb H. unfold I3Init.iwrap, I3Init.iwbits.
  replace (iwb <? 0) with true by (symmetry; apply Z.ltb_lt; lia). split; reflexivity.
Qed.

Lemma j1_weff_range : forall f w, J1Frame.j1_window_ok f w -> 9 <= J1Frame.j1_weff w <= 15 /\ 8 <= w <= 15.
Proof.
  intros f w H. unfold J1Frame.j1_weff.
  assert (Hw : 8 <= w <= 15) by (destruct f; cbn in H; lia).
  destruct (Z.eqb_spec w 8); lia.
Qed.

Lemma rt_iwb_iwb_ok : forall f w iwb,
  J1Frame.j1_window_ok f w -> RtGlueIface.rt_iwb_ok f w iwb -> I3Init.iwb_ok iwb.
Proof.
  intros f w iwb Hw H. pose proof (j1_weff_range f w Hw) as [He Hw8].
  unfold I3Init.iwb_ok, I3Init.iwb_zg, I3Init.iwb_raw, I3Init.iwb_auto.
  destruct f; cbn in H, Hw; lia.
Qed.

(** The fresh state's fields, at each of the 35 values. *)
Lemma rt_stW_fields : forall iwb, I3Init.iwb_ok iwb ->
  h_mode (s_hdr (I3Top.rt_stW iwb)) = M_HEAD
  /\ s_hold (I3Top.rt_stW iwb) = 0 /\ s_bits (I3Top.rt_stW iwb) = 0
  /\ h_wrap (s_hdr (I3Top.rt_stW iwb)) = I3Init.iwrap iwb
  /\ w_wbits (s_win (I3Top.rt_stW iwb)) = I3Init.iwbits iwb
  /\ h_last (s_hdr (I3Top.rt_stW iwb)) = 0
  /\ h_total (s_hdr (I3Top.rt_stW iwb)) = 0
  /\ w_whave (s_win (I3Top.rt_stW iwb)) = 0
  /\ w_wsize (s_win (I3Top.rt_stW iwb)) = 0
  /\ t_sane (s_tab (I3Top.rt_stW iwb)) = 1
  /\ u_offset (s_cur (I3Top.rt_stW iwb)) = 0.
Proof.
  intros iwb H. apply I3Init.iwb_ok_cases in H.
  repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end; subst iwb.
  all: repeat split; vm_compute; reflexivity.
Qed.

End RtBudS.
