(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                        (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                        (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IArmLit — pair I10 of         , the output arms: LIT and MATCH.

    LIT writes one byte.  MATCH copies [min(length, left)] bytes from [offset] back in the
    output (S5: [match_copy] over its array; RT: [ob_copyn] over the closure); a copy from
    before this call's output would read the window, which is empty in the harness's call
    ([whave = 0]), so that branch only leads to BAD.

    The kit is [IArmLitKit] (moving [icore] across one write), the MATCH proof is in
    [IArmLitMatch]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLitKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLitMatch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma arm_LIT_ok : forall w q,
  inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LIT ->
  step_ok (InflateArmsU.arm_LIT w) (UB.Spec.PngModel.Inflate.inf_LIT q).
Proof.
  intros w q [H Ht] Hmode. unfold imode in Ht. rewrite Hmode in Ht.
  pose proof (icore_regs w q H) as (Hput & Hleft & _ & _ & Hp0 & Hl0 & H31 & _).
  pose proof (icore_outbuf w q H) as (Hlen & Hrel).
  pose proof (icore_cur w q H) as (EL & _ & _ & _ & _).
  rewrite Hput, Hleft in Hrel, Hlen. rewrite Hput in Hp0. rewrite Hleft in Hl0.
  rewrite Hput, Hleft in H31.
  unfold UB.Spec.PngModel.Inflate.inf_LIT. cbv zeta.
  unfold InflateArmsU.arm_LIT. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind
    ubsan_halts.ZlibSpec.zmodel.InflateState.gr].
  rewrite Hleft.
  destruct (Z.eqb_spec (UB.Spec.PngModel.Inflate.o_left (UB.Spec.PngModel.Inflate.q_ob q)) 0) as [E0|E0].
  { apply step_ok_leave_ok. exact (icore_ret w q H). }
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.gs
    ubsan_halts.ZlibSpec.zmodel.InflateState.uc ubsan_halts.ZlibSpec.zmodel.InflateState.ur
    ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode ubsan_halts.ZlibSpec.zmodel.InflateState.us].
  apply step_ok_cont. apply inv_blk; [|left; reflexivity].
  set (o' := UB.Spec.PngModel.Inflate.ob_write (UB.Spec.PngModel.Inflate.q_ob q) (Base.u8
    (UB.Spec.PngModel.Inflate.u_length (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q))))).
  set (q1 := UB.Spec.PngModel.Inflate.qset_ob q o').
  match goal with |- icb (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s ?W _) _ => set (W1 := W) end.
  assert (Hc1 : icore W1 q1).
  { apply (T_outp _ _ W1 q1 H).
    all: try unfold W1; try unfold q1; s5_simpl; rt_cbn.
    all: try reflexivity.
    all: try unfold o'; cbn [UB.Spec.PngModel.Inflate.ob_write UB.Spec.PngModel.Inflate.o_buf
      UB.Spec.PngModel.Inflate.o_put UB.Spec.PngModel.Inflate.o_left].
    - rewrite arr_len_set. reflexivity.
    - rewrite Hput. reflexivity.
    - rewrite Hleft. try apply wrap32_id. lia.
    - rewrite Hput. lia.
    - rewrite Hleft, ?wrap32_id by lia. lia.
    - rewrite Hput, Hleft, ?wrap32_id by lia. lia.
    - rewrite Hput, Hleft, ?wrap32_id by lia.
      replace (UB.Spec.PngModel.Inflate.o_put (UB.Spec.PngModel.Inflate.q_ob q) + 1 + (UB.Spec.PngModel.Inflate.o_left
        (UB.Spec.PngModel.Inflate.q_ob q) - 1))
        with (UB.Spec.PngModel.Inflate.o_put (UB.Spec.PngModel.Inflate.q_ob q) + UB.Spec.PngModel.Inflate.o_left
          (UB.Spec.PngModel.Inflate.q_ob q)) by lia.
      rewrite EL, k_wrap8_u8.
      apply arr_rel_set; [exact Hrel|]. intros. rewrite Hlen. lia.
    - apply zbytes_zset; [exact (icore_obytes w q H) | apply u8_byte]. }
  assert (Ht1 : tviews_blk W1 q1).
  { apply (tvb_tr _ _ _ _ Ht); try unfold W1; try unfold q1; s5_simpl; reflexivity. }
  apply B_mode; [split; assumption | | reflexivity].
  apply (icore_not_head _ _ Hc1). change (UB.Spec.PngModel.Inflate.q_mode q <> UB.Spec.PngModel.Inflate.M_HEAD). rewrite
    Hmode. discriminate.
Qed.

Lemma arm_MATCH_ok : forall w q,
  inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_MATCH ->
  step_ok (InflateArmsU.arm_MATCH ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref w)
    (UB.Spec.PngModel.Inflate.inf_MATCH q).
Proof. exact arm_MATCH_ok'. Qed.

End RtBudS.
