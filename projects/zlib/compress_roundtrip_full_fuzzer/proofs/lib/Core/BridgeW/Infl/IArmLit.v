(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState
  ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base
  Core.Spec.PngModel.ZBitsIn Core.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr
  Core.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeW.Infl.IInv
  Core.BridgeW.Infl.IBits Core.BridgeW.Infl.IArmLitKit Core.BridgeW.Infl.IArmLitMatch.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Lemma arm_LIT_ok : forall w q,
  inv w q -> Core.Spec.PngModel.Inflate.q_mode q = Core.Spec.PngModel.Inflate.M_LIT ->
  step_ok (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_LIT w) (Core.Spec.PngModel.Inflate.inf_LIT q).
Proof.
  intros w q [H Ht] Hmode. unfold imode in Ht. rewrite Hmode in Ht.
  pose proof (icore_regs w q H) as (Hput & Hleft & _ & _ & Hp0 & Hl0 & H31 & _).
  pose proof (icore_outbuf w q H) as (Hlen & Hrel).
  pose proof (icore_cur w q H) as (EL & _ & _ & _ & _).
  rewrite Hput, Hleft in Hrel, Hlen. rewrite Hput in Hp0. rewrite Hleft in Hl0.
  rewrite Hput, Hleft in H31.
  unfold Core.Spec.PngModel.Inflate.inf_LIT. cbv zeta.
  unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_LIT. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind
    ubsan_halts.ZlibSpec.zmodel.InflateState.gr].
  rewrite Hleft.
  destruct (Z.eqb_spec (Core.Spec.PngModel.Inflate.o_left (Core.Spec.PngModel.Inflate.q_ob q)) 0) as [E0|E0].
  { apply step_ok_leave_ok. exact (icore_ret w q H). }
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.gs
    ubsan_halts.ZlibSpec.zmodel.InflateState.uc ubsan_halts.ZlibSpec.zmodel.InflateState.ur
    ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode ubsan_halts.ZlibSpec.zmodel.InflateState.us].
  apply step_ok_cont. apply inv_blk; [|left; reflexivity].
  set (o' := Core.Spec.PngModel.Inflate.ob_write (Core.Spec.PngModel.Inflate.q_ob q) (Base.u8
    (Core.Spec.PngModel.Inflate.u_length (Core.Spec.PngModel.Inflate.s_cur (Core.Spec.PngModel.Inflate.q_st q))))).
  set (q1 := Core.Spec.PngModel.Inflate.qset_ob q o').
  match goal with |- icb (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s ?W _) _ => set (W1 := W) end.
  assert (Hc1 : icore W1 q1).
  { apply (T_outp _ _ W1 q1 H).
    all: try unfold W1; try unfold q1; s5_simpl; rt_cbn.
    all: try reflexivity.
    all: try unfold o'; cbn [Core.Spec.PngModel.Inflate.ob_write Core.Spec.PngModel.Inflate.o_buf
      Core.Spec.PngModel.Inflate.o_put Core.Spec.PngModel.Inflate.o_left].
    - rewrite arr_len_set. reflexivity.
    - rewrite Hput. reflexivity.
    - rewrite Hleft. apply wrap32_id. lia.
    - rewrite Hput. lia.
    - rewrite Hleft, wrap32_id by lia. lia.
    - rewrite Hput, Hleft, wrap32_id by lia. lia.
    - rewrite Hput, Hleft, wrap32_id by lia.
      replace (Core.Spec.PngModel.Inflate.o_put (Core.Spec.PngModel.Inflate.q_ob q) + 1 +
        (Core.Spec.PngModel.Inflate.o_left (Core.Spec.PngModel.Inflate.q_ob q) - 1))
        with (Core.Spec.PngModel.Inflate.o_put (Core.Spec.PngModel.Inflate.q_ob q) + Core.Spec.PngModel.Inflate.o_left
          (Core.Spec.PngModel.Inflate.q_ob q)) by lia.
      rewrite EL, k_wrap8_u8.
      apply arr_rel_set; [exact Hrel|]. intros. rewrite Hlen. lia.
    - apply zbytes_zset; [exact (icore_obytes w q H) | apply u8_byte]. }
  assert (Ht1 : tviews_blk W1 q1).
  { apply (tvb_tr _ _ _ _ Ht); try unfold W1; try unfold q1; s5_simpl; reflexivity. }
  apply B_mode; [split; assumption | | reflexivity].
  apply (icore_not_head _ _ Hc1). change (Core.Spec.PngModel.Inflate.q_mode q <> Core.Spec.PngModel.Inflate.M_HEAD).
    rewrite Hmode. discriminate.
Qed.

Lemma arm_MATCH_ok : forall w q,
  inv w q -> Core.Spec.PngModel.Inflate.q_mode q = Core.Spec.PngModel.Inflate.M_MATCH ->
  step_ok (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_MATCH ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref w)
    (Core.Spec.PngModel.Inflate.inf_MATCH q).
Proof. exact arm_MATCH_ok'. Qed.
