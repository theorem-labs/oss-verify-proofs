(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                       (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * BridgeW.Infl.IBitsL — piece (b4) of IH3 (iii), part 1: NEEDBITS in lockstep when RT's NEEDBITS LEAVES
    (pc-inflate,           ;       ). BridgeW/Infl/IBits.needbits_go_sim covers RT's NBOk only; here its NBLeave
    twin, for a leave with no input left: S5's NEEDBITS leaves too, at S5's state with RT's reader. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma pullbyte_leave_sim : forall w b, brel w b -> ZBitsIn.br_have b = 0 -> InflateArmsU.PULLBYTE w =
  ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave w.
Proof.
  intros w b Hb Hv. pose proof Hb as (_ & _ & _ & Hhv & _).
  unfold InflateArmsU.PULLBYTE. cbv zeta. rewrite Hhv, Hv. reflexivity.
Qed.

Lemma needbits_go_sim_leave : forall f k w b b' n,
  brel w b -> n <= 32 -> n <= ZBitsIn.br_bits b + 8 * Z.of_nat k ->
  UB.Spec.PngModel.Inflate.inf_nb_go f n b = UB.Spec.PngModel.Inflate.NBLeave b' -> ZBitsIn.br_have b' = 0 ->
  InflateArmsU.NEEDBITS_k k n w = ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave (wbr w b') /\ brel (wbr w b') b'.
Proof.
  induction f as [|f IH]; intros k w b b' n Hb Hn32 Hk Hf Hv'; cbn [UB.Spec.PngModel.Inflate.inf_nb_go] in Hf;
    pose proof Hb as (_ & Hbt & _).
  - destruct (Z.ltb_spec (ZBitsIn.br_bits b) n) as [L|L]; [|discriminate Hf].
    injection Hf as <-. rewrite (wbr_id w b Hb). split; [|exact Hb].
    destruct k as [|k]; [lia|].
    rewrite needbits_k_S, Hbt, (proj2 (Z.ltb_lt _ _) L).
    unfold ubsan_halts.ZlibSpec.zmodel.InflateState.abind. cbv beta. rewrite (pullbyte_leave_sim w b Hb Hv').
      reflexivity.
  - destruct (Z.ltb_spec (ZBitsIn.br_bits b) n) as [L|L]; [|discriminate Hf].
    destruct (ZBitsIn.br_pullbyte b) as [b1|] eqn:Hp.
    + destruct k as [|k]; [lia|].
      destruct (pullbyte_sim w b b1 Hb ltac:(lia) Hp) as [Hpw Hb1].
      pose proof (ZBitsIn.br_pullbyte_step b b1 Hp) as (Hv1 & Hn1 & Hbt1 & Hin1).
      destruct (IH k (wbr w b1) b1 b' n Hb1 Hn32 ltac:(lia) Hf Hv') as (E & Hb').
      rewrite wbr_wbr in E, Hb'.
      split; [|exact Hb'].
      rewrite needbits_k_S, Hbt, (proj2 (Z.ltb_lt _ _) L), (abind_ARun _ _ _ _ _ Hpw). exact E.
    + injection Hf as <-. rewrite (wbr_id w b Hb). split; [|exact Hb].
      destruct k as [|k]; [lia|].
      apply ZBitsIn.br_pullbyte_none in Hp.
      rewrite needbits_k_S, Hbt, (proj2 (Z.ltb_lt _ _) L).
      unfold ubsan_halts.ZlibSpec.zmodel.InflateState.abind. cbv beta. rewrite (pullbyte_leave_sim w b Hb Hp).
        reflexivity.
Qed.

Lemma needbits_sim_leave : forall w b b' n,
  brel w b -> 0 <= n <= 32 -> UB.Spec.PngModel.Inflate.inf_nb n b = UB.Spec.PngModel.Inflate.NBLeave b' ->
    ZBitsIn.br_have b' = 0 ->
  InflateArmsU.NEEDBITS n w = ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave (wbr w b') /\ brel (wbr w b') b'.
Proof.
  intros w b b' n Hb Hn Hf Hv. unfold UB.Spec.PngModel.Inflate.inf_nb in Hf. unfold InflateArmsU.NEEDBITS.
  pose proof Hb as (_ & Hbt & _ & _ & _ & _ & _ & Hbr & _). rewrite Hbt in Hbr.
  exact (needbits_go_sim_leave _ 8 w b b' n Hb ltac:(lia) ltac:(lia) Hf Hv).
Qed.

End RtBudS.
