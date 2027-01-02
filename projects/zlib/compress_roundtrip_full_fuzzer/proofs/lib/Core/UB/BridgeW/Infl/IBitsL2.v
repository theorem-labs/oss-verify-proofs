(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                        (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * BridgeW.Infl.IBitsL2 — piece (b4) of IH3 (iii), part 3: the root table fetch in lockstep when RT's fetch
    LEAVES (pc-inflate,           ;       ). BridgeW/Infl/IBits.decode_k_sim / decode1_sim cover RT's FetchOk only;
    here their FetchLeave twins, for a leave with no input left. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBitsL.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma decode_k_sim_leave : forall p sidx sneed t ridx cb s,
  (forall hold, 0 <= hold ->
     ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s p (sidx hold) = Base.code_enc (t (ridx hold))
     /\ sneed (Base.code_enc (t (ridx hold))) = cb (t (ridx hold)) /\ cb (t (ridx hold)) <= 15) ->
  forall f k w b b',
  brel w b -> ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w = s -> 16 <= ZBitsIn.br_bits b + 8 * Z.of_nat k ->
  gfetch f ridx t cb b = UB.Spec.PngModel.Inflate.FetchLeave b' -> ZBitsIn.br_have b' = 0 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.DECODE_k k p sidx sneed
    w = ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave (wbr w b') /\ brel (wbr w b') b'.
Proof.
  intros p sidx sneed t ridx cb s Ht f.
  induction f as [|f IH]; intros k w b b' Hb Hs Hk Hf Hv'; cbn [gfetch] in Hf; [discriminate|].
  pose proof Hb as (Hh & Hbt & _ & _ & _ & _ & _ & Hbr & Hhr & _).
  rewrite Hbt in Hbr, Hhr. rewrite Hh in Hhr.
  destruct (Ht (ZBitsIn.br_hold b) (proj1 Hhr)) as (Ec & En & E15).
  destruct (Z.leb_spec (cb (t (ridx (ZBitsIn.br_hold b)))) (ZBitsIn.br_bits b)) as [L|L]; [discriminate Hf|].
  destruct (ZBitsIn.br_pullbyte b) as [b1|] eqn:Hp.
  - destruct k as [|k]; [lia|].
    destruct (pullbyte_sim w b b1 Hb ltac:(lia) Hp) as [Hpw Hb1].
    pose proof (ZBitsIn.br_pullbyte_step b b1 Hp) as (Hv1 & Hn1 & Hbt1 & Hin1).
    destruct (IH k (wbr w b1) b1 b' Hb1 (eq_trans (wbr_s w b1) Hs) ltac:(lia) Hf Hv') as (E & Hb').
    rewrite wbr_wbr in E, Hb'.
    split; [|exact Hb'].
    rewrite decode_k_S, Hh, Hs, Ec, En, Hbt, (proj2 (Z.leb_gt _ _) L), (abind_ARun _ _ _ _ _ Hpw).
    exact E.
  - injection Hf as <-. rewrite (wbr_id w b Hb). split; [|exact Hb].
    apply ZBitsIn.br_pullbyte_none in Hp.
    destruct k as [|k]; [lia|].
    rewrite decode_k_S, Hh, Hs, Ec, En, Hbt, (proj2 (Z.leb_gt _ _) L).
    unfold ubsan_halts.ZlibSpec.zmodel.InflateState.abind. cbv beta. rewrite (pullbyte_leave_sim w b Hb Hp).
      reflexivity.
Qed.

Lemma decode1_sim_leave : forall w b b' p g root k,
  brel w b -> tview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)
    p) g root k ->
  UB.Spec.PngModel.Inflate.inf_fetch g root b = UB.Spec.PngModel.Inflate.FetchLeave b' -> ZBitsIn.br_have b' = 0 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.DECODE1 p root w =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave (wbr w b') /\ brel (wbr w b') b'.
Proof.
  intros w b b' p g root k Hb Htv Hf Hv.
  destruct Htv as [Hroot Htv].
  unfold UB.Spec.PngModel.Inflate.inf_fetch in Hf. rewrite fetch_gfetch in Hf.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.DECODE1.
  pose proof Hb as (_ & Hbt & _ & _ & _ & _ & _ & Hbr & _). rewrite Hbt in Hbr.
  match goal with |-
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.DECODE_k _ _ ?si ?sn _
    = _ /\ _ =>
    match type of Hf with gfetch _ ?ri _ ?c _ = _ =>
      assert (Ht : forall hold, 0 <= hold ->
                ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) p (si
                  hold) = Base.code_enc (g (ri hold))
                /\ sn (Base.code_enc (g (ri hold))) = c (g (ri hold)) /\ c (g (ri hold)) <= 15);
      [| pose proof (decode_k_sim_leave p si sn g ri c (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) Ht) as Hd]
    end
  end.
  { intros hold Hh. cbv beta. rewrite (bitsv_eq hold root ltac:(lia)).
    destruct (Htv _ (land_mask_range hold root ltac:(lia))) as (Ef & Hr & Hcb & _).
    rewrite Ef in Hcb |- *. rewrite (enc_bits _ Hr) in Hcb |- *.
    split; [reflexivity|split; [reflexivity|lia]]. }
  exact (Hd _ 8%nat w b b' Hb eq_refl ltac:(lia) Hf Hv).
Qed.

End RtBudS.
