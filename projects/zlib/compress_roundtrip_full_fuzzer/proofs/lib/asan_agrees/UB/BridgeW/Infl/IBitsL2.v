(* U twin of                        (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * BridgeW.Infl.IBitsL2 — piece (b4) of IH3 (iii), part 3: the root table fetch in lockstep when RT's fetch
    LEAVES (pc-inflate,           ;       ). BridgeW/Infl/IBits.decode_k_sim / decode1_sim cover RT's FetchOk only;
    here their FetchLeave twins, for a leave with no input left. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require InflateArms.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require ZBitsIn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require Import IRelArr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IRelInfl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IBits.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IBitsL.
Local Open Scope Z_scope.

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
(* kitfix4 alias stage: Module IAU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU expanded *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma decode_k_sim_leave : forall p sidx sneed t ridx cb s,
  (forall hold, 0 <= hold ->
     IS.code_at s p (sidx hold) = RBa.code_enc (t (ridx hold))
     /\ sneed (RBa.code_enc (t (ridx hold))) = cb (t (ridx hold)) /\ cb (t (ridx hold)) <= 15) ->
  forall f k w b b',
  brel w b -> IS.w_s w = s -> 16 <= RB.br_bits b + 8 * Z.of_nat k ->
  gfetch f ridx t cb b = RI.FetchLeave b' -> RB.br_have b' = 0 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.DECODE_k k p sidx sneed w = IS.ALeave (wbr w b') /\ brel (wbr w b') b'.
Proof.
  intros p sidx sneed t ridx cb s Ht f.
  induction f as [|f IH]; intros k w b b' Hb Hs Hk Hf Hv'; cbn [gfetch] in Hf; [discriminate|].
  pose proof Hb as (Hh & Hbt & _ & _ & _ & _ & _ & Hbr & Hhr & _).
  rewrite Hbt in Hbr, Hhr. rewrite Hh in Hhr.
  destruct (Ht (RB.br_hold b) (proj1 Hhr)) as (Ec & En & E15).
  destruct (Z.leb_spec (cb (t (ridx (RB.br_hold b)))) (RB.br_bits b)) as [L|L]; [discriminate Hf|].
  destruct (RB.br_pullbyte b) as [b1|] eqn:Hp.
  - destruct k as [|k]; [lia|].
    destruct (pullbyte_sim w b b1 Hb ltac:(lia) Hp) as [Hpw Hb1].
    pose proof (RB.br_pullbyte_step b b1 Hp) as (Hv1 & Hn1 & Hbt1 & Hin1).
    destruct (IH k (wbr w b1) b1 b' Hb1 (eq_trans (wbr_s w b1) Hs) ltac:(lia) Hf Hv') as (E & Hb').
    rewrite wbr_wbr in E, Hb'.
    split; [|exact Hb'].
    rewrite decode_k_S, Hh, Hs, Ec, En, Hbt, (proj2 (Z.leb_gt _ _) L), (abind_ARun _ _ _ _ _ Hpw).
    exact E.
  - injection Hf as <-. rewrite (wbr_id w b Hb). split; [|exact Hb].
    apply RB.br_pullbyte_none in Hp.
    destruct k as [|k]; [lia|].
    rewrite decode_k_S, Hh, Hs, Ec, En, Hbt, (proj2 (Z.leb_gt _ _) L).
    unfold IS.abind. cbv beta. rewrite (pullbyte_leave_sim w b Hb Hp). reflexivity.
Qed.

Lemma decode1_sim_leave : forall w b b' p g root k,
  brel w b -> tview (IS.code_at (IS.w_s w) p) g root k ->
  RI.inf_fetch g root b = RI.FetchLeave b' -> RB.br_have b' = 0 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.DECODE1 p root w = IS.ALeave (wbr w b') /\ brel (wbr w b') b'.
Proof.
  intros w b b' p g root k Hb Htv Hf Hv.
  destruct Htv as [Hroot Htv].
  unfold RI.inf_fetch in Hf. rewrite fetch_gfetch in Hf.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.DECODE1.
  pose proof Hb as (_ & Hbt & _ & _ & _ & _ & _ & Hbr & _). rewrite Hbt in Hbr.
  match goal with |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.DECODE_k _ _ ?si ?sn _ = _ /\ _ =>
    match type of Hf with gfetch _ ?ri _ ?c _ = _ =>
      assert (Ht : forall hold, 0 <= hold ->
                IS.code_at (IS.w_s w) p (si hold) = RBa.code_enc (g (ri hold))
                /\ sn (RBa.code_enc (g (ri hold))) = c (g (ri hold)) /\ c (g (ri hold)) <= 15);
      [| pose proof (decode_k_sim_leave p si sn g ri c (IS.w_s w) Ht) as Hd]
    end
  end.
  { intros hold Hh. cbv beta. rewrite (bitsv_eq hold root ltac:(lia)).
    destruct (Htv _ (land_mask_range hold root ltac:(lia))) as (Ef & Hr & Hcb & _).
    rewrite Ef in Hcb |- *. rewrite (enc_bits _ Hr) in Hcb |- *.
    split; [reflexivity|split; [reflexivity|lia]]. }
  exact (Hd _ 8%nat w b b' Hb eq_refl ltac:(lia) Hf Hv).
Qed.

End RtBudS.
