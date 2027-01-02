(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                          (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(*                           (round B of the 1.4 top, TrArms road (A),           s1): rt14 REPLACE; this bridge file
   is stated against RT's 1.4 flavour (Spec.PngModel.Inflate14 via BridgeM.IRelInfl14), carried from            's
   Bridge/Infl 1.4 text by the BridgeM / BridgeW module-path map (                         ) or a 3-way merge
   (                        ) where the twin had diverged. *)
(* BridgeW twin of                          (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IArmTable — pair I9 of           TABLE, LENLENS and CODELENS.

    TABLE reads HLIT/HDIST/HCLEN; LENLENS reads the code-length code lengths in [order] and
    builds the CODES table; CODELENS decodes the literal/length and distance code lengths
    (S5: [codelens_while] with fuel 321; RT: [cl_loop] with fuel [tot + 1]), builds the
    LENS and DISTS tables ([ITree.inflate_table_sim] twice) and falls through LEN_.

    Files: [IArmTableKit] (the [icore] update lemmas, monad stepping, [inflate_table_bnd]),
    [IArmTableCLoop] (CODELENS's [while]), [IArmTableCTail] (the CODELENS arm, [cl_ok]),
    [IArmTableLLens] (the LENLENS arm, [ll_ok]); this file: the TABLE header. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmTableKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmTableCLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmTableLLens.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma arm_TABLE_ok : forall c w q,
  ctx_rel FL c -> inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_TABLE ->
  step_ok (InflateArmsU.arm_TABLE ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w)
    (UB.Spec.PngModel.Inflate14.inf_TABLE14 c q).
Proof.
  intros c w q Hctx [Hc _] Hm.
  pose proof (icore_brel _ _ Hc) as Hb.
  pose proof (icore_b8 _ _ Hc) as H8.
  pose proof (icore_retok _ _ Hc) as Hret.
  assert (Hm0 : ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) =
    UB.Spec.PngModel.Inflate.m_val UB.Spec.PngModel.Inflate.M_TABLE) by (rewrite (icore_mode _ _ Hc), Hm; reflexivity).
  unfold UB.Spec.PngModel.Inflate14.inf_TABLE14.
  destruct (UB.Spec.PngModel.Inflate.inf_nb 14 (UB.Spec.PngModel.Inflate.q_br q)) as [b|b] eqn:Hn; [|apply
    step_ok_leave; exact Hret].
  cbv zeta.
  destruct (needbits_sim w (UB.Spec.PngModel.Inflate.q_br q) b 14 Hb ltac:(lia) Hn) as (En & Hb1 & Hge & Hin1 & Hsum1).
  pose proof (nb_b8 _ _ _ Hn H8) as H81.
  unfold InflateArmsU.arm_TABLE.
  rewrite (abind_ARun _ _ _ _ _ En). cbv beta.
  assert (I0 : icore (wbr w b) (UB.Spec.PngModel.Inflate.qset_br q b))
    by (apply icore_br; [exact Hc | exact (brf_intro w _ b Hb1 Hin1 Hsum1 H81)]).
  (* HLIT *)
  rewrite (abind_ARun _ _ _ _ _ (bits_sim _ _ 5 Hb1 ltac:(lia))). cbv beta.
  rewrite abind_us. cbv beta.
  match goal with |- step_ok (ubsan_halts.ZlibSpec.zmodel.InflateState.abind
    (ubsan_halts.ZlibSpec.zmodel.InflateArms.DROPBITS 5) _ ?W) _ =>
    assert (I1 : icore W (UB.Spec.PngModel.Inflate.qset_st (UB.Spec.PngModel.Inflate.qset_br q b)
      (UB.Spec.PngModel.Inflate.set_nlen (UB.Spec.PngModel.Inflate.q_st (UB.Spec.PngModel.Inflate.qset_br q b))
                                                          (ZBitsIn.br_bits_of 5 b + 257))))
      by (eapply icore_nlen; [exact I0 | reflexivity | reflexivity])
  end.
  pose proof (icore_brel _ _ I1) as Hb2. rt_cbn_in Hb2.
  destruct (dropbits_sim _ b 5 Hb2 ltac:(lia)) as (Ed1 & Hbd1).
  rewrite (abind_ARun _ _ _ _ _ Ed1). cbv beta.
  assert (I2 := icore_br _ _ (ZBitsIn.br_dropbits 5 b) I1
                  ltac:(rt_cbn; exact (brf_drop _ b 5 Hbd1 ltac:(lia) H81))).
  (* HDIST *)
  rewrite (abind_ARun _ _ _ _ _ (bits_sim _ _ 5 Hbd1 ltac:(lia))). cbv beta.
  rewrite abind_us. cbv beta.
  match goal with |- step_ok (ubsan_halts.ZlibSpec.zmodel.InflateState.abind
    (ubsan_halts.ZlibSpec.zmodel.InflateArms.DROPBITS 5) _ ?W) _ =>
    assert (I3 : icore W (UB.Spec.PngModel.Inflate.qset_st (UB.Spec.PngModel.Inflate.qset_br
      (UB.Spec.PngModel.Inflate.qset_st (UB.Spec.PngModel.Inflate.qset_br q b) (UB.Spec.PngModel.Inflate.set_nlen
      (UB.Spec.PngModel.Inflate.q_st (UB.Spec.PngModel.Inflate.qset_br q b))
                                                          (ZBitsIn.br_bits_of 5 b + 257))) (ZBitsIn.br_dropbits 5 b))
                    (UB.Spec.PngModel.Inflate.set_ndist (UB.Spec.PngModel.Inflate.q_st (UB.Spec.PngModel.Inflate.qset_br
                      (UB.Spec.PngModel.Inflate.qset_st (UB.Spec.PngModel.Inflate.qset_br q b)
                      (UB.Spec.PngModel.Inflate.set_nlen (UB.Spec.PngModel.Inflate.q_st
                      (UB.Spec.PngModel.Inflate.qset_br q b))
                                                          (ZBitsIn.br_bits_of 5 b + 257))) (ZBitsIn.br_dropbits 5 b)))
                       (ZBitsIn.br_bits_of 5 (ZBitsIn.br_dropbits 5 b) + 1))))
      by (eapply icore_ndist; [exact I2 | reflexivity | reflexivity])
  end.
  pose proof (icore_brel _ _ I3) as Hb3. rt_cbn_in Hb3.
  destruct (dropbits_sim _ (ZBitsIn.br_dropbits 5 b) 5 Hb3 ltac:(cbn [ZBitsIn.br_dropbits ZBitsIn.br_bits]; lia))
    as (Ed2 & Hbd2).
  rewrite (abind_ARun _ _ _ _ _ Ed2). cbv beta.
  assert (I4 := icore_br _ _ (ZBitsIn.br_dropbits 5 (ZBitsIn.br_dropbits 5 b)) I3
                  ltac:(rt_cbn; apply (brf_drop _ _ 5 Hbd2 ltac:(lia));
                        cbn [ZBitsIn.br_dropbits ZBitsIn.br_bits ZBitsIn.br_next]; lia)).
  (* HCLEN *)
  rewrite (abind_ARun _ _ _ _ _ (bits_sim _ _ 4 Hbd2 ltac:(lia))). cbv beta.
  rewrite abind_us. cbv beta.
  match goal with |- step_ok (ubsan_halts.ZlibSpec.zmodel.InflateState.abind
    (ubsan_halts.ZlibSpec.zmodel.InflateArms.DROPBITS 4) _ ?W) _ =>
    match type of I4 with icore _ ?Q4 =>
      assert (I5 : icore W (UB.Spec.PngModel.Inflate.qset_st Q4 (UB.Spec.PngModel.Inflate.set_ncode
        (UB.Spec.PngModel.Inflate.q_st Q4)
                                (ZBitsIn.br_bits_of 4 (ZBitsIn.br_dropbits 5 (ZBitsIn.br_dropbits 5 b)) + 4))))
        by (eapply icore_ncode; [exact I4 | reflexivity | reflexivity])
    end
  end.
  pose proof (icore_brel _ _ I5) as Hb5. rt_cbn_in Hb5.
  destruct (dropbits_sim _ (ZBitsIn.br_dropbits 5 (ZBitsIn.br_dropbits 5 b)) 4 Hb5
              ltac:(cbn [ZBitsIn.br_dropbits ZBitsIn.br_bits]; lia)) as (Ed3 & Hbd3).
  rewrite (abind_ARun _ _ _ _ _ Ed3). cbv beta.
  assert (I6 := icore_br _ _ (ZBitsIn.br_dropbits 4 (ZBitsIn.br_dropbits 5 (ZBitsIn.br_dropbits 5 b))) I5
                  ltac:(rt_cbn; apply (brf_drop _ _ 4 Hbd3 ltac:(lia));
                        cbn [ZBitsIn.br_dropbits ZBitsIn.br_bits ZBitsIn.br_next]; lia)).
  (* the 286/30 check *)
  rewrite abind_gs. cbv beta.
  pose proof (icore_bld _ _ I6) as (Hnc6 & Hnl6 & Hnd6 & _). rt_cbn_in Hnl6. rt_cbn_in Hnd6. rt_cbn_in Hnc6.
  rewrite Hnl6, Hnd6.
  pose proof (bits_of_nonneg 5 b ltac:(lia)) as Hv1.
  pose proof (bits_of_nonneg 5 (ZBitsIn.br_dropbits 5 b) ltac:(lia)) as Hv2.
  pose proof (bits_of_nonneg 4 (ZBitsIn.br_dropbits 5 (ZBitsIn.br_dropbits 5 b)) ltac:(lia)) as Hv3.
  destruct ((286 <? ZBitsIn.br_bits_of 5 b + 257) || (30 <? ZBitsIn.br_bits_of 5 (ZBitsIn.br_dropbits 5 b) + 1))
    eqn:Ebad;
    [apply step_ok_bad; reflexivity|].
  apply orb_false_iff in Ebad as [Eb1 Eb2]. apply Z.ltb_ge in Eb1, Eb2.
  cbv iota.
  rewrite abind_us. cbv beta.
  rewrite abind_setmode. cbv beta.
  (* into LENLENS *)
  apply ll_ok.
  - exact Hctx.
  - eapply icore_req.
    + eapply (icore_setmode _ _ _ _ UB.Spec.PngModel.Inflate.M_LENLENS).
      * eapply (icore_have _ _ _ _ 0); [exact I6 | reflexivity | reflexivity].
      * reflexivity.
      * reflexivity.
      * autorewrite with s5w s5wbr s5i_have s5i_ncode s5i_ndist s5i_nlen. rewrite Hm0.
        intros E. cbv in E. discriminate E.
    + reflexivity.
  - reflexivity.
  - reflexivity.
  - rt_cbn. lia.
  - rt_cbn. lia.
  - rt_cbn. lia.
Qed.

End RtBudS.
