(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                               (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IArmTableCLoop — pair I9: CODELENS's inner [while], S5 vs RT.

    S5's [codelens_while] (fuel 321) against RT's [cl_loop] (fuel [tot + 1]), one
    [codelens_body] against one [cl_step].  The invariant [clinv] carries [icore] of the
    partial state (RT's [put_cl]), the code-length table's [tview], and the facts the
    LENS/DISTS builds need afterwards: [have <= tot <= 316] and every length written so far
    is at most 15.  S5's fuel is never the binding one: on RT's [ClDone] path RT's own
    fuel [tot + 1 <= 317] sufficed, and S5 takes one trip per RT trip. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmTableKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition clinv (q0 : UB.Spec.PngModel.Inflate.InfSt) (t : Base.ztbl) (nb tot : Z) (w :
  ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (cs : UB.Spec.PngModel.Inflate.ClSt) : Prop :=
  icore w (put_cl q0 cs)
  /\ tview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w))) t nb KCodes
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = nb
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_nlen (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) +
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_ndist (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = tot
  /\ 0 <= UB.Spec.PngModel.Inflate.cl_have cs <= tot /\ tot <= 316
  /\ (forall i, 0 <= i < UB.Spec.PngModel.Inflate.cl_have cs -> 0 <= UB.Spec.PngModel.Inflate.cl_lens cs i <= 15).

Lemma codelens_while_S : forall k w,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.codelens_while (S k) w =
  if ubsan_halts.ZlibSpec.zmodel.InflateState.is_have (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) <?
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_nlen (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) +
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_ndist (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)
  then ubsan_halts.ZlibSpec.zmodel.InflateState.abind
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.codelens_body (fun c
    => if c then
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.codelens_while k else
    ubsan_halts.ZlibSpec.zmodel.InflateState.aret tt) w
  else ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt w.
Proof.
  intros k w.
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.codelens_while
    (S k) w) with
    ((if ubsan_halts.ZlibSpec.zmodel.InflateState.is_have (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) <?
      ubsan_halts.ZlibSpec.zmodel.InflateState.is_nlen (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) +
      ubsan_halts.ZlibSpec.zmodel.InflateState.is_ndist (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)
      then ubsan_halts.ZlibSpec.zmodel.InflateState.abind
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.codelens_body (fun
        c => if c then
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.codelens_while k
        else ubsan_halts.ZlibSpec.zmodel.InflateState.aret tt)
      else ubsan_halts.ZlibSpec.zmodel.InflateState.aret tt) w).
  destruct (_ <? _); reflexivity.
Qed.

Lemma bits_of_nonneg : forall n b, 0 <= n -> 0 <= ZBitsIn.br_bits_of n b < 2 ^ n.
Proof. intros n b Hn. unfold ZBitsIn.br_bits_of. apply land_mask_range. exact Hn. Qed.

(** The common end of the three repeat symbols: [lens_repeat] and the new invariant. *)
Lemma cl_rep_fin : forall q0 t nb tot w cs W b2 cp lenS lenR,
  clinv q0 t nb tot w cs ->
  icore W (UB.Spec.PngModel.Inflate.qset_br (put_cl q0 cs) b2) -> ubsan_halts.ZlibSpec.zmodel.InflateState.w_s W =
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w ->
  UB.Spec.PngModel.Inflate.cl_have cs + cp <= tot -> 3 <= cp -> lenS = lenR -> 0 <= lenR <= 15 ->
  exists W', ubsan_halts.ZlibSpec.zmodel.InflateState.abind
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.lens_repeat cp lenS)
    (fun _ => ubsan_halts.ZlibSpec.zmodel.InflateState.aret true) W = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun true
    W'
    /\ clinv q0 t nb tot W'
         (UB.Spec.PngModel.Inflate.mkClSt (UB.Spec.PngModel.Inflate.cl_have cs + cp) (UB.Spec.PngModel.Inflate.zfill
           (Z.to_nat cp) (UB.Spec.PngModel.Inflate.cl_lens cs) (UB.Spec.PngModel.Inflate.cl_have cs) lenR) b2).
Proof.
  intros q0 t nb tot w cs W b2 cp lenS lenR HI HW HWs Hcp H3 -> Hlen.
  destruct HI as (Hc & Htv & Hnb & Htot & Hh & H316 & Hlr).
  pose proof (icore_bld _ _ HW) as (_ & _ & _ & Hhv & Hll & Hlrel & _).
  unfold put_cl in Hhv, Hlrel. rt_cbn_in Hhv. rt_cbn_in Hlrel.
  rewrite (abind_ARun _ _ _ _ _ (lens_repeat_eq cp lenR W)). cbv beta. rewrite aret_eq.
  rewrite Hhv.
  match goal with |- context [loopZ cp (rep_step lenR) ?st] =>
    destruct (rep_loop cp (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lens
      (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s W)) (UB.Spec.PngModel.Inflate.cl_lens cs)
      (UB.Spec.PngModel.Inflate.cl_have cs) lenR st eq_refl
                ltac:(lia) ltac:(lia) ltac:(unfold NLENS; lia) Hll Hlrel ltac:(lia)) as (L' & EL & HL'l & HL'r)
  end.
  rewrite EL. cbv iota.
  eexists; split; [reflexivity|].
  unfold clinv. split; [|split; [|split; [|split; [|split; [|split]]]]].
  - eapply icore_req.
    + exact (icore_lens_have _ _ _ _ (UB.Spec.PngModel.Inflate.zfill (Z.to_nat cp) (UB.Spec.PngModel.Inflate.cl_lens cs)
      (UB.Spec.PngModel.Inflate.cl_have cs) lenR) _
               (UB.Spec.PngModel.Inflate.cl_have cs + cp) HW eq_refl HL'l HL'r eq_refl).
    + reflexivity.
  - autorewrite with s5w s5i_have s5i_lens.
    rewrite (code_at_eq _ (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s W)) by (autorewrite with s5i_have s5i_lens;
      reflexivity).
    rewrite HWs. exact Htv.
  - autorewrite with s5w s5i_have s5i_lens. rewrite HWs. exact Hnb.
  - autorewrite with s5w s5i_have s5i_lens. rewrite HWs. exact Htot.
  - cbn [UB.Spec.PngModel.Inflate.cl_have]. lia.
  - exact H316.
  - intros i Hi. cbn [UB.Spec.PngModel.Inflate.cl_have UB.Spec.PngModel.Inflate.cl_lens] in Hi |- *.
    destruct (Z_lt_le_dec i (UB.Spec.PngModel.Inflate.cl_have cs)) as [Lt|Ge].
    + rewrite UB.Spec.PngModel.Inflate.zfill_miss by (intros m Hm; lia). apply Hlr; lia.
    + replace i with (UB.Spec.PngModel.Inflate.cl_have cs + Z.of_nat (Z.to_nat (i - UB.Spec.PngModel.Inflate.cl_have
      cs))) by lia.
      rewrite UB.Spec.PngModel.Inflate.zfill_hit by lia. exact Hlen.
Qed.

(** The 17/18 symbols (a run of zeros): NEEDBITS, DROPBITS, BITS, DROPBITS, then [lens_repeat]. *)
Lemma cl_rep_zero : forall q0 t nb tot w cs b1 b2 cb k base (bad : ubsan_halts.ZlibSpec.zmodel.InflateState.AM bool),
  clinv q0 t nb tot w cs ->
  icore (wbr w b1) (UB.Spec.PngModel.Inflate.qset_br (put_cl q0 cs) b1) -> brel (wbr w b1) b1 ->
  0 <= cb <= 15 -> 1 <= k <= 7 -> 3 <= base ->
  UB.Spec.PngModel.Inflate.inf_nb (cb + k) b1 = UB.Spec.PngModel.Inflate.NBOk b2 ->
  (tot <? UB.Spec.PngModel.Inflate.cl_have cs + (base + ZBitsIn.br_bits_of k (ZBitsIn.br_dropbits cb b2))) = false ->
  exists w',
    ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.abind
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.NEEDBITS (cb + k))
      (fun _ => ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateArms.DROPBITS cb)
        (fun _ => ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateArms.BITS k) (fun b
          => ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateArms.DROPBITS k)
        (fun _ => ubsan_halts.ZlibSpec.zmodel.InflateState.aret (Some (0, base + b)))))))
      (fun lc => match lc with
                 | None => ubsan_halts.ZlibSpec.zmodel.InflateState.aret false
                 | Some (len, copy) =>
                     ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.gs (fun s
                       => s)) (fun s =>
                       if ubsan_halts.ZlibSpec.zmodel.InflateState.is_nlen s +
                         ubsan_halts.ZlibSpec.zmodel.InflateState.is_ndist s <?
                         ubsan_halts.ZlibSpec.zmodel.InflateState.is_have s + copy then bad
                       else ubsan_halts.ZlibSpec.zmodel.InflateState.abind
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.lens_repeat
                         copy len) (fun _ => ubsan_halts.ZlibSpec.zmodel.InflateState.aret true))
                 end) (wbr w b1) = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun true w'
    /\ clinv q0 t nb tot w'
         (UB.Spec.PngModel.Inflate.mkClSt (UB.Spec.PngModel.Inflate.cl_have cs + (base + ZBitsIn.br_bits_of k
           (ZBitsIn.br_dropbits cb b2)))
                    (UB.Spec.PngModel.Inflate.zfill (Z.to_nat (base + ZBitsIn.br_bits_of k (ZBitsIn.br_dropbits cb b2)))
                              (UB.Spec.PngModel.Inflate.cl_lens cs) (UB.Spec.PngModel.Inflate.cl_have cs) 0)
                    (ZBitsIn.br_dropbits k (ZBitsIn.br_dropbits cb b2))).
Proof.
  intros q0 t nb tot w cs b1 b2 cb k base bad HI Hc1 Hb1 Hcb Hk Hbase Hn Ht.
  pose proof HI as (Hc & Htv & Hnb & Htot & Hh & H316 & Hlr).
  pose proof (icore_b8 _ _ Hc1) as H81. rt_cbn_in H81.
  pose proof (icore_bld _ _ Hc) as (_ & _ & _ & Hhv & _ & _ & _). unfold put_cl in Hhv. rt_cbn_in Hhv.
  rewrite abind_assoc.
  destruct (needbits_sim (wbr w b1) b1 b2 (cb + k) Hb1 ltac:(lia) Hn) as (En & Hbn & Hge & Hinn & Hsumn).
  rewrite (abind_ARun _ _ _ _ _ En). cbv beta.
  rewrite abind_assoc.
  destruct (dropbits_sim _ b2 cb Hbn ltac:(lia)) as (Ed2 & Hbd).
  rewrite (abind_ARun _ _ _ _ _ Ed2). cbv beta.
  rewrite abind_assoc.
  rewrite (abind_ARun _ _ _ _ _ (bits_sim _ _ k Hbd ltac:(lia))). cbv beta.
  rewrite abind_assoc.
  destruct (dropbits_sim _ (ZBitsIn.br_dropbits cb b2) k Hbd ltac:(cbn [ZBitsIn.br_dropbits ZBitsIn.br_bits]; lia))
    as (Ed3 & Hbd3).
  rewrite (abind_ARun _ _ _ _ _ Ed3). cbv beta.
  rewrite abind_aret. cbv beta iota.
  rewrite abind_gs. cbv beta.
  rewrite !wbr_s, Hhv, Htot, Ht. cbv iota.
  pose proof (bits_of_nonneg k (ZBitsIn.br_dropbits cb b2) ltac:(lia)) as Hbk.
  pose proof (nb_b8 _ _ _ Hn H81) as H82.
  apply (cl_rep_fin q0 t nb tot w cs _ _ _ 0 0 HI).
  - eapply icore_req;
      [apply icore_br; [apply icore_br; [apply icore_br; [exact Hc1|]|]|] | reflexivity]; rt_cbn.
    + exact (brf_intro (wbr w b1) b1 b2 Hbn Hinn Hsumn H82).
    + exact (brf_drop _ b2 cb Hbd ltac:(lia) H82).
    + apply (brf_drop _ _ k Hbd3 ltac:(lia)). cbn [ZBitsIn.br_dropbits ZBitsIn.br_bits ZBitsIn.br_next]. lia.
  - reflexivity.
  - apply Z.ltb_ge in Ht. lia.
  - lia.
  - reflexivity.
  - lia.
Qed.

Lemma cl_body_sim : forall q0 t nb tot w cs cs',
  clinv q0 t nb tot w cs -> UB.Spec.PngModel.Inflate.cl_step t nb tot cs = UB.Spec.PngModel.Inflate.ClCont cs' ->
  exists w', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.codelens_body
    w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun true w' /\ clinv q0 t nb tot w' cs'.
Proof.
  intros q0 t nb tot w cs cs' HI Hs.
  pose proof HI as (Hc & Htv & Hnb & Htot & Hh & H316 & Hlr).
  pose proof (icore_brel _ _ Hc) as Hb. unfold put_cl in Hb. rt_cbn_in Hb.
  pose proof (icore_b8 _ _ Hc) as H8. unfold put_cl in H8. rt_cbn_in H8.
  pose proof (icore_bld _ _ Hc) as (_ & _ & _ & Hhv & Hll & Hlrel & _).
  unfold put_cl in Hhv, Hlrel. rt_cbn_in Hhv. rt_cbn_in Hlrel.
  unfold UB.Spec.PngModel.Inflate.cl_step in Hs. revert Hs.
  destruct (Z.leb_spec tot (UB.Spec.PngModel.Inflate.cl_have cs)) as [L|L]; [intros Hs; discriminate Hs|].
  destruct (UB.Spec.PngModel.Inflate.inf_fetch t nb (UB.Spec.PngModel.Inflate.cl_br cs)) as [h b1| |] eqn:Hf; [|intros
    Hs; discriminate Hs..].
  destruct (decode1_sim w (UB.Spec.PngModel.Inflate.cl_br cs) b1 (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) t nb KCodes h Hb Htv Hf)
    as (Ed & Hb1 & Hin1 & Hsum1 & (x & Hx & _ & Eh) & Hcb1).
  pose proof Htv as [Hroot Htv']. destruct (Htv' x Hx) as (Ef & Hrng & Hcbx & _).
  rewrite <- Eh in Ef, Hrng. rewrite Ef, (enc_bits _ Hrng) in Hcbx.
  pose proof Hrng as (Hop & Hbt & Hvr).
  pose proof (fetch_b8 _ _ _ _ _ Hf H8) as H81.
  assert (Fb1 : brf (UB.Spec.PngModel.Inflate.cl_br cs) b1) by exact (brf_intro w _ b1 Hb1 Hin1 Hsum1 H81).
  assert (Hc1 : icore (wbr w b1) (UB.Spec.PngModel.Inflate.qset_br (put_cl q0 cs) b1)) by (apply icore_br; [exact Hc |
    exact Fb1]).
  (* S5: the decode *)
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.codelens_body.
    rewrite abind_gs. cbv beta. rewrite Hnb.
  rewrite (abind_ARun _ _ _ _ _ Ed). cbv beta.
  rewrite (enc_val _ Hrng), (enc_bits _ Hrng).
  destruct (Base.c_val h <? 16) eqn:V.
  - (* a length 0..15 *)
    intros Hs. injection Hs as <-. cbv iota.
    destruct (dropbits_sim (wbr w b1) b1 (Base.c_bits h) Hb1 ltac:(lia)) as (Edr & Hb2).
    rewrite (abind_ARun _ _ _ _ _ Edr). cbv beta.
    rewrite abind_gs. cbv beta.
    rewrite abind_setlens. cbv beta.
    rewrite abind_us. cbv beta.
    rewrite aret_eq.
    eexists; split; [reflexivity|].
    apply Z.ltb_lt in V.
    unfold clinv. split; [|split; [|split; [|split; [|split; [|split]]]]].
    + eapply icore_req.
      * eapply (icore_have _ _ _ _ (UB.Spec.PngModel.Inflate.cl_have cs + 1)).
        -- eapply (icore_lens _ _ _ _ (Base.zset (UB.Spec.PngModel.Inflate.cl_lens cs) (UB.Spec.PngModel.Inflate.cl_have
          cs) (Base.c_val h))).
           ++ apply icore_br; [exact Hc1|]. rt_cbn.
              exact (brf_drop _ b1 (Base.c_bits h) Hb2 ltac:(lia) H81).
           ++ reflexivity.
           ++ rewrite arr_len_set. autorewrite with s5wbr. exact Hll.
           ++ autorewrite with s5wbr. rewrite Hhv, wrap16_id by lia.
              apply arr_rel_set; [exact Hlrel | rewrite Hll; unfold NLENS; lia].
        -- reflexivity.
        -- autorewrite with s5w s5i_lens s5wbr. rewrite Hhv. try apply wrap32_id. lia.
      * reflexivity.
    + autorewrite with s5w s5i_have s5i_lens s5wbr.
      rewrite (code_at_eq _ (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) by (autorewrite with s5i_have s5i_lens;
        reflexivity).
      exact Htv.
    + autorewrite with s5w s5i_have s5i_lens s5wbr. exact Hnb.
    + autorewrite with s5w s5i_have s5i_lens s5wbr. exact Htot.
    + cbn [UB.Spec.PngModel.Inflate.cl_have]. lia.
    + exact H316.
    + intros i Hi. cbn [UB.Spec.PngModel.Inflate.cl_have UB.Spec.PngModel.Inflate.cl_lens] in Hi |- *.
      destruct (Z.eq_dec i (UB.Spec.PngModel.Inflate.cl_have cs)) as [->|Hne].
      * rewrite Base.zset_same. lia.
      * rewrite Base.zset_other by exact Hne. apply Hlr. lia.
  - (* a repeat symbol *)
    cbv iota zeta.
    destruct (Base.c_val h =? 16) eqn:V16.
    + (* 16: repeat the previous length *)
      cbv iota.
      destruct (UB.Spec.PngModel.Inflate.inf_nb (Base.c_bits h + 2) b1) as [b2|b2] eqn:Hn; [|intros Hs; discriminate
        Hs].
      cbv iota.
      destruct (UB.Spec.PngModel.Inflate.cl_have cs =? 0) eqn:H0; [intros Hs; discriminate Hs|].
      cbv iota.
      destruct (tot <? UB.Spec.PngModel.Inflate.cl_have cs + (3 + ZBitsIn.br_bits_of 2 (ZBitsIn.br_dropbits (Base.c_bits
        h) b2))) eqn:Ht;
        [intros Hs; discriminate Hs|].
      intros Hs. injection Hs as <-.
      apply Z.eqb_neq in H0.
      pose proof (nb_b8 _ _ _ Hn H81) as H82.
      rewrite abind_assoc.
      destruct (needbits_sim (wbr w b1) b1 b2 (Base.c_bits h + 2) Hb1 ltac:(lia) Hn)
        as (En & Hbn & Hge & Hinn & Hsumn).
      rewrite (abind_ARun _ _ _ _ _ En). cbv beta.
      rewrite abind_assoc.
      destruct (dropbits_sim _ b2 (Base.c_bits h) Hbn ltac:(lia)) as (Ed2 & Hbd).
      rewrite (abind_ARun _ _ _ _ _ Ed2). cbv beta.
      rewrite abind_assoc, abind_gs. cbv beta zeta.
      rewrite !wbr_s, Hhv. rewrite (proj2 (Z.eqb_neq _ _) H0). cbv iota.
      rewrite abind_assoc.
      rewrite (abind_ARun _ _ _ _ _ (bits_sim _ _ 2 Hbd ltac:(lia))). cbv beta.
      rewrite abind_assoc.
      destruct (dropbits_sim _ (ZBitsIn.br_dropbits (Base.c_bits h) b2) 2 Hbd
                  ltac:(cbn [ZBitsIn.br_dropbits ZBitsIn.br_bits]; lia)) as (Ed3 & Hbd3).
      rewrite (abind_ARun _ _ _ _ _ Ed3). cbv beta.
      rewrite abind_aret. cbv beta iota.
      rewrite abind_gs. cbv beta.
      rewrite !wbr_s, Hhv, Htot, Ht. cbv iota.
      pose proof (bits_of_nonneg 2 (ZBitsIn.br_dropbits (Base.c_bits h) b2) ltac:(lia)) as Hbk.
      apply (cl_rep_fin q0 t nb tot w cs _ _ _ _ _ HI).
      * eapply icore_req;
          [apply icore_br; [apply icore_br; [apply icore_br; [exact Hc1|]|]|] | reflexivity]; rt_cbn.
        -- exact (brf_intro (wbr w b1) b1 b2 Hbn Hinn Hsumn H82).
        -- exact (brf_drop _ b2 (Base.c_bits h) Hbd ltac:(lia) H82).
        -- apply (brf_drop _ _ 2 Hbd3 ltac:(lia)). cbn [ZBitsIn.br_dropbits ZBitsIn.br_bits ZBitsIn.br_next]. lia.
      * reflexivity.
      * apply Z.ltb_ge in Ht. lia.
      * lia.
      * apply Hlrel. unfold NLENS. lia.
      * apply Hlr. lia.
    + destruct (Base.c_val h =? 17) eqn:V17.
      * (* 17: 3..10 zeros *)
        cbv iota.
        destruct (UB.Spec.PngModel.Inflate.inf_nb (Base.c_bits h + 3) b1) as [b2|b2] eqn:Hn; [|intros Hs; discriminate
          Hs].
        cbv iota.
        destruct (tot <? UB.Spec.PngModel.Inflate.cl_have cs + (3 + ZBitsIn.br_bits_of 3 (ZBitsIn.br_dropbits
          (Base.c_bits h) b2))) eqn:Ht;
          [intros Hs; discriminate Hs|].
        intros Hs. injection Hs as <-.
        exact (cl_rep_zero q0 t nb tot w cs b1 b2 (Base.c_bits h) 3 3 _ HI Hc1 Hb1 ltac:(lia) ltac:(lia)
                 ltac:(lia) Hn Ht).
      * (* 18: 11..138 zeros *)
        cbv iota.
        destruct (UB.Spec.PngModel.Inflate.inf_nb (Base.c_bits h + 7) b1) as [b2|b2] eqn:Hn; [|intros Hs; discriminate
          Hs].
        cbv iota.
        destruct (tot <? UB.Spec.PngModel.Inflate.cl_have cs + (11 + ZBitsIn.br_bits_of 7 (ZBitsIn.br_dropbits
          (Base.c_bits h) b2))) eqn:Ht;
          [intros Hs; discriminate Hs|].
        intros Hs. injection Hs as <-.
        exact (cl_rep_zero q0 t nb tot w cs b1 b2 (Base.c_bits h) 7 11 _ HI Hc1 Hb1 ltac:(lia) ltac:(lia)
                 ltac:(lia) Hn Ht).
Qed.

Lemma cl_step_done : forall t nb tot cs c, UB.Spec.PngModel.Inflate.cl_step t nb tot cs =
  UB.Spec.PngModel.Inflate.ClDone c ->
  c = cs /\ tot <= UB.Spec.PngModel.Inflate.cl_have cs.
Proof.
  intros t nb tot cs c. unfold UB.Spec.PngModel.Inflate.cl_step.
  destruct (Z.leb_spec tot (UB.Spec.PngModel.Inflate.cl_have cs)) as [L|L]; [intros H; injection H as <-; auto|].
  destruct (UB.Spec.PngModel.Inflate.inf_fetch t nb (UB.Spec.PngModel.Inflate.cl_br cs)) as [h b| |]; try discriminate.
  destruct (Base.c_val h <? 16); [discriminate|]. cbv zeta.
  destruct (UB.Spec.PngModel.Inflate.inf_nb _ b); [|discriminate].
  destruct (Base.c_val h =? 16); [destruct (UB.Spec.PngModel.Inflate.cl_have cs =? 0)|destruct (Base.c_val h =? 17)];
    cbv iota;
    try discriminate; destruct (Z.ltb _ _); discriminate.
Qed.

Lemma cl_step_cont_lt : forall t nb tot cs c, UB.Spec.PngModel.Inflate.cl_step t nb tot cs =
  UB.Spec.PngModel.Inflate.ClCont c -> UB.Spec.PngModel.Inflate.cl_have cs < tot.
Proof.
  intros t nb tot cs c. unfold UB.Spec.PngModel.Inflate.cl_step.
  destruct (Z.leb_spec tot (UB.Spec.PngModel.Inflate.cl_have cs)) as [L|L]; [discriminate | intros; lia].
Qed.

Lemma cl_while_sim : forall q0 t nb tot n k w cs cs',
  clinv q0 t nb tot w cs -> (n <= k)%nat ->
  UB.Spec.PngModel.Inflate.cl_loop n t nb tot cs = Some (UB.Spec.PngModel.Inflate.ClDone cs') ->
  exists w',
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.codelens_while k w =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt w' /\ clinv q0 t nb tot w' cs' /\ tot <=
    UB.Spec.PngModel.Inflate.cl_have cs'.
Proof.
  intros q0 t nb tot n. induction n as [|n IH]; intros k w cs cs' HI Hk Hl; [discriminate|].
  destruct k as [|k]; [lia|].
  pose proof HI as (Hc & _ & _ & Htot & _).
  pose proof (icore_bld _ _ Hc) as (_ & _ & _ & Hhv & _). unfold put_cl in Hhv. rt_cbn_in Hhv.
  rewrite UB.Spec.PngModel.Inflate.cl_loop_S in Hl. revert Hl.
  destruct (UB.Spec.PngModel.Inflate.cl_step t nb tot cs) as [c|c|c m|c|] eqn:Hs; intros Hl; try discriminate.
  - pose proof (cl_step_cont_lt _ _ _ _ _ Hs) as Lt.
    destruct (cl_body_sim q0 t nb tot w cs c HI Hs) as (w1 & E1 & HI1).
    destruct (IH k w1 c cs' HI1 ltac:(lia) Hl) as (w2 & E2 & HI2 & Hge).
    exists w2. split; [|split; assumption].
    rewrite codelens_while_S, Hhv, Htot, (proj2 (Z.ltb_lt _ _) Lt).
    rewrite (abind_ARun _ _ _ _ _ E1). cbv beta iota. exact E2.
  - injection Hl as <-. destruct (cl_step_done _ _ _ _ _ Hs) as [-> Ge].
    exists w. split; [|split; assumption].
    rewrite codelens_while_S, Hhv, Htot, (proj2 (Z.ltb_ge _ _) Ge). reflexivity.
Qed.

End RtBudS.
