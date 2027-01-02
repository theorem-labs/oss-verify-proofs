(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                           (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                           (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IArmLenExt — pair I10 (helper pci-len): the fallthrough arms LENEXT, DIST
    and DISTEXT, each entered from the one before with [icb] and the ranges [tent] gives
    (length extra <= 5 bits and length <= 258; distance extra <= 13 bits and
    1 <= offset <= 32768), ending in MATCH ([UB.BridgeW.Infl.IArmLit.arm_MATCH_ok]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateFastU.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLenDec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma us_eq : forall f w, ubsan_halts.ZlibSpec.zmodel.InflateState.us f w =
  ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (f
  (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w))).
Proof. reflexivity. Qed.

Lemma aux_eq : forall f w,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.aux
  ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref f w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt
  (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (f (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w))).
Proof. reflexivity. Qed.

Lemma set_mode_eq : forall m w, ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode m w =
  ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w
  (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) m)).
Proof. reflexivity. Qed.

Lemma abind_us : forall {B} f (g : unit -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) w,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.us f) g w = g tt
    (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (f (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w))).
Proof. reflexivity. Qed.

Lemma abind_aux : forall {B} f (g : unit -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) w,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.aux
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref f) g w = g tt (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w
    (f (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w))).
Proof. reflexivity. Qed.

Lemma icore_tab : forall w q, icore w q ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) =
    UB.Spec.PngModel.Inflate.t_lenbits (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q))
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) =
    UB.Spec.PngModel.Inflate.t_distbits (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q)).
Proof.
  intros w q H. revert H. icore_unf. cbv zeta. intros H. destr_all. split; assumption.
Qed.

Lemma bits_of_range : forall n b, 0 <= n -> 0 <= ZBitsIn.br_bits_of n b < 2 ^ n.
Proof. intros n b Hn. unfold ZBitsIn.br_bits_of. apply land_mask_range. exact Hn. Qed.

(* ------------------------------------------------------------------------- *)
(* DISTEXT                                                                   *)
(* ------------------------------------------------------------------------- *)

Lemma arm_DISTEXT_ok' : forall w q, icb w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_DISTEXT ->
  0 <= UB.Spec.PngModel.Inflate.u_length (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)) <= 258 ->
  0 <= UB.Spec.PngModel.Inflate.u_extra (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)) <= 13 -> 1 <=
    UB.Spec.PngModel.Inflate.u_offset (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)) ->
  UB.Spec.PngModel.Inflate.u_offset (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)) + 2 ^
    UB.Spec.PngModel.Inflate.u_extra (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)) <= 32769 ->
  step_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_DISTEXT
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref w) (UB.Spec.PngModel.Inflate.inf_DISTEXT q).
Proof.
  intros w q Hb Hmode HL HE HO1 HO2.
  pose proof Hb as [H Ht].
  pose proof (icore_cur w q H) as (EL & EO & EE & EB & _).
  assert (Hnh : forall Q, UB.Spec.PngModel.Inflate.q_mode Q = UB.Spec.PngModel.Inflate.M_DISTEXT ->
    UB.Spec.PngModel.Inflate.q_mode Q <> UB.Spec.PngModel.Inflate.M_HEAD)
    by (intros Q HQ; rewrite HQ; discriminate).
  unfold UB.Spec.PngModel.Inflate.inf_DISTEXT. cbv zeta.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_DISTEXT. cbn
    [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.gs].
  rewrite EE.
  destruct (Z.eqb_spec (UB.Spec.PngModel.Inflate.u_extra (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st
    q))) 0) as [E0|E0].
  - cbn [negb ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.aret
    ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode ubsan_halts.ZlibSpec.zmodel.InflateState.us].
    apply arm_MATCH_ok; [|reflexivity].
    apply inv_match; [| reflexivity | exact HL |].
    + apply B_mode; [exact Hb | | reflexivity].
      apply (icore_not_head _ _ H). apply Hnh. exact Hmode.
    + rt_cbn. rewrite E0 in HO2. cbn [Z.pow Z.pow_pos Pos.iter] in HO2. lia.
  - destruct (UB.Spec.PngModel.Inflate.inf_nb (UB.Spec.PngModel.Inflate.u_extra (UB.Spec.PngModel.Inflate.s_cur
    (UB.Spec.PngModel.Inflate.q_st q))) (UB.Spec.PngModel.Inflate.q_br q)) as [b1|b1] eqn:Enb.
    2: { apply step_ok_leave_ok. exact (icore_ret w q H). }
    set (E := UB.Spec.PngModel.Inflate.u_extra (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q))) in *.
    cbn [negb].
    destruct (needbits_sim w (UB.Spec.PngModel.Inflate.q_br q) b1 E (icb_brel _ _ Hb) ltac:(lia) Enb)
      as (E1 & Hb1 & HE1 & Hin1 & Hsum1).
    pose proof (nb_bnx _ _ _ Enb) as (Hbn1 & _).
    assert (Hc1 : icb (wbr w b1) (UB.Spec.PngModel.Inflate.qset_br q b1)) by (apply B_br; [exact Hb|exact Hb1|exact
      Hin1|exact Hsum1|lia]).
    rewrite abind_assoc. astep E1.
    rewrite abind_assoc. astep (bits_sim (wbr w b1) b1 E Hb1 ltac:(lia)).
    pose proof (bits_of_range E b1 ltac:(lia)) as Hv.
    set (v := ZBitsIn.br_bits_of E b1) in *.
    rewrite abind_assoc. rewrite abind_us; cbv beta.
    assert (Hc2 : icb (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s (wbr w b1)
      (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_offset (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s (wbr w b1))
      (wrap32 (ubsan_halts.ZlibSpec.zmodel.InflateState.is_offset (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s (wbr w
      b1)) + v))))
                      (UB.Spec.PngModel.Inflate.qset_st (UB.Spec.PngModel.Inflate.qset_br q b1)
                        (UB.Spec.PngModel.Inflate.set_offset (UB.Spec.PngModel.Inflate.q_st
                        (UB.Spec.PngModel.Inflate.qset_br q b1))
                                     (UB.Spec.PngModel.Inflate.u_offset (UB.Spec.PngModel.Inflate.s_cur
                                       (UB.Spec.PngModel.Inflate.q_st q)) + v)))).
    { apply B_offset; [exact Hc1|]. rewrite wbr_s, EO. try apply wrap32_id. lia. }
    match type of Hc2 with icb ?W ?Q => set (W2 := W) in *; set (Q2 := Q) in * end.
    destruct (dropbits_sim W2 b1 E (icb_brel _ _ Hc2) ltac:(lia)) as (E3 & Hb3).
    rewrite abind_assoc. astep E3.
    assert (Hc3 : icb (wbr W2 (ZBitsIn.br_dropbits E b1)) (UB.Spec.PngModel.Inflate.qset_br Q2 (ZBitsIn.br_dropbits E
      b1))).
    { apply B_br; [exact Hc2 | exact Hb3 | reflexivity | reflexivity |].
      rewrite drop_bnx. change (UB.Spec.PngModel.Inflate.q_br Q2) with b1. lia. }
    astep_back.
    pose proof (B_addback _ _ E Hc3) as Hc4.
    match type of Hc4 with icb ?W ?Q => set (W4 := W) in *; set (Q4 := Q) in * end.
    cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode
      ubsan_halts.ZlibSpec.zmodel.InflateState.us].
    apply arm_MATCH_ok; [|reflexivity].
    apply inv_match; [| reflexivity | |].
    + apply B_mode; [exact Hc4 | | reflexivity].
      apply (icore_not_head _ _ (proj1 Hc4)). apply Hnh. exact Hmode.
    + rt_cbn. exact HL.
    + rt_cbn. fold E. fold v. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* DIST                                                                      *)
(* ------------------------------------------------------------------------- *)

Definition dist_tail (here : Z) : ubsan_halts.ZlibSpec.zmodel.InflateState.AM unit :=
  if negb (Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op here) 64 =? 0) then
    ubsan_halts.ZlibSpec.zmodel.InflateArms.go_bad MSG_invalid_distance_code
  else ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.us (fun s =>
    ubsan_halts.ZlibSpec.zmodel.InflateState.iset_extra (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_offset s
    (ubsan_halts.ZlibSpec.zmodel.InflateState.code_val here)) (Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op
    here) 15)))
         (fun _ => ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode
           ubsan_halts.ZlibSpec.zmodel.InflateState.DISTEXT) (fun _ =>
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_DISTEXT
           ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref)).

Lemma arm_DIST_eq : forall w,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_DIST
  ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref w =
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.gs (fun s => s)) (fun s =>
    dseq (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode s) (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits
    s) KDists dist_tail) w.
Proof. reflexivity. Qed.

Lemma tent_dist : forall h, code_rng h -> tent KDists (Base.code_enc h) -> tsub KDists (Base.c_op h) = false ->
  Z.land (Base.c_op h) 64 = 0 ->
  0 <= Z.land (Base.c_op h) 15 <= 13 /\ 1 <= Base.c_val h /\ Base.c_val h + 2 ^ Z.land (Base.c_op h) 15 <= 32769.
Proof.
  intros h Hr Ht Hs H64. unfold tent in Ht. cbv zeta iota beta in Ht.
  rewrite (enc_op _ Hr), (enc_val _ Hr) in Ht.
  destruct Ht as (_ & H16 & H0).
  unfold tsub in Hs. apply Z.eqb_neq in Hs.
  destruct (Z.eq_dec (Z.land (Base.c_op h) 16) 0) as [E|E].
  - exfalso. apply Hs. apply H0; assumption.
  - destruct (H16 E) as (A & B & C). split; [|split; assumption].
    split; [apply Z.land_nonneg; lia | exact A].
Qed.

Lemma arm_DIST_ok' : forall w q, icb w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_DIST ->
  0 <= UB.Spec.PngModel.Inflate.u_length (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)) <= 258 ->
  step_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_DIST
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref w) (UB.Spec.PngModel.Inflate.inf_DIST q).
Proof.
  intros w q Hb Hmode HL.
  pose proof Hb as [H Ht].
  pose proof (icore_tab w q H) as (_ & Hdb).
  rewrite arm_DIST_eq. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.gs].
  unfold UB.Spec.PngModel.Inflate.inf_DIST. cbv zeta.
  destruct (UB.Spec.PngModel.Inflate.inf_decode UB.Spec.PngModel.Inflate.sub_dist (UB.Spec.PngModel.Inflate.tbl_of
    (UB.Spec.PngModel.Inflate.q_st q) (UB.Spec.PngModel.Inflate.t_distcode (UB.Spec.PngModel.Inflate.s_tab
    (UB.Spec.PngModel.Inflate.q_st q))))
              (UB.Spec.PngModel.Inflate.t_distbits (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q)))
                (UB.Spec.PngModel.Inflate.q_br q)) as [h b' nb|b'|] eqn:Ed.
  3: { exact I. }
  2: { apply step_ok_leave_ok. exact (icore_ret w q H). }
  rewrite <- Hdb in Ed.
  destruct (dseq_sim KDists (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w))
              (UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.q_st q) (UB.Spec.PngModel.Inflate.t_distcode
                (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q)))) dist_tail w q h b' nb
              Hb (proj2 Ht) Ed)
    as (W1 & E1 & Hc1 & Hr & Hte & Hts).
  rewrite E1. unfold dist_tail.
  rewrite (enc_op _ Hr), (enc_val _ Hr).
  destruct (Z.eqb_spec (Z.land (Base.c_op h) 64) 0) as [E64|E64].
  2: { apply step_ok_bad. reflexivity. }
  cbn [negb].
  rewrite abind_us; cbv beta.
  pose proof (B_offext _ _ (Base.c_val h) (Base.c_val h) (Z.land (Base.c_op h) 15) (Z.land (Base.c_op h) 15)
                Hc1 eq_refl eq_refl) as Hc2.
  match type of Hc2 with icb ?W ?Q => set (W2 := W) in *; set (Q2 := Q) in * end.
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode
    ubsan_halts.ZlibSpec.zmodel.InflateState.us].
  destruct (tent_dist h Hr Hte Hts E64) as (HE & HO1 & HO2).
  apply arm_DISTEXT_ok'; [| reflexivity | | | |].
  - apply B_mode; [exact Hc2 | | reflexivity].
    apply (icore_not_head _ _ (proj1 Hc2)). change (UB.Spec.PngModel.Inflate.q_mode q <>
      UB.Spec.PngModel.Inflate.M_HEAD). rewrite Hmode. discriminate.
  - rt_cbn. exact HL.
  - rt_cbn. exact HE.
  - rt_cbn. exact HO1.
  - rt_cbn. exact HO2.
Qed.

(* ------------------------------------------------------------------------- *)
(* LENEXT                                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma arm_LENEXT_ok' : forall w q, icb w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LENEXT ->
  0 <= UB.Spec.PngModel.Inflate.u_extra (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)) <= 5 -> 0 <=
    UB.Spec.PngModel.Inflate.u_length (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)) ->
  UB.Spec.PngModel.Inflate.u_length (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)) + 2 ^
    UB.Spec.PngModel.Inflate.u_extra (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)) <= 259 ->
  step_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_LENEXT
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref w) (UB.Spec.PngModel.Inflate.inf_LENEXT q).
Proof.
  intros w q Hb Hmode HE HL0 HL1.
  pose proof Hb as [H Ht].
  pose proof (icore_cur w q H) as (EL & EO & EE & EB & _).
  assert (Hnh : UB.Spec.PngModel.Inflate.q_mode q <> UB.Spec.PngModel.Inflate.M_HEAD) by (rewrite Hmode; discriminate).
  unfold UB.Spec.PngModel.Inflate.inf_LENEXT. cbv zeta.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_LENEXT. cbn
    [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.gs].
  rewrite EE.
  destruct (Z.eqb_spec (UB.Spec.PngModel.Inflate.u_extra (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st
    q))) 0) as [E0|E0].
  - cbn [negb ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.aret].
    rewrite abind_aux; cbv beta.
    cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode
      ubsan_halts.ZlibSpec.zmodel.InflateState.us].
    pose proof (B_was _ _ (ubsan_halts.ZlibSpec.zmodel.InflateState.is_length
      (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) (UB.Spec.PngModel.Inflate.u_length
      (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q))) Hb EL) as Hc1.
    apply arm_DIST_ok'; [| reflexivity |].
    + apply B_mode; [exact Hc1 | | reflexivity].
      apply (icore_not_head _ _ (proj1 Hc1)). exact Hnh.
    + rt_cbn. rewrite E0 in HL1. cbn [Z.pow Z.pow_pos Pos.iter] in HL1. lia.
  - destruct (UB.Spec.PngModel.Inflate.inf_nb (UB.Spec.PngModel.Inflate.u_extra (UB.Spec.PngModel.Inflate.s_cur
    (UB.Spec.PngModel.Inflate.q_st q))) (UB.Spec.PngModel.Inflate.q_br q)) as [b1|b1] eqn:Enb.
    2: { apply step_ok_leave_ok. exact (icore_ret w q H). }
    set (E := UB.Spec.PngModel.Inflate.u_extra (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q))) in *.
    cbn [negb].
    destruct (needbits_sim w (UB.Spec.PngModel.Inflate.q_br q) b1 E (icb_brel _ _ Hb) ltac:(lia) Enb)
      as (E1 & Hb1 & HE1 & Hin1 & Hsum1).
    pose proof (nb_bnx _ _ _ Enb) as (Hbn1 & _).
    assert (Hc1 : icb (wbr w b1) (UB.Spec.PngModel.Inflate.qset_br q b1)) by (apply B_br; [exact Hb|exact Hb1|exact
      Hin1|exact Hsum1|lia]).
    rewrite abind_assoc. astep E1.
    rewrite abind_assoc. astep (bits_sim (wbr w b1) b1 E Hb1 ltac:(lia)).
    pose proof (bits_of_range E b1 ltac:(lia)) as Hv.
    set (v := ZBitsIn.br_bits_of E b1) in *.
    rewrite abind_assoc. rewrite abind_us; cbv beta.
    assert (Hc2 : icb (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s (wbr w b1)
      (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s (wbr w b1))
      (wrap32 (ubsan_halts.ZlibSpec.zmodel.InflateState.is_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s (wbr w
      b1)) + v))))
                      (UB.Spec.PngModel.Inflate.qset_st (UB.Spec.PngModel.Inflate.qset_br q b1)
                        (UB.Spec.PngModel.Inflate.set_length (UB.Spec.PngModel.Inflate.q_st
                        (UB.Spec.PngModel.Inflate.qset_br q b1))
                                     (UB.Spec.PngModel.Inflate.u_length (UB.Spec.PngModel.Inflate.s_cur
                                       (UB.Spec.PngModel.Inflate.q_st q)) + v)))).
    { apply B_length; [exact Hc1|]. rewrite wbr_s, EL. try apply wrap32_id. lia. }
    match type of Hc2 with icb ?W ?Q => set (W2 := W) in *; set (Q2 := Q) in * end.
    destruct (dropbits_sim W2 b1 E (icb_brel _ _ Hc2) ltac:(lia)) as (E3 & Hb3).
    rewrite abind_assoc. astep E3.
    assert (Hc3 : icb (wbr W2 (ZBitsIn.br_dropbits E b1)) (UB.Spec.PngModel.Inflate.qset_br Q2 (ZBitsIn.br_dropbits E
      b1))).
    { apply B_br; [exact Hc2 | exact Hb3 | reflexivity | reflexivity |].
      rewrite drop_bnx. change (UB.Spec.PngModel.Inflate.q_br Q2) with b1. lia. }
    astep_back.
    pose proof (B_addback _ _ E Hc3) as Hc4.
    match type of Hc4 with icb ?W ?Q => set (W4 := W) in *; set (Q4 := Q) in * end.
    rewrite abind_aux; cbv beta.
    assert (Hc5 : icb (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s W4
      (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_was (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s W4)
      (ubsan_halts.ZlibSpec.zmodel.InflateState.is_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s W4))))
                      (UB.Spec.PngModel.Inflate.qset_st Q4 (UB.Spec.PngModel.Inflate.set_was
                        (UB.Spec.PngModel.Inflate.q_st Q4) (UB.Spec.PngModel.Inflate.u_length
                        (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st Q4)))))).
    { apply B_was; [exact Hc4|]. exact (proj1 (icore_cur _ _ (proj1 Hc4))). }
    cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode
      ubsan_halts.ZlibSpec.zmodel.InflateState.us].
    apply arm_DIST_ok'; [| reflexivity |].
    + apply B_mode; [exact Hc5 | | reflexivity].
      apply (icore_not_head _ _ (proj1 Hc5)). exact Hnh.
    + rt_cbn. fold E. fold v. lia.
Qed.

End RtBudS.
