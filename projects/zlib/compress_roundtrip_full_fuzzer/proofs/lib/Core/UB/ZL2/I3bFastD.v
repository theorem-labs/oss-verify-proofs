(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(** * ZL2.I3bFastD — one fast trip, S5 vs RT, with the distance it uses (pc-inflate,           ;        I3b
      link 2). NEW.

    BridgeW/Infl/IFastTrip with one more conjunct, right after each trip equation: the zmodel's [f_dist] after a fast
    trip is the distance RT's body decodes (ZL2/I3bRtW's [if_body_d] / [if_dolen_d] / [if_dodist_d]) when the trip
    is a match, and is unchanged otherwise (a literal, an end of block). The proofs are IFastTrip's, level for level,
    with the RT-side cut ([dd_lvl] / [dl_lvl] / [dl_dist], equal by computation to I3bRtW's) unfolded beside RT's
    own ([rd_lvl] / [rl_lvl] / [rl_dist]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IFastKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IFastTrip.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bRtW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bS1W.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bLoopW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.Z5Fast.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** ** RT's distance cut, level by level *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition dd_lvl (k : nat) (c : UB.Spec.PngModel.InflateFast.IfCtx) (s1 : UB.Spec.PngModel.InflateFast.IfSt) (h :
  Base.Code) : option Z :=
  if negb (Z.eqb (Z.land (Base.c_op h) 16) 0)
  then Some (Base.c_val h + UB.Spec.PngModel.InflateFast.if_low (Z.land (Base.c_op h) 15) (rd_load2 c (Z.land (Base.c_op
    h) 15) s1))
  else if Z.eqb (Z.land (Base.c_op h) 64) 0
  then UB.ZL2.I3bRtW.if_dodist_d k c s1 (UB.Spec.PngModel.InflateFast.f_dcode c (Base.c_val h +
    UB.Spec.PngModel.InflateFast.if_low (Base.c_op h) s1))
  else None.

Lemma fd_S : forall k c s h, UB.ZL2.I3bRtW.if_dodist_d (S k) c s h = dd_lvl k c (UB.Spec.PngModel.InflateFast.if_drop
  (Base.c_bits h) s) h.
Proof. reflexivity. Qed.

Definition dl_dist (c : UB.Spec.PngModel.InflateFast.IfCtx) (s2 : UB.Spec.PngModel.InflateFast.IfSt) : option Z :=
  let s3 := UB.Spec.PngModel.InflateFast.if_refill15 c s2 in
  UB.ZL2.I3bRtW.if_dodist_d UB.Spec.PngModel.InflateFast.tbl_fuel c s3 (UB.Spec.PngModel.InflateFast.f_dcode c (Z.land
    (UB.Spec.PngModel.InflateFast.f_hold s3) (UB.Spec.PngModel.InflateFast.f_dmask c))).

Definition dl_lvl (k : nat) (c : UB.Spec.PngModel.InflateFast.IfCtx) (s1 : UB.Spec.PngModel.InflateFast.IfSt) (h :
  Base.Code) : option Z :=
  if Z.eqb (Base.c_op h) 0 then None
  else if negb (Z.eqb (Z.land (Base.c_op h) 16) 0) then dl_dist c (snd (rl_ext c h s1))
  else if Z.eqb (Z.land (Base.c_op h) 64) 0
  then UB.ZL2.I3bRtW.if_dolen_d k c s1 (UB.Spec.PngModel.InflateFast.f_lcode c (Base.c_val h +
    UB.Spec.PngModel.InflateFast.if_low (Base.c_op h) s1))
  else None.

Lemma fl_S : forall k c s h, UB.ZL2.I3bRtW.if_dolen_d (S k) c s h = dl_lvl k c (UB.Spec.PngModel.InflateFast.if_drop
  (Base.c_bits h) s) h.
Proof.
  intros k c s h. cbn [UB.ZL2.I3bRtW.if_dolen_d]. unfold dl_lvl, dl_dist, rl_ext. cbv beta zeta.
  destruct (Z.eqb (Base.c_op h) 0); [reflexivity|].
  destruct (negb (Z.eqb (Z.land (Base.c_op h) 16) 0)); [|reflexivity].
  destruct (Z.eqb (Z.land (Base.c_op h) 15) 0); reflexivity.
Qed.

Lemma fbody_d_eq : forall c s, UB.ZL2.I3bRtW.if_body_d c s
  = UB.ZL2.I3bRtW.if_dolen_d UB.Spec.PngModel.InflateFast.tbl_fuel c (UB.Spec.PngModel.InflateFast.if_refill15 c s)
      (UB.Spec.PngModel.InflateFast.f_lcode c (Z.land (UB.Spec.PngModel.InflateFast.f_hold
        (UB.Spec.PngModel.InflateFast.if_refill15 c s)) (UB.Spec.PngModel.InflateFast.f_lmask c))).
Proof. reflexivity. Qed.

Section TripD.
Variables (x : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffx) (c : UB.Spec.PngModel.InflateFast.IfCtx) (sS :
  ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (N : Z).
Hypothesis X : xrel x c sS N.

Lemma ft_dist_tailD : forall len f s D,
  frel N f s -> rng s -> ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f = D ->
    ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f = len -> 1 <= D <= 32768 -> 0 <= len <= 258 ->
  UB.Spec.PngModel.InflateFast.f_out s + 258 <= N ->
  match rd_tail c len s D with
  | UB.Spec.PngModel.InflateFast.BodyOk s' => exists f', sd_tail x f = ubsan_halts.ZlibSpec.zmodel.InflateFast.FCont f'
    /\ ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f' = D /\ frel N f' s' /\ rng s'
                     /\ Q s' = Q s /\ UB.Spec.PngModel.InflateFast.f_out s' = UB.Spec.PngModel.InflateFast.f_out s + len
  | _ => True
  end.
Proof.
  intros len f s D F R HD HL HDr HLr Hout.
  pose proof (rg_out _ R) as Ro. pose proof (xr_Nlt _ _ _ _ X) as HN.
  unfold rd_tail, sd_tail. cbv zeta.
  rewrite (xr_fbeg _ _ _ _ X), (xr_beg _ _ _ _ X), (fr_out _ _ _ F), HD, !Z.sub_0_r.
  rewrite ?(wrap32_id (UB.Spec.PngModel.InflateFast.f_out s)) by lia.   (* P4: the P1 RT side has no u32 on od (as
    IFastTrip) *)
  destruct (Z.ltb_spec (UB.Spec.PngModel.InflateFast.f_out s) D) as [Hw|Hw].
  - unfold rd_win. cbv zeta. rewrite (xr_whave _ _ _ _ X), (xr_sane _ _ _ _ X).
    rewrite (Base.u32_id (D - UB.Spec.PngModel.InflateFast.f_out s)) by lia.
    replace (0 <? D - UB.Spec.PngModel.InflateFast.f_out s) with true by (symmetry; apply Z.ltb_lt; lia).
    exact I.
  - destruct (Z_lt_le_dec len 3) as [Hl3|Hl3].
    + rewrite fk_copydirect_none by lia. exact I.
    + rewrite fk_copydirect_ok by lia. cbv beta iota.
      eexists. split; [reflexivity|].
      split; [rewrite UB.ZL2.I3bS1W.fdist_copy_tail, UB.ZL2.I3bS1W.fdist_copy_do3; exact HD|].
      rewrite fk_copy_s5 by (cbn [ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len
        ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_from]; lia).
      change (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_from f ?v))
        with (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f). rewrite HL.
      destruct (fk_cpn x c (Z.to_nat len) N (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_from f
        (ubsan_halts.ZlibSpec.zmodel.InflateFast.FOut (UB.Spec.PngModel.InflateFast.f_out s - D))) s
                  (UB.Spec.PngModel.InflateFast.f_out s - D) (fk_set_from N f s _ F) eq_refl ltac:(lia) ltac:(lia))
        as [Fc _].
      pose proof (UB.Spec.PngModel.InflateFast.if_copyn_out (Z.to_nat len) c s (UB.Spec.PngModel.InflateFast.SrcOut
        (UB.Spec.PngModel.InflateFast.f_out s - D))) as Co.
      pose proof (UB.Spec.PngModel.InflateFast.if_copyn_in (Z.to_nat len) c s (UB.Spec.PngModel.InflateFast.SrcOut
        (UB.Spec.PngModel.InflateFast.f_out s - D))) as Ci.
      destruct (UB.Spec.PngModel.InflateFast.if_copyn_bits (Z.to_nat len) c s (UB.Spec.PngModel.InflateFast.SrcOut
        (UB.Spec.PngModel.InflateFast.f_out s - D))) as [Cb Ch].
      destruct R as [Rb Rh Ri _].
      conjs.
      * apply fk_set_len. exact Fc.
      * constructor; [rewrite Cb; exact Rb | rewrite Cb, Ch; exact Rh | rewrite Ci; exact Ri | lia].
      * unfold Q. rewrite Ci, Cb. reflexivity.
      * lia.
Qed.

Lemma ft_dist_baseD : forall len f s h,
  frel N f s -> rng s -> ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f = len -> 0 <= len <= 258 ->
    UB.Spec.PngModel.InflateFast.f_out s + 258 <= N ->
  dent h -> Z.land (Base.c_op h) 16 <> 0 ->
  match rd_base c len s h with
  | UB.Spec.PngModel.InflateFast.BodyOk s' => exists f', sd_base x (Base.code_enc h) f =
    ubsan_halts.ZlibSpec.zmodel.InflateFast.FCont f'
                     /\ ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f' = Base.c_val h +
                       UB.Spec.PngModel.InflateFast.if_low (Z.land (Base.c_op h) 15)
                                                       (rd_load2 c (Z.land (Base.c_op h) 15) s)
                     /\ frel N f' s' /\ rng s'
                     /\ Q s' = Q s + Z.land (Base.c_op h) 15 /\ UB.Spec.PngModel.InflateFast.f_out s' =
                       UB.Spec.PngModel.InflateFast.f_out s + len
  | _ => True end.
Proof.
  intros len f s h F R HL HLr Hout Hd H16.
  destruct Hd as (Hr & Hop0 & Hbase & _). destruct (Hbase H16) as (He13 & Hv1 & Hv2).
  pose proof Hr as (Hro & Hrb & Hrv).
  assert (He0 : 0 <= Z.land (Base.c_op h) 15) by (apply Z.land_nonneg; lia).
  unfold rd_base, sd_base. cbv zeta.
  rewrite (fk_code_val h Hr), (fk_code_op h Hr).
  set (e := Z.land (Base.c_op h) 15) in *.
  destruct (ft_load2 x c sS N X e (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_dist f (Base.c_val h)) s (fk_set_dist N
    f s _ F) R ltac:(lia))
    as (F2 & R2 & B2 & Q2 & O2 & D2 & L2).
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len
    ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_dist] in D2, L2.
  remember (rd_load2 c e s) as s2 eqn:Es2.
  remember (sd_load2 x e (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_dist f (Base.c_val h))) as f2 eqn:Ef2.
  rewrite D2, (fr_hold _ _ _ F2), fk_zmask by lia. rewrite fk_low_wrap32 by lia.
  unfold UB.Spec.PngModel.InflateFast.if_low.
  pose proof (fk_low_range (UB.Spec.PngModel.InflateFast.f_hold s2) e ltac:(lia)) as Hlow.
  rewrite ?(wrap32_id (Base.c_val h + Z.land (UB.Spec.PngModel.InflateFast.f_hold s2) (Z.shiftl 1 e - 1))) by lia.
  destruct (fk_drop_rng e s2 R2 ltac:(lia)) as (R3 & B3 & Q3).
  pose proof (ft_dist_tailD len (ubsan_halts.ZlibSpec.zmodel.InflateFast.fdrop
    (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_dist f2 (Base.c_val h + Z.land (UB.Spec.PngModel.InflateFast.f_hold
    s2) (Z.shiftl 1 e - 1))) e)
                (UB.Spec.PngModel.InflateFast.if_drop e s2) (Base.c_val h + Z.land (UB.Spec.PngModel.InflateFast.f_hold
                  s2) (Z.shiftl 1 e - 1))
                (fk_drop N _ _ e (fk_set_dist N f2 s2 _ F2)) R3 eq_refl ltac:(cbn; lia)
                ltac:(lia) HLr ltac:(cbn [UB.Spec.PngModel.InflateFast.if_drop UB.Spec.PngModel.InflateFast.f_out];
                  lia)) as T.
  destruct (rd_tail c len (UB.Spec.PngModel.InflateFast.if_drop e s2) _) as [s'|s'|s' m|]; try exact I.
  destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'). exists f'.
  conjs; try first [exact Hf' | exact Df' | exact F' | exact R' | lia].
  cbn [UB.Spec.PngModel.InflateFast.if_drop UB.Spec.PngModel.InflateFast.f_out] in O'. lia.
Qed.

Lemma ft_dist_leafD : forall k k' len f s h, frel N f s -> rng s -> ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f =
  len -> 0 <= len <= 258 ->
  UB.Spec.PngModel.InflateFast.f_out s + 258 <= N -> dent h -> tsub KDists (Base.c_op h) = false -> Base.c_bits h <=
    UB.Spec.PngModel.InflateFast.f_bits s ->
  match UB.Spec.PngModel.InflateFast.if_dodist (S k) c len s h with
  | UB.Spec.PngModel.InflateFast.BodyOk s' => exists f', InflateFastU.dodist (S k') x sS (Base.code_enc h) f =
    ubsan_halts.ZlibSpec.zmodel.InflateFast.FCont f'
       /\ UB.ZL2.I3bRtW.if_dodist_d (S k) c s h = Some (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f') /\ frel N f'
         s'
       /\ rng s' /\ Q s + Base.c_bits h <= Q s' <= Q s + Base.c_bits h + 13 /\ UB.Spec.PngModel.InflateFast.f_out s' =
         UB.Spec.PngModel.InflateFast.f_out s + len
  | _ => True end.
Proof.
  intros k k' len f s h F R HL HLr Hout Hd Hts Hcb.
  pose proof Hd as (Hr & Hop0 & Hbase & Hch). pose proof Hr as (Hro & Hrb & Hrv).
  rewrite fk_rd_S, fk_sd_S, fd_S, (fk_code_bits h Hr).
  pose proof (fk_drop N f s (Base.c_bits h) F) as F1.
  destruct (fk_drop_rng (Base.c_bits h) s R ltac:(lia)) as (R1 & B1 & Q1).
  remember (UB.Spec.PngModel.InflateFast.if_drop (Base.c_bits h) s) as s1 eqn:Es1.
  remember (ubsan_halts.ZlibSpec.zmodel.InflateFast.fdrop f (Base.c_bits h)) as f1 eqn:Ef1.
  unfold rd_lvl, sd_lvl, dd_lvl. rewrite (fk_code_op h Hr).
  destruct (Z.eqb_spec (Z.land (Base.c_op h) 16) 0) as [E16|E16]; cbn [negb].
  - destruct (Z.eqb_spec (Z.land (Base.c_op h) 64) 0) as [E64|E64].
    + exfalso. specialize (Hch E16 E64). unfold tsub in Hts. rewrite Hch in Hts. discriminate.
    + exact I.
  - destruct (Hbase E16) as (He13 & _ & _).
    assert (He0 : 0 <= Z.land (Base.c_op h) 15) by (apply Z.land_nonneg; lia).
    pose proof (ft_dist_baseD len f1 s1 h F1 R1 ltac:(rewrite Ef1; exact HL) HLr
                  ltac:(rewrite Es1; exact Hout) Hd E16) as T.
    destruct (rd_base c len s1 h) as [s'|s'|s' m|]; try exact I.
    destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'). exists f'.
    conjs; try first [exact Hf' | exact F' | exact R' | lia].
    + rewrite Df'. reflexivity.
    + rewrite O', Es1. reflexivity.
Qed.

Lemma ft_dist_rootD : forall len f s i, frel N f s -> rng s -> ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f = len ->
  0 <= len <= 258 ->
  UB.Spec.PngModel.InflateFast.f_out s + 258 <= N -> 15 <= UB.Spec.PngModel.InflateFast.f_bits s -> 0 <= i < 2 ^
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits sS ->
  match UB.Spec.PngModel.InflateFast.if_dodist UB.Spec.PngModel.InflateFast.tbl_fuel c len s
    (UB.Spec.PngModel.InflateFast.f_dcode c i) with
  | UB.Spec.PngModel.InflateFast.BodyOk s' => exists f', InflateFastU.dodist 4 x sS (Base.code_enc
    (UB.Spec.PngModel.InflateFast.f_dcode c i)) f = ubsan_halts.ZlibSpec.zmodel.InflateFast.FCont f'
       /\ UB.ZL2.I3bRtW.if_dodist_d UB.Spec.PngModel.InflateFast.tbl_fuel c s (UB.Spec.PngModel.InflateFast.f_dcode c i)
         = Some (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f')
       /\ frel N f' s' /\ rng s' /\ Q s <= Q s' <= Q s + 28 /\ UB.Spec.PngModel.InflateFast.f_out s' =
         UB.Spec.PngModel.InflateFast.f_out s + len
  | _ => True end.
Proof.
  intros len f s i F R HL HLr Hout H15 Hi.
  pose proof (proj1 (xr_dview _ _ _ _ X)) as Hroot.
  destruct (fk_view_at _ _ _ _ i (xr_dview _ _ _ _ X) (xr_dx _ _ _ _ X) Hi) as (Heq & Hk & Hb & Hsub).
  cbn [kent] in Hk.
  set (h := UB.Spec.PngModel.InflateFast.f_dcode c i) in *.
  pose proof (proj1 Hk) as Hr. pose proof Hr as (Hro & Hrb & Hrv).
  unfold UB.Spec.PngModel.InflateFast.tbl_fuel.
  destruct (tsub KDists (Base.c_op h)) eqn:Ets.
  - destruct (Hsub eq_refl) as (Hb2 & Ho1 & Ho2 & Hy).
    rewrite fk_rd_S, fk_sd_S, fd_S, (fk_code_bits h Hr).
    pose proof (fk_drop N f s (Base.c_bits h) F) as F1.
    destruct (fk_drop_rng (Base.c_bits h) s R ltac:(lia)) as (R1 & B1 & Q1).
    remember (UB.Spec.PngModel.InflateFast.if_drop (Base.c_bits h) s) as s1 eqn:Es1.
    remember (ubsan_halts.ZlibSpec.zmodel.InflateFast.fdrop f (Base.c_bits h)) as f1 eqn:Ef1.
    unfold rd_lvl, sd_lvl, dd_lvl. rewrite (fk_code_op h Hr), (fk_code_val h Hr).
    unfold tsub in Ets. apply Z.eqb_eq in Ets. destruct (fk_l240 _ Ets) as (H16 & _ & H64).
    rewrite H16, H64. cbn [negb Z.eqb].
    rewrite (fr_hold _ _ _ F1), fk_zmask by lia. unfold UB.Spec.PngModel.InflateFast.if_low.
    pose proof (fk_low_range (UB.Spec.PngModel.InflateFast.f_hold s1) (Base.c_op h) ltac:(lia)) as Hyr.
    set (y := Z.land (UB.Spec.PngModel.InflateFast.f_hold s1) (Z.shiftl 1 (Base.c_op h) - 1)) in *.
    destruct (Hy y Hyr) as (Heq2 & Hk2 & Hb3 & Hts2). cbn [kent] in Hk2.
    pose proof (proj1 Hk2) as (Hro2 & Hrb2 & Hrv2).
    rewrite Heq2.
    pose proof (ft_dist_leafD 14 2 len f1 s1 (UB.Spec.PngModel.InflateFast.f_dcode c (Base.c_val h + y)) F1 R1
                  ltac:(rewrite Ef1; exact HL) HLr ltac:(rewrite Es1; exact Hout) Hk2 Hts2 ltac:(lia)) as T.
    destruct (UB.Spec.PngModel.InflateFast.if_dodist 15 c len s1 _) as [s'|s'|s' m|]; try exact I.
    destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'). exists f'.
    conjs; try first [exact Hf' | exact Df' | exact F' | exact R' | lia].
    rewrite O', Es1. reflexivity.
  - pose proof (ft_dist_leafD 15 3 len f s h F R HL HLr Hout Hk Ets ltac:(lia)) as T.
    destruct (UB.Spec.PngModel.InflateFast.if_dodist 16 c len s h) as [s'|s'|s' m|]; try exact I.
    destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'). exists f'.
    conjs; try first [exact Hf' | exact Df' | exact F' | exact R' | lia].
Qed.

Lemma ft_len_distD : forall len f s, frel N f s -> rng s -> ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f = len -> 0
  <= len <= 258 ->
  UB.Spec.PngModel.InflateFast.f_out s + 258 <= N ->
  match rl_dist c len s with
  | UB.Spec.PngModel.InflateFast.BodyOk s' => exists f', sl_dist x sS f = ubsan_halts.ZlibSpec.zmodel.InflateFast.FCont
    f' /\ dl_dist c s = Some (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f')
       /\ frel N f' s' /\ rng s' /\ Q s <= Q s' <= Q s + 28 /\ UB.Spec.PngModel.InflateFast.f_out s' =
         UB.Spec.PngModel.InflateFast.f_out s + len
  | UB.Spec.PngModel.InflateFast.BodyEob _ => False
  | _ => True end.
Proof.
  intros len f s F R HL HLr Hout.
  unfold rl_dist, sl_dist, dl_dist. cbv zeta.
  destruct (ft_refill x c sS N X f s F R) as (F3 & R3 & B3 & Q3 & O3 & L3).
  remember (UB.Spec.PngModel.InflateFast.if_refill15 c s) as s3 eqn:Es3. remember
    (ubsan_halts.ZlibSpec.zmodel.InflateFast.fpull2_if x f) as f3 eqn:Ef3.
  rewrite (fr_hold _ _ _ F3), (xr_dmask _ _ _ _ X), (xr_fdmask _ _ _ _ X).
  pose proof (proj1 (xr_dview _ _ _ _ X)) as Hroot.
  set (i := Z.land (UB.Spec.PngModel.InflateFast.f_hold s3) (Z.shiftl 1
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits sS) - 1)) in *.
  assert (Hi : 0 <= i < 2 ^ ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits sS) by (apply fk_low_range; lia).
  destruct (fk_view_at _ _ _ _ i (xr_dview _ _ _ _ X) (xr_dx _ _ _ _ X) Hi) as (Heq & _ & _ & _).
  rewrite Heq.
  pose proof (ft_dist_rootD len f3 s3 i F3 R3 ltac:(rewrite L3; exact HL) HLr
                ltac:(rewrite O3; exact Hout) B3 Hi) as T.
  pose proof (fk_dodist_not_eob UB.Spec.PngModel.InflateFast.tbl_fuel c len s3 (UB.Spec.PngModel.InflateFast.f_dcode c
    i)) as NE.
  destruct (UB.Spec.PngModel.InflateFast.if_dodist UB.Spec.PngModel.InflateFast.tbl_fuel c len s3
    (UB.Spec.PngModel.InflateFast.f_dcode c i)) as [s'|s'|s' m|]; try exact I.
  - destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'). exists f'.
    conjs; try first [exact Hf' | exact Df' | exact F' | exact R' | lia].
  - exact (NE s' eq_refl).
Qed.

(** The distance a length-table trip's result carries: RT's cut, or unchanged when the cut is None. *)
Definition DL (od : option Z) (f f' : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) : Prop :=
  match od with Some d => ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f' = d | None =>
    ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f' = ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f end.

Lemma ft_len_leafD : forall k k' f s h, frel N f s -> rng s -> UB.Spec.PngModel.InflateFast.f_out s + 258 <= N ->
  lent h -> tsub KLens (Base.c_op h) = false -> Base.c_bits h <= UB.Spec.PngModel.InflateFast.f_bits s ->
  match UB.Spec.PngModel.InflateFast.if_dolen (S k) c s h with
  | UB.Spec.PngModel.InflateFast.BodyOk s' => exists f', InflateFastU.dolen (S k') x sS (Base.code_enc h) f =
    ubsan_halts.ZlibSpec.zmodel.InflateFast.FCont f'
       /\ DL (UB.ZL2.I3bRtW.if_dolen_d (S k) c s h) f f' /\ frel N f' s'
       /\ rng s' /\ Q s + Base.c_bits h <= Q s' <= Q s + Base.c_bits h + 33
       /\ UB.Spec.PngModel.InflateFast.f_out s <= UB.Spec.PngModel.InflateFast.f_out s' <=
         UB.Spec.PngModel.InflateFast.f_out s + 258
  | UB.Spec.PngModel.InflateFast.BodyEob s' => exists f', InflateFastU.dolen (S k') x sS (Base.code_enc h) f =
    ubsan_halts.ZlibSpec.zmodel.InflateFast.FBreak f' ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE None
       /\ DL (UB.ZL2.I3bRtW.if_dolen_d (S k) c s h) f f'
       /\ frel N f' s' /\ rng s' /\ Q s' = Q s + Base.c_bits h /\ UB.Spec.PngModel.InflateFast.f_out s' =
         UB.Spec.PngModel.InflateFast.f_out s
  | _ => True end.
Proof.
  intros k k' f s h F R Hout Hl Hts Hcb.
  pose proof Hl as (Hr & Hbase & Hch). pose proof Hr as (Hro & Hrb & Hrv).
  rewrite fk_rl_S, fk_sl_S, fl_S, (fk_code_bits h Hr).
  pose proof (fk_drop N f s (Base.c_bits h) F) as F1.
  destruct (fk_drop_rng (Base.c_bits h) s R ltac:(lia)) as (R1 & B1 & Q1).
  assert (O1 : UB.Spec.PngModel.InflateFast.f_out (UB.Spec.PngModel.InflateFast.if_drop (Base.c_bits h) s) =
    UB.Spec.PngModel.InflateFast.f_out s) by reflexivity.
  assert (Dd1 : ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist (ubsan_halts.ZlibSpec.zmodel.InflateFast.fdrop f
    (Base.c_bits h)) = ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f) by reflexivity.
  remember (UB.Spec.PngModel.InflateFast.if_drop (Base.c_bits h) s) as s1 eqn:Es1.
  remember (ubsan_halts.ZlibSpec.zmodel.InflateFast.fdrop f (Base.c_bits h)) as f1 eqn:Ef1.
  pose proof (rg_out _ R1) as Ro1.
  unfold rl_lvl, sl_lvl, dl_lvl. rewrite (fk_code_op h Hr).
  destruct (Z.eqb_spec (Base.c_op h) 0) as [E0|E0]; cbv beta iota.
  - unfold sl_lit. cbv zeta. rewrite (fk_code_val h Hr).
    eexists. split; [reflexivity|].
    split; [cbn [DL]; rewrite <- Dd1; reflexivity|].
    change (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_ob ?g ?v)) with
      (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out g). rewrite fk_wrap8_u8.
    destruct R1 as [Rb1 Rh1 Ri1 _].
    conjs.
    + apply fk_put; [exact F1|lia].
    + constructor; cbn [UB.Spec.PngModel.InflateFast.if_put UB.Spec.PngModel.InflateFast.f_in
      UB.Spec.PngModel.InflateFast.f_out UB.Spec.PngModel.InflateFast.f_hold UB.Spec.PngModel.InflateFast.f_bits]; first
      [exact Rb1 | exact Rh1 | exact Ri1 | lia].
    + unfold Q in *. cbn [UB.Spec.PngModel.InflateFast.if_put UB.Spec.PngModel.InflateFast.f_in
      UB.Spec.PngModel.InflateFast.f_bits]. lia.
    + unfold Q in *. cbn [UB.Spec.PngModel.InflateFast.if_put UB.Spec.PngModel.InflateFast.f_in
      UB.Spec.PngModel.InflateFast.f_bits]. lia.
    + cbn [UB.Spec.PngModel.InflateFast.if_put UB.Spec.PngModel.InflateFast.f_out]. lia.
    + cbn [UB.Spec.PngModel.InflateFast.if_put UB.Spec.PngModel.InflateFast.f_out]. lia.
  - destruct (Z.eqb_spec (Z.land (Base.c_op h) 16) 0) as [E16|E16]; cbn [negb].
    + destruct (Z.eqb_spec (Z.land (Base.c_op h) 64) 0) as [E64|E64].
      * exfalso. specialize (Hch E0 E16 E64). unfold tsub in Hts.
        rewrite (proj2 (Z.eqb_neq _ _) E0), Hch in Hts. discriminate.
      * destruct (Z.eqb_spec (Z.land (Base.c_op h) 32) 0) as [E32|E32]; cbn [negb].
        -- exact I.
        -- eexists. split; [reflexivity|].
           split; [cbn [DL]; rewrite <- Dd1; reflexivity|].
           conjs; try first [exact F1 | exact R1 | lia].
    + destruct (ft_len_ext x c sS N X f1 s1 h F1 R1 Hl E16) as (F2 & R2 & L2 & HL2 & Q2 & O2).
      destruct (rl_ext c h s1) as [L s2] eqn:Ee. cbn [fst snd] in F2, R2, L2, HL2, Q2, O2 |- *.
      cbv beta iota.
      remember (sl_ext x (Base.code_enc h) f1) as f2 eqn:Ef2.
      destruct (Hbase E16) as (He5 & _).
      assert (He0 : 0 <= Z.land (Base.c_op h) 15) by (apply Z.land_nonneg; lia).
      pose proof (ft_len_distD L f2 s2 F2 R2 L2 HL2 ltac:(lia)) as T.
      destruct (rl_dist c L s2) as [s'|s'|s' m|]; try exact I; [|destruct T].
      destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'). exists f'.
      conjs; try first [exact Hf' | exact F' | exact R' | lia].
      rewrite Df'. reflexivity.
Qed.

Lemma ft_len_rootD : forall f s i, frel N f s -> rng s -> UB.Spec.PngModel.InflateFast.f_out s + 258 <= N -> 15 <=
  UB.Spec.PngModel.InflateFast.f_bits s ->
  0 <= i < 2 ^ ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits sS ->
  match UB.Spec.PngModel.InflateFast.if_dolen UB.Spec.PngModel.InflateFast.tbl_fuel c s
    (UB.Spec.PngModel.InflateFast.f_lcode c i) with
  | UB.Spec.PngModel.InflateFast.BodyOk s' => exists f', InflateFastU.dolen 4 x sS (Base.code_enc
    (UB.Spec.PngModel.InflateFast.f_lcode c i)) f = ubsan_halts.ZlibSpec.zmodel.InflateFast.FCont f'
       /\ DL (UB.ZL2.I3bRtW.if_dolen_d UB.Spec.PngModel.InflateFast.tbl_fuel c s (UB.Spec.PngModel.InflateFast.f_lcode c
         i)) f f'
       /\ frel N f' s' /\ rng s' /\ Q s <= Q s' <= Q s + 48 /\ UB.Spec.PngModel.InflateFast.f_out s <=
         UB.Spec.PngModel.InflateFast.f_out s' <= UB.Spec.PngModel.InflateFast.f_out s + 258
  | UB.Spec.PngModel.InflateFast.BodyEob s' => exists f', InflateFastU.dolen 4 x sS (Base.code_enc
    (UB.Spec.PngModel.InflateFast.f_lcode c i)) f = ubsan_halts.ZlibSpec.zmodel.InflateFast.FBreak f'
    ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE None
       /\ DL (UB.ZL2.I3bRtW.if_dolen_d UB.Spec.PngModel.InflateFast.tbl_fuel c s (UB.Spec.PngModel.InflateFast.f_lcode c
         i)) f f'
       /\ frel N f' s' /\ rng s' /\ Q s <= Q s' <= Q s + 48 /\ UB.Spec.PngModel.InflateFast.f_out s' =
         UB.Spec.PngModel.InflateFast.f_out s
  | _ => True end.
Proof.
  intros f s i F R Hout H15 Hi.
  pose proof (proj1 (xr_lview _ _ _ _ X)) as Hroot.
  destruct (fk_view_at _ _ _ _ i (xr_lview _ _ _ _ X) (xr_lx _ _ _ _ X) Hi) as (Heq & Hk & Hb & Hsub).
  cbn [kent] in Hk.
  set (h := UB.Spec.PngModel.InflateFast.f_lcode c i) in *.
  pose proof (proj1 Hk) as Hr. pose proof Hr as (Hro & Hrb & Hrv).
  unfold UB.Spec.PngModel.InflateFast.tbl_fuel.
  destruct (tsub KLens (Base.c_op h)) eqn:Ets.
  - destruct (Hsub eq_refl) as (Hb2 & Ho1 & Ho2 & Hy).
    rewrite fk_rl_S, fk_sl_S, fl_S, (fk_code_bits h Hr).
    pose proof (fk_drop N f s (Base.c_bits h) F) as F1.
    destruct (fk_drop_rng (Base.c_bits h) s R ltac:(lia)) as (R1 & B1 & Q1).
    assert (O1 : UB.Spec.PngModel.InflateFast.f_out (UB.Spec.PngModel.InflateFast.if_drop (Base.c_bits h) s) =
      UB.Spec.PngModel.InflateFast.f_out s) by reflexivity.
    assert (Dd1 : ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist (ubsan_halts.ZlibSpec.zmodel.InflateFast.fdrop f
      (Base.c_bits h)) = ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f) by reflexivity.
    remember (UB.Spec.PngModel.InflateFast.if_drop (Base.c_bits h) s) as s1 eqn:Es1.
    remember (ubsan_halts.ZlibSpec.zmodel.InflateFast.fdrop f (Base.c_bits h)) as f1 eqn:Ef1.
    unfold rl_lvl, sl_lvl, dl_lvl. rewrite (fk_code_op h Hr), (fk_code_val h Hr).
    unfold tsub in Ets. apply andb_prop in Ets as [Ets1 Ets2].
    apply Z.eqb_eq in Ets2. destruct (fk_l240 _ Ets2) as (H16 & _ & H64).
    rewrite H16, H64. destruct (Base.c_op h =? 0); [discriminate|]. cbn [negb Z.eqb].
    rewrite (fr_hold _ _ _ F1), fk_zmask by lia. unfold UB.Spec.PngModel.InflateFast.if_low.
    pose proof (fk_low_range (UB.Spec.PngModel.InflateFast.f_hold s1) (Base.c_op h) ltac:(lia)) as Hyr.
    set (y := Z.land (UB.Spec.PngModel.InflateFast.f_hold s1) (Z.shiftl 1 (Base.c_op h) - 1)) in *.
    destruct (Hy y Hyr) as (Heq2 & Hk2 & Hb3 & Hts2). cbn [kent] in Hk2.
    pose proof (proj1 Hk2) as (Hro2 & Hrb2 & Hrv2).
    rewrite Heq2.
    pose proof (ft_len_leafD 14 2 f1 s1 (UB.Spec.PngModel.InflateFast.f_lcode c (Base.c_val h + y)) F1 R1
                  ltac:(rewrite O1; exact Hout) Hk2 Hts2 ltac:(lia)) as T.
    destruct (UB.Spec.PngModel.InflateFast.if_dolen 15 c s1 _) as [s'|s'|s' m|]; try exact I;
      destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'); exists f';
      (conjs; try first [exact Hf' | exact F' | exact R' | lia];
       destruct (UB.ZL2.I3bRtW.if_dolen_d 15 c s1 _); cbn [DL] in Df' |- *; [exact Df' | rewrite Df'; exact Dd1]).
  - pose proof (ft_len_leafD 15 3 f s h F R Hout Hk Ets ltac:(lia)) as T.
    destruct (UB.Spec.PngModel.InflateFast.if_dolen 16 c s h) as [s'|s'|s' m|]; try exact I;
      destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'); exists f';
      conjs; try first [exact Hf' | exact Df' | exact F' | exact R' | lia].
Qed.

(** One trip, with its distance. *)
Lemma ft_tripD : forall f s, frel N f s -> rng s -> UB.Spec.PngModel.InflateFast.f_out s + 258 <= N ->
  match UB.Spec.PngModel.InflateFast.if_body c s with
  | UB.Spec.PngModel.InflateFast.BodyOk s' => exists f', InflateFastU.fast_trip x sS f =
    ubsan_halts.ZlibSpec.zmodel.InflateFast.FCont f' /\ DL (UB.ZL2.I3bRtW.if_body_d c s) f f'
       /\ frel N f' s' /\ rng s'
       /\ Q s <= Q s' <= Q s + 48 /\ UB.Spec.PngModel.InflateFast.f_out s <= UB.Spec.PngModel.InflateFast.f_out s' <=
         UB.Spec.PngModel.InflateFast.f_out s + 258
  | UB.Spec.PngModel.InflateFast.BodyEob s' => exists f', InflateFastU.fast_trip x sS f =
    ubsan_halts.ZlibSpec.zmodel.InflateFast.FBreak f' ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE None /\ DL
    (UB.ZL2.I3bRtW.if_body_d c s) f f'
       /\ frel N f' s' /\ rng s' /\ Q s <= Q s' <= Q s + 48 /\ UB.Spec.PngModel.InflateFast.f_out s' =
         UB.Spec.PngModel.InflateFast.f_out s
  | _ => True end.
Proof.
  intros f s F R Hout.
  rewrite fk_body_eq, fk_trip_eq, fbody_d_eq.
  destruct (ft_refill x c sS N X f s F R) as (F0 & R0 & B0 & Q0 & O0 & _).
  assert (Dd0 : ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist (ubsan_halts.ZlibSpec.zmodel.InflateFast.fpull2_if x f) =
    ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f).
  { unfold ubsan_halts.ZlibSpec.zmodel.InflateFast.fpull2_if. destruct (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits f
    <? 15); reflexivity. }
  remember (UB.Spec.PngModel.InflateFast.if_refill15 c s) as s0 eqn:Es0. remember
    (ubsan_halts.ZlibSpec.zmodel.InflateFast.fpull2_if x f) as f0 eqn:Ef0.
  rewrite (fr_hold _ _ _ F0), (xr_lmask _ _ _ _ X), (xr_flmask _ _ _ _ X).
  pose proof (proj1 (xr_lview _ _ _ _ X)) as Hroot.
  set (i := Z.land (UB.Spec.PngModel.InflateFast.f_hold s0) (Z.shiftl 1
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits sS) - 1)) in *.
  assert (Hi : 0 <= i < 2 ^ ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits sS) by (apply fk_low_range; lia).
  destruct (fk_view_at _ _ _ _ i (xr_lview _ _ _ _ X) (xr_lx _ _ _ _ X) Hi) as (Heq & _ & _ & _).
  rewrite Heq.
  pose proof (ft_len_rootD f0 s0 i F0 R0 ltac:(lia) B0 Hi) as T.
  destruct (UB.Spec.PngModel.InflateFast.if_dolen UB.Spec.PngModel.InflateFast.tbl_fuel c s0
    (UB.Spec.PngModel.InflateFast.f_lcode c i)) as [s'|s'|s' m|]; try exact I;
    destruct T as (f' & Hf' & Df' & F' & R' & Q' & O'); exists f';
    (conjs; try first [exact Hf' | exact F' | exact R' | lia];
     destruct (UB.ZL2.I3bRtW.if_dolen_d UB.Spec.PngModel.InflateFast.tbl_fuel c s0 (UB.Spec.PngModel.InflateFast.f_lcode
       c i)); cbn [DL] in Df' |- *;
       [exact Df' | rewrite Df'; exact Dd0]).
Qed.

End TripD.

(** ** The fast loop: every trip the zmodel's loop takes uses a distance at most W *)

Lemma LoopDist_eq : forall W x s n f, UB.ZL2.I3bLoopW.LoopDist W x s n f
  = (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist (UB.ZL2.I3bS1W.fres1 (InflateFastU.fast_trip x s f)) <= W
     /\ match n with
        | O => True
        | S n' => match UB.R2.Z5Fast.fbody x s f with inl f' => UB.ZL2.I3bLoopW.LoopDist W x s n' f' | inr _ => True end
        end).
Proof. intros W x s [|n] f; reflexivity. Qed.

Section LoopD.
Variables (x : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffx) (c : UB.Spec.PngModel.InflateFast.IfCtx) (sS :
  ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (N : Z) (W : Z).
Hypothesis X : xrel x c sS N.

(** RT's loop from [s] ends at a guard stop or an end of block, and every body trip it makes from a state its
    fall-through trips reach decodes at most W ([UB.ZL2.I3bRtW.FastW]'s premise). Then the zmodel's loop, started related,
    keeps every trip's distance at most W. *)
Lemma fl_loopD : forall k f s r, frel N f s -> rng s -> UB.Spec.PngModel.InflateFast.f_in s <
  UB.Spec.PngModel.InflateFast.f_last c -> UB.Spec.PngModel.InflateFast.f_out s < UB.Spec.PngModel.InflateFast.f_end c
  ->
  ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f <= W ->
  (forall j s1 d, UB.Spec.PngModel.InflateFast.if_iter j c s = Some s1 -> UB.ZL2.I3bRtW.if_body_d c s1 = Some d -> d <=
    W) ->
  UB.Spec.PngModel.InflateFast.if_loop k c s = Some r -> match r with UB.Spec.PngModel.InflateFast.IfStop _ |
    UB.Spec.PngModel.InflateFast.IfEob _ => True | _ => False end ->
  forall n, UB.ZL2.I3bLoopW.LoopDist W x sS n f.
Proof.
  induction k as [|k IH]; intros f s r F R Hin Hout HD HW Hl Hr n; [discriminate Hl|].
  pose proof (xr_N _ _ _ _ X) as HN.
  rewrite UB.Spec.PngModel.InflateFast.if_loop_S, UB.Spec.PngModel.InflateFast.if_step_unfold in Hl.
  pose proof (ft_tripD x c sS N X f s F R ltac:(lia)) as T.
  destruct (UB.Spec.PngModel.InflateFast.if_body c s) as [s1|s1|s1 m|] eqn:Eb.
  - destruct T as (f1 & Hf1 & D1 & F1 & R1 & Q1 & O1).
    assert (HD1 : ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f1 <= W).
    { revert D1. unfold DL. destruct (UB.ZL2.I3bRtW.if_body_d c s) as [d|] eqn:Ed; intros D1; rewrite D1;
        [exact (HW O s d eq_refl Ed) | exact HD]. }
    rewrite LoopDist_eq. unfold UB.R2.Z5Fast.fbody. rewrite Hf1. cbn [UB.ZL2.I3bS1W.fres1].
    split; [exact HD1|].
    destruct n as [|n]; [exact I|].
    rewrite (fr_in _ _ _ F1), (fr_out _ _ _ F1), (xr_last _ _ _ _ X), (xr_end _ _ _ _ X).
    unfold UB.Spec.PngModel.InflateFast.if_guard in Hl.
    destruct (Z.ltb_spec (UB.Spec.PngModel.InflateFast.f_in s1) (UB.Spec.PngModel.InflateFast.f_last c)) as [G1|G1];
      destruct (Z.ltb_spec (UB.Spec.PngModel.InflateFast.f_out s1) (UB.Spec.PngModel.InflateFast.f_end c)) as [G2|G2];
        cbn [andb] in Hl |- *; try exact I.
    apply (IH f1 s1 r F1 R1 G1 G2 HD1); [|exact Hl|exact Hr].
    intros j s2 d Ej Ed. apply (HW (S j) s2 d); [|exact Ed].
    rewrite UB.Spec.PngModel.InflateFast.if_iter_S, UB.Spec.PngModel.InflateFast.if_step_unfold, Eb. unfold
      UB.Spec.PngModel.InflateFast.if_guard.
    rewrite (proj2 (Z.ltb_lt _ _) G1), (proj2 (Z.ltb_lt _ _) G2). exact Ej.
  - destruct T as (f1 & Hf1 & D1 & F1 & R1 & Q1 & O1).
    assert (HD1 : ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f1 <= W).
    { revert D1. unfold DL. destruct (UB.ZL2.I3bRtW.if_body_d c s) as [d|] eqn:Ed; intros D1; rewrite D1;
        [exact (HW O s d eq_refl Ed) | exact HD]. }
    rewrite LoopDist_eq. unfold UB.R2.Z5Fast.fbody. rewrite Hf1. cbn [UB.ZL2.I3bS1W.fres1].
    split; [exact HD1|].
    destruct n; exact I.
  - injection Hl as <-. exfalso. exact Hr.
  - injection Hl as <-. exfalso. exact Hr.
Qed.

End LoopD.

End RtBudS.
