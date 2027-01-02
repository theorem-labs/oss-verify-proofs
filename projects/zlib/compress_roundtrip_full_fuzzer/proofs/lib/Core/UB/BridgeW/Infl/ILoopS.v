(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                       (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(*                           (round B of the 1.4 top, TrArms road (A),           s1): rt14 REPLACE; this bridge file
   is stated against RT's 1.4 flavour (Spec.PngModel.Inflate14 via BridgeM.IRelInfl14), carried from            's
   Bridge/Infl 1.4 text by the BridgeM / BridgeW module-path map (                         ) or a 3-way merge
   (                        ) where the twin had diverged. *)
(** * BridgeW.Infl.ILoopS — piece (b4) of IH3 (iii), part 5: the lockstep loop up to a starving leave
    (pc-inflate,           ;       ).
    - [iter_ok]: RT's k continuing trips to a non-BAD state are S5's k running trips, [inv] kept (IStep.trip_ok);
    - [loop_type_leave]: from TYPE, a starving block header: S5's loop leaves at once, at RT's reader;
    - [loop_len_leave]: from TYPE, the fixed arm, then LEN starving on its root fetch: S5's loop leaves after
      one running trip, at RT's reader. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IFixed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmTypeKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmType.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLitKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBitsL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmTypeL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLenL.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma iter_ok : forall k c q w q', ctx_rel FL c -> inv w q -> UB.Spec.PngModel.Inflate14.inf_iter14 k c q = Some q' ->
  UB.Spec.PngModel.Inflate.q_mode q' <> UB.Spec.PngModel.Inflate.M_BAD -> forall n, Z.of_nat k <= n ->
  exists w', inf_loop_n ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL n w = inf_loop_n
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL (n - Z.of_nat k) w' /\ inv w' q'.
Proof.
  induction k as [|k IH]; intros c q w q' Hc Hi HI Hb n Hn.
  - cbn [UB.Spec.PngModel.Inflate14.inf_iter14] in HI. injection HI as <-. exists w. split; [f_equal; lia | exact Hi].
  - cbn [UB.Spec.PngModel.Inflate14.inf_iter14] in HI.
    pose proof (trip_ok c w q Hc Hi) as T.
    destruct (UB.Spec.PngModel.Inflate14.inf_step14 c q) as [q1|q1|q1 rc|m|] eqn:Es; try discriminate HI.
    cbn [step_ok] in T.
    assert (Hnb : UB.Spec.PngModel.Inflate.q_mode q1 <> UB.Spec.PngModel.Inflate.M_BAD).
    { intros E. destruct k as [|k].
      - cbn [UB.Spec.PngModel.Inflate14.inf_iter14] in HI. injection HI as <-. exact (Hb E).
      - cbn [UB.Spec.PngModel.Inflate14.inf_iter14] in HI. unfold UB.Spec.PngModel.Inflate14.inf_step14 in HI. rewrite E
        in HI. cbn in HI. discriminate HI. }
    destruct (T Hnb) as (w1 & Ew & Hi1).
    destruct (IH c q1 w1 q' Hc Hi1 HI Hb (n - 1) ltac:(lia)) as (w' & E' & Hi').
    exists w'. split; [| exact Hi'].
    unfold inf_loop_n at 1. rewrite iterZ_step by lia. rewrite Ew.
    replace (n - Z.of_nat (S k)) with (n - 1 - Z.of_nat k) by lia. exact E'.
Qed.

Lemma loop_type_leave : forall c q w b' n, ctx_rel FL c -> inv w q -> UB.Spec.PngModel.Inflate.q_mode q =
  UB.Spec.PngModel.Inflate.M_TYPE ->
  UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q)) = 0 ->
    UB.Spec.PngModel.Inflate.inf_nb 3 (UB.Spec.PngModel.Inflate.q_br q) = UB.Spec.PngModel.Inflate.NBLeave b' ->
    ZBitsIn.br_have b' = 0 -> 1 <= n ->
  inf_loop_n ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL n w = (ubsan_halts.ZlibSpec.zmodel.InflateArms.SLeave,
    wbr w b') /\ brel (wbr w b') b'.
Proof.
  intros c q w b' n Hc Hi Hm Hl Enb Hv Hn.
  pose proof (inv_mode w q Hi) as HM. rewrite Hm in HM.
  destruct (arm_TYPE_leave c w q b' Hc (proj1 Hi) Hl Enb Hv) as (E & Hb).
  split; [| exact Hb].
  unfold inf_loop_n. rewrite iterZ_step by lia.
  assert (D : InflateArmsU.dispatch ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w = InflateArmsU.arm_TYPE
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w) by (dispatch_to UB.Spec.PngModel.Inflate.M_TYPE;
    reflexivity).
  rewrite D, E. reflexivity.
Qed.

Lemma loop_len_leave : forall c q w q2 b' n, ctx_rel FL c -> inv w q -> UB.Spec.PngModel.Inflate.q_mode q =
  UB.Spec.PngModel.Inflate.M_TYPE ->
  UB.Spec.PngModel.Inflate14.inf_step14 c q = UB.Spec.PngModel.Inflate.InfCont q2 -> UB.Spec.PngModel.Inflate.q_mode q2
    = UB.Spec.PngModel.Inflate.M_LEN_ -> ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q2) < 6 ->
  UB.Spec.PngModel.Inflate.inf_fetch (UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.q_st q2)
    (UB.Spec.PngModel.Inflate.t_lencode (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q2))))
    (UB.Spec.PngModel.Inflate.t_lenbits (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q2)))
      (UB.Spec.PngModel.Inflate.q_br q2) = UB.Spec.PngModel.Inflate.FetchLeave b' -> ZBitsIn.br_have b' = 0 -> 2 <= n ->
  exists w2 wl, inf_loop_n ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL n w =
    (ubsan_halts.ZlibSpec.zmodel.InflateArms.SLeave, wl) /\ brel wl b' /\ ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    wl = ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w2
    /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r wl) =
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w2) /\
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r wl) =
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w2) /\ inv w2 q2
    /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s wl) =
      ubsan_halts.ZlibSpec.zmodel.InflateState.LEN.
Proof.
  intros c q w q2 b' n Hc Hi Hm Es Hm2 Hv6 Ef Hv Hn.
  pose proof (trip_ok c w q Hc Hi) as T. rewrite Es in T. cbn [step_ok] in T.
  destruct (T ltac:(rewrite Hm2; discriminate)) as (w2 & Ew & Hi2).
  (* LEN_ falls into LEN with the mode set *)
  pose proof Hi2 as [H2 Ht2]. unfold imode in Ht2. rewrite Hm2 in Ht2.
  assert (Hi3 : inv (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w2
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w2)
    ubsan_halts.ZlibSpec.zmodel.InflateState.LEN)) (UB.Spec.PngModel.Inflate.qmode q2 UB.Spec.PngModel.Inflate.M_LEN)).
  { apply inv_blk; [|left; reflexivity].
    apply B_mode; [split; assumption | | reflexivity].
    apply (icore_not_head _ _ H2). rewrite Hm2. discriminate. }
  destruct (arm_LEN_leave _ (UB.Spec.PngModel.Inflate.qmode q2 UB.Spec.PngModel.Inflate.M_LEN) b' Hi3 eq_refl Hv6 Ef Hv)
    as (E3 & Hb3).
  eexists w2, _. split; [| split; [exact Hb3 | split; [reflexivity | split; [reflexivity | split; [reflexivity |
    split; [exact Hi2 | reflexivity]]]]]].
  unfold inf_loop_n. rewrite iterZ_step by lia.
  pose proof (inv_mode w q Hi) as HM. rewrite Hm in HM.
  assert (D : InflateArmsU.dispatch ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt w2).
  { rewrite <- Ew. (* trip_ok's S5 side is InflateArmsU.dispatch at FL *) reflexivity. }
  rewrite D. cbv beta iota. rewrite iterZ_step by lia.
  pose proof (inv_mode w2 q2 Hi2) as HM2. rewrite Hm2 in HM2.
  assert (D2 : InflateArmsU.dispatch ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w2 = InflateArmsU.arm_LEN_
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref w2) by (dispatch_to UB.Spec.PngModel.Inflate.M_LEN_; reflexivity).
  rewrite D2. unfold InflateArmsU.arm_LEN_. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind
    ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode ubsan_halts.ZlibSpec.zmodel.InflateState.us].
  rewrite E3. reflexivity.
Qed.

End RtBudS.
