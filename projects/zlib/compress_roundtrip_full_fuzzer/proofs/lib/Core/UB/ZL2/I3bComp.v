(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(** * ZL2.I3bComp — I3b's D = 2^w half, one room at a time, at the round-trip harness's fresh handle (pc-inflate,
                ;        I3b). NEW.

    The pieces both routes of                    share:
    - [cs_w0W]: the one call at room [Rz] from the fresh handle [iW [] p iwb] (BaseD's start state) is I3Top's
      [w0W iwb F Rz];
    - [refW_room]: RefW at that start from RT's one call at room [n] (n < 2^31, the bridge's bound) and link 1's
      RtDistW2 at room [n] (ZL2/UB.ZL2.I3bFastZ.refW_of_rt over I3Top's entry_invW / entry_ctxW / rt_sideW);
    - [futW_room]: FutOK W at room [n] (ZL2/UB.ZL2.I3bBaseW.baseW1). Zlib, gzip and auto-detect windowBits (iwb_zga);
      zero junk. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Codec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZRepro14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.GzI.IRealSU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3Top.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3Raw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bSplitM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bRtW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.ZS2m.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.ZS2i.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.R2W.ZS2Defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.ZS2n.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.ZWinD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bFastZ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bBaseW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.I3bL1.RtEntry.
Import ListNotations.
Local Open Scope Z_scope.


From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma cs_w0W : forall (ptr : Type) (p : ptr) iwb F Rz, Forall (fun b => 0 <= b < 256) F ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.R2W.ZS2Defs.call_start (ii_x (iW [] p iwb))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2i.zcb F Rz 0 0 (ii_z (iW [] p iwb))) = w0W
    iwb F Rz.
Proof.
  intros ptr p iwb F Rz Hb. rewrite iWx, iWz, UB.R2W.ZS2m.cs_W1M. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2i.zcb, w0W.
  change (skipn (Z.to_nat 0) F) with F. rewrite map_mod256_idW by exact Hb. rewrite Z.sub_0_r. reflexivity.
Qed.

Theorem refW_room : forall iwb F x n s' z' W, iwb_zga iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud -> 0 <= n < 2 ^ 64 -> hdr_ok iwb F ->
  ZRepro14.zr_inf_call14 0 (rt_stW iwb) (rt_zW iwb) F n = Some (Base.Z_STREAM_END, zlength F, s', z', x) ->
  0 <= W -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.I3bL1.RtEntry.RtDistW2 W
    (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F n)) (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F n)) ->
  UB.ZL2.I3bBaseW.RefW W (w0W iwb F n).
Proof.
  intros iwb F x n s' z' W Hz Hb HF Hn Hgz E HW0 HD.
  destruct (rt_sideW iwb n F x (zlength F) s' z' Hz Hb HF Hn Hgz E) as (qf & q' & EL & Hret & _).
  exact (UB.ZL2.I3bFastZ.refW_of_rt W _ _ _ qf _ HW0 (entry_ctxW iwb F n) (entry_invW iwb F n Hz Hb HF Hn Hgz)
           EL Hret HD).
Qed.

Theorem futW_room : forall (ptr : Type) (p : ptr) WB iwb F x n s' z' W,
  0 < WB <= 15 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2n.TRAV ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2n.HStart WB (iW [] p iwb) ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2n.zsdecH (iW [] p iwb) F x ->
  iwb_zga iwb -> Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud -> zlength x <= n < 2 ^ 64 ->
  hdr_ok iwb F ->
  ZRepro14.zr_inf_call14 0 (rt_stW iwb) (rt_zW iwb) F n = Some (Base.Z_STREAM_END, zlength F, s', z', x) ->
  0 <= W -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.I3bL1.RtEntry.RtDistW2 W
    (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F n)) (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F n)) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZWinD.FutOK W Z_NO_FLUSH
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.R2W.ZS2Defs.call_start (ii_x (iW [] p iwb))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2i.zcb F n 0 0 (ii_z (iW [] p iwb)))).
Proof.
  intros ptr p WB iwb F x n s' z' W HWB T HS Hdec Hz Hb HF Hn Hgz E HW0 HD.
  pose proof (zlength_nonneg x) as Hx0.
  apply (UB.ZL2.I3bBaseW.baseW1 WB HWB T W (iW [] p iwb) F x n HS Hdec ltac:(clear - rtbud_ge__ HF; lia) ltac:(lia)).
  rewrite (cs_w0W ptr p iwb F n Hb).
  exact (refW_room iwb F x n s' z' W Hz Hb HF ltac:(lia) Hgz E HW0 HD).
Qed.

(** ** Raw windowBits: the HEAD trip comes first (I3Raw), in both models *)

(** RefW moves back over a first trip from HEAD to TYPEDO: that trip and its start are in no clause's scope. *)
Lemma refW_back : forall W w0 w1, dispatch ivar_ref Z_NO_FLUSH w0 = ARun tt w1 ->
  is_mode (w_s w0) = HEAD -> is_mode (w_s w1) = TYPEDO -> UB.ZL2.I3bBaseW.RefW W w1 -> UB.ZL2.I3bBaseW.RefW W w0.
Proof.
  intros W w0 w1 E0 M0 M1 (R1 & R2 & R3).
  assert (SI : forall r, UB.R2.ZSem.Steps ivar_ref Z_NO_FLUSH w0 r -> r = w0 \/ UB.R2.ZSem.Steps ivar_ref Z_NO_FLUSH w1 r).
  { intros r S. inversion S as [w | w u v Ed Su]; subst.
    - left. reflexivity.
    - right. rewrite E0 in Ed. injection Ed as <-. exact Su. }
  split; [|split].
  - intros r S Mr. destruct (SI r S) as [-> | S1]; [|exact (R1 r S1 Mr)].
    exfalso. rewrite M0 in Mr. cbv in Mr. discriminate Mr.
  - intros r r' S Hl Er Es Mr'. destruct (SI r S) as [-> | S1]; [|exact (R2 r r' S1 Hl Er Es Mr')].
    exfalso. rewrite E0 in Er. injection Er as <-. rewrite M1 in Mr'. cbv in Mr'.
    destruct Mr' as [X | X]; discriminate X.
  - intros r wm S WM Mwm Hh Hlf E1. destruct (SI r S) as [-> | S1]; [|exact (R3 r wm S1 WM Mwm Hh Hlf E1)].
    exfalso. destruct WM as [(X & _) | [(X & _) | ([X | [X | X]] & _)]]; rewrite M0 in X; cbv in X; discriminate X.
Qed.

(** RT's HEAD step at wrap 0 is TYPEDO's step (as UB.ZL2.I3Raw.rt_head_raw), so link 1's fact moves to the TYPEDO start. *)
Lemma step_head_raw : forall c q, UB.Spec.PngModel.Inflate.h_mode (UB.Spec.PngModel.Inflate.s_hdr
  (UB.Spec.PngModel.Inflate.q_st q)) = UB.Spec.PngModel.Inflate.M_HEAD -> UB.Spec.PngModel.Inflate.h_wrap
  (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q)) = 0 ->
  UB.Spec.PngModel.Inflate14.inf_step14 c q = UB.Spec.PngModel.Inflate14.inf_step14 c (UB.Spec.PngModel.Inflate.qmode q
    UB.Spec.PngModel.Inflate.M_TYPEDO).
Proof.
  intros c q Hm Hw. unfold UB.Spec.PngModel.Inflate14.inf_step14.
  replace (UB.Spec.PngModel.Inflate.q_mode (UB.Spec.PngModel.Inflate.qmode q UB.Spec.PngModel.Inflate.M_TYPEDO)) with
    UB.Spec.PngModel.Inflate.M_TYPEDO by reflexivity.
  replace (UB.Spec.PngModel.Inflate.q_mode q) with UB.Spec.PngModel.Inflate.M_HEAD by (unfold
    UB.Spec.PngModel.Inflate.q_mode; rewrite Hm; reflexivity).
  unfold UB.Spec.PngModel.Inflate14.inf_HEAD14. cbv zeta. rewrite Hw. reflexivity.
Qed.

Lemma rtdist_head : forall W c q, UB.Spec.PngModel.Inflate.h_mode (UB.Spec.PngModel.Inflate.s_hdr
  (UB.Spec.PngModel.Inflate.q_st q)) = UB.Spec.PngModel.Inflate.M_HEAD -> UB.Spec.PngModel.Inflate.h_wrap
  (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q)) = 0 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.I3bL1.RtEntry.RtDistW2 W c q ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.I3bL1.RtEntry.RtDistW2 W c
    (UB.Spec.PngModel.Inflate.qmode q UB.Spec.PngModel.Inflate.M_TYPEDO).
Proof.
  intros W c q Hm Hw H [|j] q' E.
  - injection E as <-. destruct (H O q eq_refl) as (A & _ & _).
    assert (M : UB.Spec.PngModel.Inflate.q_mode (UB.Spec.PngModel.Inflate.qmode q UB.Spec.PngModel.Inflate.M_TYPEDO) =
      UB.Spec.PngModel.Inflate.M_TYPEDO) by reflexivity.
    split; [exact A|]. split.
    + intros a Ea. unfold UB.ZL2.I3bRtW.rt_fast_args in Ea. rewrite M in Ea. discriminate Ea.
    + intros qx a Ed. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.I3bL1.RtEntry.rt_dyn_entry
      in Ed. rewrite M in Ed. discriminate Ed.
  - apply (H (S j) q'). cbn [UB.Spec.PngModel.Inflate14.inf_iter14] in E |- *. rewrite (step_head_raw c q Hm Hw). exact
    E.
Qed.

Theorem refW_roomR : forall iwb F x n s' z' W, iwb_raw iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud -> 0 <= n < 2 ^ 64 ->
  ZRepro14.zr_inf_call14 0 (rt_stW iwb) (rt_zW iwb) F n = Some (Base.Z_STREAM_END, zlength F, s', z', x) ->
  0 <= W -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.I3bL1.RtEntry.RtDistW2 W
    (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F n)) (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F n)) ->
  UB.ZL2.I3bBaseW.RefW W (w0W iwb F n).
Proof.
  intros iwb F x n s' z' W Hr Hb HF Hn E HW0 HD.
  destruct (rt_sideR iwb n F x (zlength F) s' z' Hr Hb HF Hn E) as (qf & q' & EL & Hret & _).
  pose proof (rt_q0_raw iwb F n Hr) as (Hm0 & Hw0).
  rewrite (rt_head_raw _ _ _ Hm0 Hw0) in EL.
  pose proof (UB.ZL2.I3bFastZ.refW_of_rt W _ _ _ qf _ HW0 (entry_ctxW iwb F n) (entry_invR iwb F n Hr Hb HF Hn)
                EL Hret (rtdist_head W _ _ Hm0 Hw0 HD)) as R1.
  pose proof (s0W_facts iwb) as (Hm & _).
  apply (refW_back W _ (w1R iwb F n) (dispatch_w0R iwb F n Hr)); [| | exact R1].
  - unfold w0W, W1M. rewrite s0W_entry. exact Hm.
  - unfold w1R, W1M. rewrite s1R_entry. reflexivity.
Qed.

Theorem futW_roomR : forall (ptr : Type) (p : ptr) WB iwb F x n s' z' W,
  0 < WB <= 15 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2n.TRAV ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2n.HStart WB (iW [] p iwb) ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2n.zsdecH (iW [] p iwb) F x ->
  iwb_raw iwb -> Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud -> zlength x <= n < 2 ^ 64 ->
  ZRepro14.zr_inf_call14 0 (rt_stW iwb) (rt_zW iwb) F n = Some (Base.Z_STREAM_END, zlength F, s', z', x) ->
  0 <= W -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.I3bL1.RtEntry.RtDistW2 W
    (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F n)) (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F n)) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZWinD.FutOK W Z_NO_FLUSH
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.R2W.ZS2Defs.call_start (ii_x (iW [] p iwb))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2i.zcb F n 0 0 (ii_z (iW [] p iwb)))).
Proof.
  intros ptr p WB iwb F x n s' z' W HWB T HS Hdec Hr Hb HF Hn E HW0 HD.
  pose proof (zlength_nonneg x) as Hx0.
  apply (UB.ZL2.I3bBaseW.baseW1 WB HWB T W (iW [] p iwb) F x n HS Hdec ltac:(clear - rtbud_ge__ HF; lia) ltac:(lia)).
  rewrite (cs_w0W ptr p iwb F n Hb).
  exact (refW_roomR iwb F x n s' z' W Hr Hb HF ltac:(lia) E HW0 HD).
Qed.

End RtBudS.
