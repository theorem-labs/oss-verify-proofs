(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I3TopS — piece (b4) of IH3 (iii), part 6a: S5's loop at the reference machine, on a flush-point
    prefix, leaves where RT's starves (pc-inflate,           ;       ). As I3Top.s5_loopW for RT's END leave:
    RT's continuing trips (BridgeW/Infl/ILoopS.iter_ok) then its starving last trip at TYPE ([loop_type_leave])
    or at LEN after the fixed arm ([loop_len_leave]); the loop's real fuel by IFuelInflT.fuel_inf_loop. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateInvC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateInvLoop.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.BridgeM.IFuelInflT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.ILoopS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.GzI.IRealSU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3Top.
Local Open Scope Z_scope.

(** The loop with the real fuel, from a leave at any fuel at least the real one. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma s5_loopS : forall iwb enc n m wl, iwb_ok iwb ->
  Forall (fun b => 0 <= b < 256) enc -> zlength enc < rt_bud -> 0 <= n < 2 ^ 64 -> 0 <= m ->
  inf_loop_n ivar_ref Z_NO_FLUSH (inf_loop_fuel (w0W iwb enc n) + m) (w0W iwb enc n) = (SLeave, wl) ->
  inf_loop ivar_ref Z_NO_FLUSH (w0W iwb enc n) = (SLeave, wl).
Proof.
  intros iwb enc n m wl Hk Hb Hlen Hn Hm E.
  pose proof (pinvc_w0W iwb enc n Hk Hb (ltac:(lia) : zlength enc < (@rt_bud rtbud_inst__)) (ltac:(lia) : 0 <= n < 2 ^ 64)) as PC.
  pose proof PC as ((HNI & HNO) & _).
  rewrite inf_loop_n_eq.
  rewrite <- (IFuelInflT.fuel_inf_loop _ _ _ _ HNI HNO Z_NO_FLUSH (w0W iwb enc n) m PC Hm).
  exact E.
Qed.

(** RT's run: k continuing trips to TYPE, then a starving block header. *)
Lemma s5_flush_type : forall iwb F room k q' b', iwb_zga iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud -> 0 <= room < 2 ^ 64 -> hdr_ok iwb F ->
  UB.Spec.PngModel.Inflate14.inf_iter14 k (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F room))
    (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F room)) = Some q' ->
  UB.Spec.PngModel.Inflate.q_mode q' = UB.Spec.PngModel.Inflate.M_TYPE -> UB.Spec.PngModel.Inflate.h_last
    (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q')) = 0 ->
  UB.Spec.PngModel.Inflate.inf_nb 3 (UB.Spec.PngModel.Inflate.q_br q') = UB.Spec.PngModel.Inflate.NBLeave b' ->
    ZBitsIn.br_have b' = 0 ->
  exists w', inf_loop ivar_ref Z_NO_FLUSH (w0W iwb F room) = (SLeave, wbr w' b') /\ brel (wbr w' b') b' /\ inv w' q'.
Proof.
  intros iwb F room k q' b' Hz Hb Hlen Hn Hgz HI Hm Hl Enb Hv.
  pose proof (entry_invW iwb F room Hz Hb (ltac:(lia) : zlength F < (@rt_bud rtbud_inst__)) (ltac:(lia) : 0 <= room < 2 ^ 64) Hgz) as Hinv.
  pose proof (entry_ctxW iwb F room) as Hc.
  set (fu := inf_loop_fuel (w0W iwb F room)).
  set (m := Z.of_nat k + 1 + Z.abs fu).
  destruct (iter_ok k _ _ _ q' Hc Hinv HI ltac:(rewrite Hm; discriminate) (fu + m) ltac:(unfold m; lia))
    as (w' & E' & Hi').
  destruct (loop_type_leave _ q' w' b' (fu + m - Z.of_nat k) Hc Hi' Hm Hl Enb Hv ltac:(unfold m; lia)) as (EL & Hbr).
  exists w'. split; [| split; [exact Hbr | exact Hi']].
  apply (s5_loopS iwb F room m (wbr w' b') (iwb_zga_ok iwb Hz) Hb Hlen Hn ltac:(unfold m; lia)).
  exact (eq_trans E' EL).
Qed.

(** RT's run: k continuing trips to TYPE, the fixed arm, then LEN starving on its root fetch. *)
Lemma s5_flush_len : forall iwb F room k q' q2 b', iwb_zga iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud -> 0 <= room < 2 ^ 64 -> hdr_ok iwb F ->
  UB.Spec.PngModel.Inflate14.inf_iter14 k (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F room))
    (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F room)) = Some q' ->
  UB.Spec.PngModel.Inflate.q_mode q' = UB.Spec.PngModel.Inflate.M_TYPE ->
  UB.Spec.PngModel.Inflate14.inf_step14 (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F room)) q' =
    UB.Spec.PngModel.Inflate.InfCont q2 -> UB.Spec.PngModel.Inflate.q_mode q2 = UB.Spec.PngModel.Inflate.M_LEN_ ->
  ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q2) < 6 ->
  UB.Spec.PngModel.Inflate.inf_fetch (UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.q_st q2)
    (UB.Spec.PngModel.Inflate.t_lencode (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q2))))
    (UB.Spec.PngModel.Inflate.t_lenbits (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q2)))
      (UB.Spec.PngModel.Inflate.q_br q2) = UB.Spec.PngModel.Inflate.FetchLeave b' -> ZBitsIn.br_have b' = 0 ->
  exists w2 wl, inf_loop ivar_ref Z_NO_FLUSH (w0W iwb F room) = (SLeave, wl) /\ brel wl b'
    /\ ubsan_halts.ZlibSpec.zmodel.InflateState.w_c wl = ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w2 /\
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r wl) =
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w2)
    /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r wl) =
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w2) /\ inv w2 q2 /\
      ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s wl) =
      ubsan_halts.ZlibSpec.zmodel.InflateState.LEN.
Proof.
  intros iwb F room k q' q2 b' Hz Hb Hlen Hn Hgz HI Hm Es Hm2 Hv6 Ef Hv.
  pose proof (entry_invW iwb F room Hz Hb (ltac:(lia) : zlength F < (@rt_bud rtbud_inst__)) (ltac:(lia) : 0 <= room < 2 ^ 64) Hgz) as Hinv.
  pose proof (entry_ctxW iwb F room) as Hc.
  set (fu := inf_loop_fuel (w0W iwb F room)).
  set (m := Z.of_nat k + 2 + Z.abs fu).
  destruct (iter_ok k _ _ _ q' Hc Hinv HI ltac:(rewrite Hm; discriminate) (fu + m) ltac:(unfold m; lia))
    as (w' & E' & Hi').
  destruct (loop_len_leave _ q' w' q2 b' (fu + m - Z.of_nat k) Hc Hi' Hm Es Hm2 Hv6 Ef Hv ltac:(unfold m; lia))
    as (w2 & wl & EL & Hbr & Ec & Ep & Er & Hi2 & Hml).
  exists w2, wl. split; [| split; [exact Hbr | split; [exact Ec | split; [exact Ep | split; [exact Er |
    split; [exact Hi2 | exact Hml]]]]]].
  apply (s5_loopS iwb F room m wl (iwb_zga_ok iwb Hz) Hb Hlen Hn ltac:(unfold m; lia)).
  exact (eq_trans E' EL).
Qed.

End RtBudS.
