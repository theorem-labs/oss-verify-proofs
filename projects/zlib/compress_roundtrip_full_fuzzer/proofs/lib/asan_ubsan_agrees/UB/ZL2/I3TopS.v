(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I3TopS — piece (b4) of IH3 (iii), part 6a: S5's loop at the reference machine, on a flush-point
    prefix, leaves where RT's starves (pc-inflate,           ;       ). As I3Top.s5_loopW for RT's END leave:
    RT's continuing trips (BridgeW/Infl/ILoopS.iter_ok) then its starving last trip at TYPE ([loop_type_leave])
    or at LEN after the fixed arm ([loop_len_leave]); the loop's real fuel by IFuelInflT.fuel_inf_loop. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvC.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require ZBitsIn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Codec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.BridgeM Require Import IRelArr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeM.IRelInfl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.BridgeM Require Import S5IFields.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeM.IFuelInflT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeW.Infl.IInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeW.Infl.IBits.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeW.Infl.ILoopS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import UB.Spec.PngModel.Inflate14.                                    

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3Init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3Top.
Local Open Scope Z_scope.

(** The loop with the real fuel, from a leave at any fuel at least the real one. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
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
  Inflate14.inf_iter14 k (RI.inf_ctx (rt_argsW iwb F room)) (RI.inf_st0 (rt_argsW iwb F room)) = Some q' ->
  RI.q_mode q' = RI.M_TYPE -> RI.h_last (RI.s_hdr (RI.q_st q')) = 0 ->
  RI.inf_nb 3 (RI.q_br q') = RI.NBLeave b' -> RB.br_have b' = 0 ->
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
  Inflate14.inf_iter14 k (RI.inf_ctx (rt_argsW iwb F room)) (RI.inf_st0 (rt_argsW iwb F room)) = Some q' ->
  RI.q_mode q' = RI.M_TYPE ->
  Inflate14.inf_step14 (RI.inf_ctx (rt_argsW iwb F room)) q' = RI.InfCont q2 -> RI.q_mode q2 = RI.M_LEN_ ->
  RB.br_have (RI.q_br q2) < 6 ->
  RI.inf_fetch (RI.tbl_of (RI.q_st q2) (RI.t_lencode (RI.s_tab (RI.q_st q2))))
    (RI.t_lenbits (RI.s_tab (RI.q_st q2))) (RI.q_br q2) = RI.FetchLeave b' -> RB.br_have b' = 0 ->
  exists w2 wl, inf_loop ivar_ref Z_NO_FLUSH (w0W iwb F room) = (SLeave, wl) /\ brel wl b'
    /\ IS.w_c wl = IS.w_c w2 /\ IS.ir_put (IS.w_r wl) = IS.ir_put (IS.w_r w2)
    /\ IS.ir_ret (IS.w_r wl) = IS.ir_ret (IS.w_r w2) /\ inv w2 q2 /\ IS.is_mode (IS.w_s wl) = IS.LEN.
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
