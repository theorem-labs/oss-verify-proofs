(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                         (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * BridgeW.Infl.IArmLenL — piece (b4) of IH3 (iii), part 4: LEN in lockstep when RT's slow-path root fetch
    starves (pc-inflate,           ;       ). BridgeW/Infl/IArmLen.arm_LEN_ok discharges RT's Z_OK leave as
    vacuous; here S5 leaves too: at S5's state with back := 0 and RT's reader; registers other than the reader's,
    the call fields and the return code are S5's own. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLitKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLenDec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLenExt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBitsL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBitsL2.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma arm_LEN_leave : forall w q b', inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LEN ->
  ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q) < 6 ->
  UB.Spec.PngModel.Inflate.inf_fetch (UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.q_st q)
    (UB.Spec.PngModel.Inflate.t_lencode (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q))))
    (UB.Spec.PngModel.Inflate.t_lenbits (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q)))
    (UB.Spec.PngModel.Inflate.q_br q) = UB.Spec.PngModel.Inflate.FetchLeave b' -> ZBitsIn.br_have b' = 0 ->
  InflateArmsU.arm_LEN ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref w =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave (wbr (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_back (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) 0)) b')
  /\ brel (wbr (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_back
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) 0)) b') b'.
Proof.
  intros w q b' [H Ht] Hmode Hv6 Ef Hv.
  unfold imode in Ht. rewrite Hmode in Ht.
  pose proof (icore_regs w q H) as (Hput & Hleft & Hhave & _ & Hp0 & Hl0 & H31 & _).
  pose proof (icore_tab w q H) as (Hlb & _).
  set (W0 := ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_back
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) 0)).
  assert (Htv : tview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
    W0) (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)))
                      (UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.q_st q)
                        (UB.Spec.PngModel.Inflate.t_lencode (UB.Spec.PngModel.Inflate.s_tab
                        (UB.Spec.PngModel.Inflate.q_st q))))
                      (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
                        w)) KLens).
  { unfold W0. rewrite (code_at_codes (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) by (autorewrite with s5w
    s5i_back; reflexivity).
    exact (proj1 Ht). }
  rewrite <- Hlb in Ef.
  destruct (decode1_sim_leave W0 (UB.Spec.PngModel.Inflate.q_br q) b'
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) _
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) KLens
              (icore_brel w q H) Htv Ef Hv) as (E1 & Hb1).
  split; [| exact Hb1].
  rewrite arm_LEN_eq. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.gr].
  rewrite Hhave, Hleft. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.iv_fast
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref andb].
  rewrite (proj2 (Z.leb_gt 6 _) Hv6). cbn [andb].
  rewrite abind_setback. cbv beta. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind
    ubsan_halts.ZlibSpec.zmodel.InflateState.gs].
  autorewrite with s5w s5i_back.
  fold W0. unfold dseq. unfold ubsan_halts.ZlibSpec.zmodel.InflateState.abind at 1. rewrite E1. reflexivity.
Qed.

End RtBudS.
