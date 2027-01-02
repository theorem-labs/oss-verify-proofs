(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* [14] mmap-port            (                          ): from md5                                 ; the local assert HR names Inflate14.inf_iter14, as        's 1.4 RtTopPG / RtTopPR state their runs (1 site(s)). *)
(** * ZL2.Z2FpRw — piece (b) of IH3 (iii), the raw case (pc-inflate,           ;       ). [anchor_raw]: FLUSH_ANCHOR's
    two conclusions for a raw stream (written out as in ZL2/Z2FpZl), from RT's run up to the stall (I3bL1/RtTopPR)
    through ZL2/I3TopSRb, and b5 (ZL2/Z2FpZl.dec_slowS_closed). *)

From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3Top.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.UB.ZL2.I3TopSRb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.UB.ZL2.Z2FpZl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I4bS2l31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bComp31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.Z1fInit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.J1Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.J1FrameE2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.RtGlueIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.RtGlueJ1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.I3bL1.RtInit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.UB.I3bL1.RtTopPR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.I3bL1.RtEntry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZReproQ6A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate14.   (* [14] *)
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma raw_iwb : forall w iwb, J1Frame.j1_window_ok J1Frame.J1Raw w -> RtGlueIface.rt_iwb_ok J1Frame.J1Raw w iwb ->
  I3Init.iwb_raw iwb /\ J1Frame.j1_weff w <= I3Init.iwbits iwb.
Proof.
  intros w iwb Hw Hok. cbn [J1Frame.j1_window_ok] in Hw. unfold RtGlueIface.rt_iwb_ok in Hok.
  assert (Hwe : J1Frame.j1_weff w = w) by (unfold J1Frame.j1_weff; destruct (Z.eqb_spec w 8); lia).
  assert (Hb : I3Init.iwbits iwb = - iwb) by (unfold I3Init.iwbits; destruct (Z.ltb_spec iwb 0); [reflexivity | lia]).
  rewrite Hwe, Hb. split; [unfold I3Init.iwb_raw; lia | lia].
Qed.

Theorem anchor_raw : forall (ptr : Type) (p : ptr) w enc X iwb t n,
  zlength enc <= (rt_bud - 6) -> J1Frame.J1Frame J1Frame.J1Raw w enc X -> RtGlueIface.rt_iwb_ok J1Frame.J1Raw w iwb ->
  I3Init.iwbits iwb <> 0 -> J1FrameE2.J1FlushPoint2 J1Frame.J1Raw enc n (firstn t X) -> (t <= length X)%nat ->
  Z2FpZl.zsdecS' (I3Init.iW [] p iwb) (firstn n enc) (firstn t X)
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2n.BaseD (2 ^ I3Init.iwbits iwb) (I3Init.iW
    [] p iwb) (firstn n enc) (firstn t X).
Proof.
  intros ptr p w enc X iwb t n Hsm HJ Hok Hnz Hfp Ht.
  pose proof Hsm as Henc.
  destruct (raw_iwb w iwb (proj1 HJ) Hok) as (Hr & Hwi).
  assert (Hk : I3Init.iwb_ok iwb) by (right; left; exact Hr).
  pose proof (RtInit.j1_weff_range J1Frame.J1Raw w (proj1 HJ)) as [Hwe _].
  destruct Hfp as (_ & B & T & m & Hbits0 & Hnb & j & Hj & ET).
  assert (Hbits : Bits.bytes_bits (firstn n enc) = B ++ T)
    by (cbn [J1Frame.j1_hlen skipn] in Hbits0; rewrite Nat.sub_0_r in Hbits0; exact Hbits0).
  set (F := firstn n enc) in *.
  pose proof (RtGlueJ1.j1_frame_bytes _ w enc X HJ) as HbE.
  assert (Hb : Forall (fun b => 0 <= b < 256) F).
  { unfold F. pose proof HbE as HB2. rewrite <- (firstn_skipn n enc) in HB2.
    apply Forall_app in HB2 as [HB3 _]. exact HB3. }
  assert (HFl : zlength F <= zlength enc) by (unfold F, zlength; rewrite length_firstn; lia).
  assert (HF4 : zlength F + 4 < rt_bud) by lia.
  assert (Hwb : 8 <= I3Init.iwbits iwb <= 15).
  { unfold I3Init.iwb_raw in Hr. unfold I3Init.iwbits. destruct (Z.ltb_spec iwb 0); lia. }
  set (Xk := firstn t X) in *.
  assert (HR : forall room, zlength Xk <= room < 2 ^ 64 -> exists k q' j',
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.Spec.PngModel.Inflate14.inf_iter14 k
       (UB.Spec.PngModel.Inflate.inf_ctx (I3Top.rt_argsW iwb F room))
       (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.inf_st0 (I3Top.rt_argsW iwb F room))
         UB.Spec.PngModel.Inflate.M_TYPEDO) = Some q'
     /\ (UB.Spec.PngModel.Inflate.h_mode (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q')) =
       UB.Spec.PngModel.Inflate.M_TYPE \/ UB.Spec.PngModel.Inflate.h_mode (UB.Spec.PngModel.Inflate.s_hdr
       (UB.Spec.PngModel.Inflate.q_st q')) = UB.Spec.PngModel.Inflate.M_TYPEDO)
     /\ UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q')) = 0
     /\ ZBitsIn.br_wf (UB.Spec.PngModel.Inflate.q_br q') /\ ZReproQ6A.br_stream (UB.Spec.PngModel.Inflate.q_br q') =
       firstn j' J1FrameE2.mark /\ (j' <= 9)%nat
     /\ UB.Spec.PngModel.Inflate.ob_slice (UB.Spec.PngModel.Inflate.q_ob q') 0 (UB.Spec.PngModel.Inflate.o_put
       (UB.Spec.PngModel.Inflate.q_ob q')) = Xk /\ UB.Spec.PngModel.Inflate.q_ret q' = Base.Z_OK
     /\ RtEntry.RtDistW2 (2 ^ J1Frame.j1_weff w) (UB.Spec.PngModel.Inflate.inf_ctx (I3Top.rt_argsW iwb F room))
          (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.inf_st0 (I3Top.rt_argsW iwb F room))
            UB.Spec.PngModel.Inflate.M_TYPEDO)).
  { intros room Hroom. exact (RtTopPR.rt_flush_raw_run w enc X iwb n B T m j Xk HJ Hok Henc Hbits Hnb Hj ET room Hroom). }
  split.
  - apply (Z2FpZl.dec_slowS_closed (I3Init.iwbits iwb)); [lia | exact (Z1fInit.hstartF_iW ptr [] p iwb Hk Hnz)|].
    intros Rz HRz a. destruct (HR Rz HRz) as (k & q' & j' & HI & Hm & Hl & Hwf & Hs & Hj' & Hx & Hr0 & _).
    exact (I3TopSRb.zi_flush_raw iwb F Rz k q' j' Xk Hr Hb HF4 HRz HI Hm Hl Hwf Hs Hj' Hx Hr0 ptr p a).
  - assert (HDm : 2 ^ J1Frame.j1_weff w <= 2 ^ I3Init.iwbits iwb) by (apply Z.pow_le_mono_r; lia).
    intros Rz HRz. apply (I3bComp31.FutOK_mono _ _ _ _ HDm). revert Rz HRz.
    exact (I3TopSRb.baseD_flush_raw ptr p iwb F Xk (2 ^ J1Frame.j1_weff w) Hr Hb HF4 ltac:(apply Z.pow_nonneg; lia) HR).
Qed.

End RtBudS.
