(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* [14] mmap-port            (                          ): from md5                                 ; the local assert HR names Inflate14.inf_iter14, as        's 1.4 RtTopPG / RtTopPR state their runs (1 site(s)). *)
(** * ZL2.Z2FpGz — piece (b) of IH3 (iii), the gzip case (pc-inflate,           ;       ). [anchor_gz]: FLUSH_ANCHOR's
    two conclusions for a gzip stream (written out as in ZL2/Z2FpZl), from RT's run up to the stall
    (I3bL1/RtTopPG) through ZL2/I3TopSGen, and b5 (ZL2/Z2FpZl.dec_slowS_closed). *)

From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3Top.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.UB.ZL2.I3TopSGen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.UB.ZL2.Z2FpZl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I4bS2l31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bComp31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.Z1fInit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.J1Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.J1FrameE2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.RtGlueIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.RtGlueJ1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.I3bL1.RtInit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.UB.I3bL1.RtTopPG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.I3bL1.RtHeadG.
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

Lemma gz_iwb : forall w iwb, J1Frame.j1_window_ok J1Frame.J1Gzip w -> RtGlueIface.rt_iwb_ok J1Frame.J1Gzip w iwb ->
  I3Init.iwbits iwb <> 0 ->
  I3Init.iwb_zga iwb /\ J1Frame.j1_weff w <= I3Init.iwbits iwb /\ (I3Init.iwrap iwb = 6 \/ I3Init.iwrap iwb = 7).
Proof.
  intros w iwb Hw Hok Hnz. cbn [J1Frame.j1_window_ok] in Hw.
  assert (Hwe : J1Frame.j1_weff w = w) by (unfold J1Frame.j1_weff; destruct (Z.eqb_spec w 8); lia).
  rewrite Hwe. unfold RtGlueIface.rt_iwb_ok in Hok.
  assert (Hb : I3Init.iwbits iwb = iwb mod 16).
  { unfold I3Init.iwbits. destruct (Z.ltb_spec iwb 0); [lia|]. destruct (Z.ltb_spec iwb 48); [| lia].
    change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. }
  assert (Hr : I3Init.iwrap iwb = iwb / 16 + 5).
  { unfold I3Init.iwrap. destruct (Z.ltb_spec iwb 0); [lia|]. rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  rewrite Hb in Hnz |- *. rewrite Hr.
  destruct Hok as [E|[E|[E|E]]].
  - subst iwb. exfalso. apply Hnz. reflexivity.
  - split; [left; unfold I3Init.iwb_zg; Z.to_euclidean_division_equations; lia|]. split; [Z.to_euclidean_division_equations; lia | left; Z.to_euclidean_division_equations; lia].
  - subst iwb. exfalso. apply Hnz. reflexivity.
  - split; [right; unfold I3Init.iwb_auto; Z.to_euclidean_division_equations; lia|]. split; [Z.to_euclidean_division_equations; lia | right; Z.to_euclidean_division_equations; lia].
Qed.

Lemma gz_hdr : forall w enc X iwb n, J1Frame.J1Frame J1Frame.J1Gzip w enc X -> (10 <= n)%nat ->
  I3Top.hdr_ok iwb (firstn n enc).
Proof.
  intros w enc X iwb n HJ Hn.
  destruct HJ as (_ & HZ). destruct HZ as (hd & body & HFr & _).
  assert (E : exists r, firstn n enc = [31; 139; 8; 0] ++ r).
  { rewrite HFr. destruct n as [|[|[|[|n]]]]; [lia..|]. eexists. cbn. reflexivity. }
  destruct E as (r & Er). rewrite Er. unfold I3Top.hdr_ok. cbn [nth app].
  split; [intros _; split; reflexivity|]. intros _ _ _. split; reflexivity.
Qed.

Theorem anchor_gz : forall (ptr : Type) (p : ptr) w enc X iwb t n,
  zlength enc <= (rt_bud - 6) -> J1Frame.J1Frame J1Frame.J1Gzip w enc X -> RtGlueIface.rt_iwb_ok J1Frame.J1Gzip w iwb ->
  I3Init.iwbits iwb <> 0 -> J1FrameE2.J1FlushPoint2 J1Frame.J1Gzip enc n (firstn t X) -> (t <= length X)%nat ->
  Z2FpZl.zsdecS' (I3Init.iW [] p iwb) (firstn n enc) (firstn t X)
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2n.BaseD (2 ^ I3Init.iwbits iwb) (I3Init.iW
    [] p iwb) (firstn n enc) (firstn t X).
Proof.
  intros ptr p w enc X iwb t n Hsm HJ Hok Hnz Hfp Ht.
  pose proof Hsm as Henc.
  destruct (gz_iwb w iwb (proj1 HJ) Hok Hnz) as (Hz & Hwi & Hwr).
  pose proof (RtInit.j1_weff_range J1Frame.J1Gzip w (proj1 HJ)) as [Hwe _].
  destruct Hfp as (Hn10 & B & T & m & Hbits & Hnb & j & Hj & ET).
  cbn [J1Frame.j1_hlen] in Hn10, Hbits.
  set (F := firstn n enc) in *.
  assert (Hgz : I3Top.hdr_ok iwb F) by exact (gz_hdr w enc X iwb n HJ Hn10).
  pose proof (RtGlueJ1.j1_frame_bytes _ w enc X HJ) as HbE.
  assert (Hb : Forall (fun b => 0 <= b < 256) F).
  { unfold F. pose proof HbE as HB2. rewrite <- (firstn_skipn n enc) in HB2.
    apply Forall_app in HB2 as [HB3 _]. exact HB3. }
  assert (HFl : zlength F <= zlength enc) by (unfold F, zlength; rewrite length_firstn; lia).
  assert (HF4 : zlength F + 4 < rt_bud) by lia.
  pose proof (I3Init.iwb_zga_wbits iwb Hz) as Hwb.
  set (Xk := firstn t X) in *.
  assert (HR : forall room, zlength Xk <= room < 2 ^ 64 -> exists k q' j',
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.Spec.PngModel.Inflate14.inf_iter14 k
       (UB.Spec.PngModel.Inflate.inf_ctx (I3Top.rt_argsW iwb F room)) (UB.Spec.PngModel.Inflate.inf_st0 (I3Top.rt_argsW
       iwb F room)) = Some q'
     /\ UB.Spec.PngModel.Inflate.h_mode (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q')) =
       UB.Spec.PngModel.Inflate.M_TYPE /\ UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr
       (UB.Spec.PngModel.Inflate.q_st q')) = 0
     /\ ZBitsIn.br_wf (UB.Spec.PngModel.Inflate.q_br q') /\ ZReproQ6A.br_stream (UB.Spec.PngModel.Inflate.q_br q') =
       firstn j' J1FrameE2.mark /\ (j' <= 9)%nat
     /\ UB.Spec.PngModel.Inflate.ob_slice (UB.Spec.PngModel.Inflate.q_ob q') 0 (UB.Spec.PngModel.Inflate.o_put
       (UB.Spec.PngModel.Inflate.q_ob q')) = Xk /\ UB.Spec.PngModel.Inflate.q_ret q' = Base.Z_OK
     /\ RtEntry.RtDistW2 (2 ^ J1Frame.j1_weff w) (UB.Spec.PngModel.Inflate.inf_ctx (I3Top.rt_argsW iwb F room))
          (UB.Spec.PngModel.Inflate.inf_st0 (I3Top.rt_argsW iwb F room))).
  { intros room Hroom. exact (RtTopPG.rt_flush_gz_run w enc X iwb n B T m j Xk HJ Hok Henc Hn10 Hbits Hnb Hj ET room Hroom). }
  split.
  - apply (Z2FpZl.dec_slowS_closed (I3Init.iwbits iwb));
      [lia | exact (Z1fInit.hstartF_iW ptr [] p iwb (I3Init.iwb_zga_ok iwb Hz) Hnz)|].
    intros Rz HRz a. destruct (HR Rz HRz) as (k & q' & j' & HI & Hm & Hl & Hwf & Hs & Hj' & Hx & Hr & _).
    eapply I3TopSGen.zi_flush_gen; eassumption.
  - assert (HDm : 2 ^ J1Frame.j1_weff w <= 2 ^ I3Init.iwbits iwb) by (apply Z.pow_le_mono_r; lia).
    intros Rz HRz. apply (I3bComp31.FutOK_mono _ _ _ _ HDm). revert Rz HRz.
    apply (I3TopSGen.baseD_flush_gen ptr p iwb F Xk (2 ^ J1Frame.j1_weff w) Hz Hb HF4 Hgz ltac:(apply Z.pow_nonneg; lia) HR).
Qed.

End RtBudS.
