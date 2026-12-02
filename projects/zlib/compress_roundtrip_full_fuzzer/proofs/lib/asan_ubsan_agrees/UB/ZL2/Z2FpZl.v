(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2FpZl — piece (b) of IH3 (iii), the zlib case (pc-inflate,           ;       ).
    - [dec_ref_slowS] / [dec_slowS_closed] (b5): the reference call's Z_OK or Z_BUF_ERROR answer is the slow
      call's, at a start handle (ZL2/Z1fZ5Sess.step5; the closed form plugs in the trip facts as ZL2/Z2Slow does).
    - [anchor_zl]: FLUSH_ANCHOR's two conclusions for a zlib stream, written out: the slow call on the first n
      bytes at every room from t answers Z_OK or Z_BUF_ERROR with all n bytes taken and the first t bytes of X
      out (ZL2/I3TopSZ.zi_flush_zl, then b5), and BaseD31 at 2^(iwbits iwb) (ZL2/I3TopSD.baseD_flush_zl at the
      stream's window, which iwbits iwb bounds). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ModelRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2a.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2f.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2i.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2m.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2n.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.Z5Call.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2e.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Leave.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRet.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.Z5Z1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.Z5Fin.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.Z5Close.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZLeaveUI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bCore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bZ5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bTrav.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bFinS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bZ1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2l31.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bFinS31.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bZ31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z1fFmtDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2n31.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fZ1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fFinS31.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fZ5Sess.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fZ5Z1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fInit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3Init.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3Top.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3TopSZ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3TopSD.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bComp31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.J1Frame.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.J1FrameE2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.RtGlueIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.DeclIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtInit.
Import ListNotations.
Local Open Scope Z_scope.

(** The anchor's call answer, at the reference machine and at the slow one. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition zdecS {ptr : Type} (i : istate ptr) (F x : list Z) : Prop :=
  forall Rz, zlength x <= Rz < 2 ^ 64 -> forall a : ptr * list Z, exists i1 msg rc,
    zi_step i F Rz (Some a) = (i1, zlength F, x, rc, msg) /\ (rc = Z_OK \/ rc = Z_BUF_ERROR).
Definition zsdecS' {ptr : Type} (i : istate ptr) (F x : list Z) : Prop :=
  forall Rz, zlength x <= Rz < 2 ^ 64 -> forall a : ptr * list Z, exists i1 msg rc,
    zs_step i F Rz (Some a) = (i1, zlength F, x, rc, msg) /\ (rc = Z_OK \/ rc = Z_BUF_ERROR).

Section B5.
Context {ptr : Type}.
Variable WB : Z.
Hypothesis HWB : 0 < WB <= 15.
Hypothesis LEAVE : leave_ui_stmt.
Hypothesis H_GZ : forall w, FMT w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> FMT w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> FMT w1).
Hypothesis H_PH : forall w, FMT w -> PHz w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PHz w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PHz w1).
Hypothesis H_PHC : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> FMT w -> PHC w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PHC w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PHC w1).
Hypothesis H_KEEP : forall w, FMT w -> is_wbits (w_s w) = WB ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1).

Lemma dec_ref_slowS : forall (i : istate ptr) F x, HStartF WB i -> zdecS i F x -> zsdecS' i F x.
Proof.
  intros i F x HS H Rz HRz a. destruct (H Rz HRz a) as (i1 & msg & rc & E & Hrc).
  destruct (zs_step i F Rz (Some a)) as [[[[is1 us] os] rcs] ms] eqn:Es.
  destruct (step5 WB HWB LEAVE H_GZ H_PH H_PHC H_KEEP i i F Rz (Some a) i1 (zlength F) x rc msg is1 us os rcs ms
              (Z1fZ5Z1.INV_start WB i HS) ltac:(discriminate) E Es) as [(R & E3) | (E1 & E2 & E3 & _)].
  - exfalso. unfold RCODE in R. rewrite <- E3 in R.
    destruct Hrc as [-> | ->]; destruct R as [R|[R|R]]; discriminate R.
  - subst. exists is1, ms, rcs. split; [reflexivity | exact Hrc].
Qed.
End B5.

Theorem dec_slowS_closed : forall WB, 0 < WB <= 15 -> forall (ptr : Type) (i : istate ptr) F x,
  HStartF WB i -> zdecS i F x -> zsdecS' i F x.
Proof.
  intros WB HWB ptr i F x HS Dd.
  assert (Wnz : forall w, is_wbits (w_s w) = WB -> is_wbits (w_s w) <> 0) by (intros w E; rewrite E; lia).
  assert (K : forall w, FMT w -> is_wbits (w_s w) = WB ->
                (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1)
                /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1))
    by (intros w _ E; exact (I4bTrav.KEEP_dispatch_nz Z_NO_FLUSH w (Wnz w E))).
  exact ((dec_ref_slowS (ptr := ptr)) WB HWB ZLeaveUI.leave_ui (FMT_dispatch Z_NO_FLUSH)
           (fun w _ P => PHz_dispatch Z_NO_FLUSH w P)
           (fun NI NO WN TOT0 w PI _ C => PHC_dispatchFl Z_NO_FLUSH NI NO WN TOT0 w PI C) K i F x HS Dd).
Qed.

(** ** The zlib case *)

Lemma zl_iwb : forall w iwb, J1Frame.j1_window_ok J1Frame.J1Zlib w -> RtGlueIface.rt_iwb_ok J1Frame.J1Zlib w iwb ->
  I3Init.iwbits iwb <> 0 ->
  I3Init.iwb_zga iwb /\ J1Frame.j1_weff w <= I3Init.iwbits iwb /\ (I3Init.iwrap iwb = 5 \/ I3Init.iwrap iwb = 7).
Proof.
  intros w iwb Hw Hok Hnz. pose proof (RtInit.j1_weff_range J1Frame.J1Zlib w Hw) as [Hwe _].
  unfold RtGlueIface.rt_iwb_ok in Hok.
  assert (Hb : I3Init.iwbits iwb = iwb mod 16).
  { unfold I3Init.iwbits. destruct (Z.ltb_spec iwb 0); [lia|]. destruct (Z.ltb_spec iwb 48); [| lia].
    change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. }
  assert (Hr : I3Init.iwrap iwb = iwb / 16 + 5).
  { unfold I3Init.iwrap. destruct (Z.ltb_spec iwb 0); [lia|]. rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  rewrite Hb in Hnz |- *. rewrite Hr.
  destruct Hok as [E|[E|[E|E]]].
  - subst iwb. exfalso. apply Hnz. reflexivity.
  - split; [left; unfold I3Init.iwb_zg; lia|]. split; [Z.to_euclidean_division_equations; lia | left; Z.to_euclidean_division_equations; lia].
  - subst iwb. exfalso. apply Hnz. reflexivity.
  - split; [right; unfold I3Init.iwb_auto; lia|]. split; [Z.to_euclidean_division_equations; lia | right; Z.to_euclidean_division_equations; lia].
Qed.

Lemma zl_hdr : forall w enc X iwb n, J1Frame.J1Frame J1Frame.J1Zlib w enc X -> (2 <= n)%nat ->
  (I3Init.iwrap iwb = 5 \/ I3Init.iwrap iwb = 7) -> I3Top.hdr_ok iwb (firstn n enc).
Proof.
  intros w enc X iwb n HJ Hn Hwr.
  destruct HJ as (_ & HZ). destruct HZ as (b0 & b1 & body & ad & HFr & Hb0 & Hb1 & HOK & _).
  hnf in HFr.
  assert (E0 : nth 0 (firstn n enc) 0 = b0) by (rewrite HFr; destruct n as [|[|n]]; [lia | lia | reflexivity]).
  unfold I3Top.hdr_ok. rewrite E0. split.
  - intros H6. exfalso. destruct Hwr as [E|E]; rewrite E in H6; discriminate H6.
  - intros _ H31. exfalso. rewrite H31 in HOK. destruct HOK as (H8 & _). apply Z.eqb_eq in H8. vm_compute in H8. discriminate H8.
Qed.

Theorem anchor_zl : forall (ptr : Type) (p : ptr) w enc X iwb t n,
  zlength enc <= (rt_bud - 6) -> J1Frame.J1Frame J1Frame.J1Zlib w enc X -> RtGlueIface.rt_iwb_ok J1Frame.J1Zlib w iwb ->
  I3Init.iwbits iwb <> 0 -> J1FrameE2.J1FlushPoint2 J1Frame.J1Zlib enc n (firstn t X) -> (t <= length X)%nat ->
  zsdecS' (I3Init.iW [] p iwb) (firstn n enc) (firstn t X)
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2n.BaseD (2 ^ I3Init.iwbits iwb) (I3Init.iW [] p iwb) (firstn n enc) (firstn t X).
Proof.
  intros ptr p w enc X iwb t n Hsm HJ Hok Hnz Hfp Ht.
  pose proof Hsm as Henc.
  destruct (zl_iwb w iwb (proj1 HJ) Hok Hnz) as (Hz & Hwi & Hwr).
  pose proof (RtInit.j1_weff_range J1Frame.J1Zlib w (proj1 HJ)) as [Hwe _].
  destruct Hfp as (Hn2 & B & T & m & Hbits & Hnb & j & Hj & ET).
  cbn [J1Frame.j1_hlen] in Hn2, Hbits.
  assert (Hgz : I3Top.hdr_ok iwb (firstn n enc)) by exact (zl_hdr w enc X iwb n HJ Hn2 Hwr).
  pose proof (I3Init.iwb_zga_wbits iwb Hz) as Hwb.
  split.
  - apply (dec_slowS_closed (I3Init.iwbits iwb)); [lia | exact (Z1fInit.hstartF_iW ptr [] p iwb (I3Init.iwb_zga_ok iwb Hz) Hnz)|].
    intros Rz HRz a.
    exact (I3TopSZ.zi_flush_zl w enc X iwb n B T m j (firstn t X) HJ Hok Henc Hn2 Hbits Hnb Hj ET Hz Hgz Rz HRz ptr p a).
  - assert (HDm : 2 ^ J1Frame.j1_weff w <= 2 ^ I3Init.iwbits iwb) by (apply Z.pow_le_mono_r; lia).
    intros Rz HRz. apply (I3bComp31.FutOK_mono _ _ _ _ HDm). revert Rz HRz.
    exact (I3TopSD.baseD_flush_zl w enc X iwb n B T m j (firstn t X) HJ Hok Henc Hn2 Hbits Hnb Hj ET Hz Hgz ptr p).
Qed.

End RtBudS.
