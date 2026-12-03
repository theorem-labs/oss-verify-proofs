(*                           (B 1.4,           s2: RtC2ToutB is        's, with               's ASan cure): the
   cured ASan 1.4 RtC2Tout (a771fc67, a21's w14a23rw; 4 s) at the B link module, RtC2Link -> RtC2LinkB, nothing else.
   b8's RtC2ToutB (e8fb1a40) is the 1.3.1 carry: it hands OS.rtout_deflate the 1.3.1 call and so hangs converting
   the two deflates (1800 s in b7 and b8); here rtout_deflate131 (D4d14Twin.tw14c) gives the 1.3.1 form, as in ASan. *)
(** * ZL2W.RtC2Tout — two model facts of compress2 one deflate call (              ,           ; FUZZJ share (B)).  NEW.
    - [c2_t0_tout]: the call from compress2 fresh state [RtC2Link.c2_t0] leaves total_out = the output length (mod
      2^64), by M0J.DOutStmt.rtout_deflate (rkI and GW hold at the fresh state, whatever the input and room);
    - [c2_dend_ne]: deflateEnd after it answers no Z_STREAM_ERROR (pc-inflate RtDendAXJK.dend_rc_AX, its first half:
      deflateStateCheck passes by DRebaseFaces.dm0w_inv).
    ASan 1.4 edition (              ,           ): M0J.DOutStmt.rtout_deflate now takes the 1.4 call
    (RtDeflate14.deflate,         [fb14]).  Handing it the 1.3.1 call made Rocq try to convert the two deflates
    (a17: killed at the 1800 s cap).  [rtout_deflate131] gives the 1.3.1 form from it by D4d14Twin.tw14c: off the
    arm the two calls agree; on the arm the 1.4 state is the 1.3.1 state with only last_flush changed.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)
From Stdlib Require Import ZArith List Lia Bool.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel.Deflate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel.Chunk.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D4dLoop OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D4dRank OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D4dCall OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D4dStored.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DOutStmt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtC2LinkB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D4d14 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D4d14Twin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtDeflate14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZApi OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZInst.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZApiInst OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.HarnessSmall OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflateRel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseFaces.
Open Scope Z_scope.
Module LK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtC2LinkB.
Module D4L := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D4dLoop.
Module DH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt.
Module PD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel.Deflate.
Module OS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DOutStmt.
Module SZA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZApi.
Module ZIn := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZInst.
Module ZAI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZApiInst.
Module HSm := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.HarnessSmall.
Module DRel := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflateRel.
Module M0W := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt.
Module M0F := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseFaces.

Lemma c2_t0_rk : forall lv X b, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D4dRank.rkI (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.next_call_rt (LK.c2_t0 lv) X b).
Proof. intros lv X b. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D4dRank.rkI. cbn. lia. Qed.

Lemma c2_t0_gw : forall lv X b, -1 <= lv <= 9 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D4dCall.GW (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.next_call_rt (LK.c2_t0 lv) X b).
Proof.
  intros lv X b Hl. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D4dCall.GW, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D4dStored.SV.
  cbn. change (Z.shiftl 1 15) with 32768. change (Z.shiftl 1 (8 + 6)) with 16384. lia.
Qed.

(** the 1.3.1 form of [OS.rtout_deflate] (which takes the 1.4 call) *)
Lemma rtout_deflate131 : forall f t0 c t1,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D4dRank.rkI t0 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D4dCall.GW t0 ->
  0 <= PD.zs_availout (PD.d_strm t0) -> PD.deflate f t0 = PD.DfRet c t1 -> OS.rtout t0 -> OS.rtout t1.
Proof.
  intros f t0 c t1 Hi Hg Ha E H.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D4d14Twin.tw14c f t0) as [Eq | (_ & t2 & lf & E1 & E2 & _)].
  - apply (OS.rtout_deflate f t0 c t1 Hi Hg Ha); [| exact H].
    rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtDeflate14.deflate_tw, Eq. exact E.
  - rewrite E in E1. injection E1 as _ Et. subst t2.
    pose proof (OS.rtout_deflate f t0 _ _ Hi Hg Ha
      (eq_trans (f_equal (fun g => g f t0) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtDeflate14.deflate_tw) E2) H) as R.
    unfold OS.rtout in R |- *. exact R.
Qed.

Lemma c2_t0_tout : forall lv X b c t1 used made, -1 <= lv <= 9 -> 0 <= b ->
  D4L.rt_dcall (LK.c2_t0 lv) X b 4 = (c, t1, used, made) -> DH.rt_dtout t1 = Prelim.zlength made mod 2 ^ 64.
Proof.
  intros lv X b c t1 used made Hl Hb E. unfold D4L.rt_dcall in E.
  destruct (PD.deflate 4 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.next_call_rt (LK.c2_t0 lv) X b)) as [c2 t2|] eqn:Ed.
  - injection E as _ <- _ Em.
    pose proof (rtout_deflate131 4 _ c2 t2 (c2_t0_rk lv X b) (c2_t0_gw lv X b Hl) ltac:(cbn; lia) Ed eq_refl) as RO.
    unfold OS.rtout in RO. unfold DH.rt_dtout. rewrite RO. subst made.
    unfold LK.c2_t0. cbn [PD.deflate_reset PD.zs_out PD.d_strm length skipn].
    reflexivity.
  - injection E as _ <- _ <-. reflexivity.
Qed.

#[local] Transparent ZIn.the_zapi.

Lemma c2_dend_ne : forall (sa : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.deflate_state)
    (z : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zstrm) (t : PD.DSt), M0W.dm0w sa t ->
  SZA.d_end ZIn.the_zapi (ZAI.mkDZ sa z) <> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.Z_STREAM_ERROR.
Proof.
  intros sa z t H.
  pose proof (M0F.dm0w_inv sa t H) as ((DDs & _) & _). destruct DDs as (DW & _).
  pose proof (DRel.df_status _ DW) as CHK.
  cbv [SZA.d_end ZIn.the_zapi ZAI.zinst]. cbn [ZAI.dz_s]. unfold HSm.dend_rc. rewrite CHK.
  destruct (Z.eqb _ _); discriminate.
Qed.
