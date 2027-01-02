(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [14] mmap-port            (                          ,           s1): from md5                                 ; the statements name the 1.4 inflate call ZRepro14.zr_inf_call14 (1 sites), as the 1.4 lemmas they apply do. *)
(** * ZL2.I3Junk — I3a at ANY junk: the fresh handle's one call does not read the state block's malloc junk, and
      the I3a tops at every harness windowBits (pc-inflate,           ;        I3a)

           's R2/ZJunkW argument (gz_look's handle) at the fresh handle [iW j p iwb] (ZL2/I3Init):
    - [sxW_seq]: the handles at junk [j1] and [j2] are twins under E1's [InflateIeq.SEQ] (every junk field is dead at
      HEAD with flags -1), with the same stream fields ([iW_z_junk]);
    - [zi_step_junkW]: one [zi_step] from them, at any window answer, gives the same consumed count, output, code and
      message (E1's [inflate_p_cong],        's [inflate_den_cong]), given UI at the zero-junk handle;
    - [zdecH_junk]: [zdecH (iW [] p iwb) F x -> zdecH (iW j p iwb) F x] at every harness windowBits.
    Then [i3_all]: RT's one call at RT's inflateInit2(iwb) gives [zdecH (iW j p iwb) F x] for every harness windowBits
    (zlib, gzip, raw, auto-detect), every junk [j], block [p] and pointer type. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.HarnessKit ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  ubsan_halts.ZlibSpec.zmodel.InflateInvW Core.ZlibSpec.zmodel.InflateInvCall Core.ZlibSpec.zmodel.InflateIeq
  Core.ZlibSpec.zmodel.InflateIeqApi Core.ZlibSpec.zmodel.InflateIeqHarness.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZRepro14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS Core.GzI.IRealSCong.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.ZRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.R2.ZJunkW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.R2W.ZS2n.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.I3Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.I3Top Core.ZL2.I3Raw.
Import ListNotations.
Local Open Scope Z_scope.


(** The fresh handle's state, by inflateReset's model equation (one reset, as inflateInit2 does). *)
Definition sxW (j : list Z) (iwb : Z) : inflate_state := ZJunkW.rk_upd (ZJunkW.rw_upd (initW_pre j iwb)).

Lemma wrap_preW : forall j iwb, is_wrap (initW_pre j iwb) = iwrap iwb.
Proof. reflexivity. Qed.

Section J.
Context {ptr : Type}.

Lemma iW_x : forall j (p : ptr) iwb, ii_x (iW j p iwb) = sxW j iwb.
Proof.
  intros j p iwb. unfold iW, initW.
  rewrite (ZJunkW.r_model ivar_ref (initW_pre j iwb) iz0 ZJunkW.iv_aux_ref eq_refl). cbn [ii_x fst]. reflexivity.
Qed.

Lemma iW_zr : forall j (p : ptr) iwb, ii_z (iW j p iwb) = ZJunkW.zrk (initW_pre j iwb) iz0.
Proof.
  intros j p iwb. unfold iW, initW.
  rewrite (ZJunkW.r_model ivar_ref (initW_pre j iwb) iz0 ZJunkW.iv_aux_ref eq_refl). cbn [ii_z fst snd]. reflexivity.
Qed.

Lemma iW_z_junk : forall j (p : ptr) iwb, ii_z (iW j p iwb) = ii_z (iW [] p iwb).
Proof. intros j p iwb. rewrite !iW_zr. unfold ZJunkW.zrk. cbv zeta. rewrite !wrap_preW. reflexivity. Qed.

Lemma s0W_sxW : forall iwb, Core.ZL2.I3Top.s0W iwb = sxW [] iwb.
Proof.
  intros iwb. unfold Core.ZL2.I3Top.s0W, initW.
  rewrite (ZJunkW.r_model ivar_ref (initW_pre [] iwb) iz0 ZJunkW.iv_aux_ref eq_refl). cbn [fst]. reflexivity.
Qed.

(** The twins: at HEAD with flags -1 every junk field is dead. *)
Lemma sxW_seq : forall j1 j2 iwb, iwb_ok iwb -> SEQ (sxW j1 iwb) (sxW j2 iwb).
Proof.
  intros j1 j2 iwb Hk. pose proof (iwb_ok_wbits iwb Hk) as Hwb. unfold SEQ, SEQX, icoreq, WDW, sxW, ZJunkW.rk_upd,
    ZJunkW.rw_upd, initW_pre, iinit_pre.
  cbn -[init_u32 init_u64 init_u16 iarr_u16_of iarr_u32_of swrap32 Z.pow Z.le Z.lt arr_len arr_get arr_make order_a
        iwrap iwbits].
  repeat match goal with |- _ /\ _ => split end.
  all: try reflexivity.
  all: try (intros X; discriminate X).
  all: try (unfold iarr_u16_of, iarr_u32_of; rewrite !arr_len_init; reflexivity).
  all: try (intros; exfalso; lia).
  all: try lia.
  all: try (rewrite arr_len_make; lia).
  all: try (left; reflexivity).
Qed.

Lemma iW_seq : forall j (p : ptr) iwb, iwb_ok iwb -> SEQ (ii_x (iW [] p iwb)) (ii_x (iW j p iwb)).
Proof. intros j p iwb Hk. rewrite !iW_x. apply sxW_seq. exact Hk. Qed.

Lemma iW_wcl : forall (p : ptr) iwb, iwb_ok iwb -> WCL (ii_x (iW [] p iwb)).
Proof. intros p iwb Hk. rewrite iW_x, <- s0W_sxW. exact (Core.ZL2.I3Top.WCL_s0W iwb Hk). Qed.

Lemma iW_ui : forall (p : ptr) iwb, iwb_ok iwb -> UI (ii_x (iW [] p iwb)).
Proof. intros p iwb Hk. rewrite iW_x, <- s0W_sxW. exact (Core.ZL2.I3Top.UI_s0W iwb Hk). Qed.

Lemma iW_zcall_ok : forall j (p : ptr) iwb inb ao, iwb_ok iwb -> izc_ok inb ao = true ->
  zcall_ok (izc (iW j p iwb) inb ao).
Proof.
  intros j p iwb inb ao Hk H.
  assert (Hadl : 0 <= (if iwrap iwb =? 0 then 0 else Z.land (iwrap iwb) 1) <= 1).
  { destruct (iwb_ok_wrap iwb Hk) as [E|[E|[E|E]]]; rewrite E; vm_compute; split; discriminate. }
  apply ZJunkW.izc_zcall_ok; [exact H| | | |]; rewrite iW_z;
    cbn [zs_set_adler iz0 zs_total_in zs_total_out zs_adler zs_data_type]; lia.
Qed.

(** One call from the fresh handle at junk [j] and at no junk, at any window answer. *)
Theorem zi_step_junkW : forall j (p : ptr) iwb inb ao a, iwb_ok iwb ->
  ZJunkW.zres (zi_step (iW j p iwb) inb ao a) = ZJunkW.zres (zi_step (iW [] p iwb) inb ao a).
Proof.
  intros j p iwb inb ao a Hk.
  unfold zi_step. cbv zeta.
  (* irep14: close the error branch by projecting first; reflexivity alone compares the two zeroed handles *)
  destruct (izc_ok inb ao) eqn:Hok; cbn [negb]; [| cbn [ZJunkW.zres]; reflexivity].
  set (s1 := ii_x (iW [] p iwb)). set (s2 := ii_x (iW j p iwb)).
  assert (SQ : SEQ s1 s2) by (apply iW_seq; exact Hk).
  assert (WC : WCL s1) by (apply iW_wcl; exact Hk).
  assert (U : UI s1) by (apply iW_ui; exact Hk).
  assert (Ez : izc (iW j p iwb) inb ao = izc (iW [] p iwb) inb ao) by (unfold izc; rewrite iW_z_junk; reflexivity).
  rewrite Ez. set (zc := izc (iW [] p iwb) inb ao).
  assert (ZC : zcall_ok zc) by (apply iW_zcall_ok; [exact Hk | exact Hok]).
  pose proof (ZJunkW.zc_dt_self zc) as Edt. set (d := zs_data_type (zc_strm zc)) in Edt.
  rewrite (iW_w j p iwb), (iW_w [] p iwb).
  pose proof (inflate_p_cong ZJunkW.hnone ZJunkW.hnone 6 s1 s2 zc d Z_NO_FLUSH (ZJunkW.hq_refl _) U ZC WC SQ) as [E0
    R0].
  rewrite ZJunkW.hans_none, Edt in E0, R0.
  rewrite E0.
  destruct (snd (inflate_p ivar_ref None s1 zc Z_NO_FLUSH)) as [n|].
  - destruct a as [[pw jw]|].
    + pose proof (inflate_p_cong (ZJunkW.hwin (jorc jw)) (ZJunkW.hwin (jorc jw)) 6 s1 s2 zc d Z_NO_FLUSH (ZJunkW.hq_refl
      _)
                    U ZC WC SQ) as [_ [R1 _]].
      rewrite ZJunkW.hans_win, Edt in R1.
      exact (ZJunkW.ifin_zres (iW [] p iwb) (iW j p iwb) (Some pw) (Some pw) _ _ R1).
    + pose proof (inflate_den_cong s1 s2 zc d Z_NO_FLUSH U ZC WC SQ) as [RD _].
      rewrite Edt in RD.
      exact (ZJunkW.ifin_zres (iW [] p iwb) (iW j p iwb) None None _ _ RD).
  - destruct R0 as [R0 _].
    exact (ZJunkW.ifin_zres (iW [] p iwb) (iW j p iwb) None None _ _ R0).
Qed.

Theorem zdecH_junk : forall j (p : ptr) iwb F x, iwb_ok iwb ->
  Core.R2W.ZS2n.zdecH (iW [] p iwb) F x -> Core.R2W.ZS2n.zdecH (iW j p iwb) F x.
Proof.
  intros j p iwb F x Hk H a. destruct (H a) as (i1 & msg & E).
  pose proof (zi_step_junkW j p iwb F (zlength x) (Some a) Hk) as Ej. rewrite E in Ej. unfold ZJunkW.zres at 2 in Ej.
  destruct (zi_step (iW j p iwb) F (zlength x) (Some a)) as [[[[i2 u2] o2] c2] m2] eqn:E2.
  cbn in Ej. injection Ej as -> -> -> ->. exists i2, msg. reflexivity.
Qed.

End J.

(* ------------------------------------------------------------------------- *)
(* I3a at every harness windowBits, every junk                               *)
(* ------------------------------------------------------------------------- *)

(** RT's one inflate call at RT's inflateInit2(iwb) gives the zmodel's one call at the fresh handle inflateInit2(iwb),
    for every harness windowBits (zlib 0 / 8..15, gzip 16 / 24..31, raw -15..-8, auto-detect 32 / 40..47), every
    junk in the state block, every block and pointer type.  [hdr_ok]: at gzip, F[2] = 8 and F[3] = 0; at
    auto-detect, the same when F opens with the gzip magic; nothing at zlib and raw. *)
Theorem i3_all : forall iwb F x s' z', iwb_ok iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F + 4 < 2 ^ 32 -> 0 <= zlength x < 2 ^ 31 ->
  Core.ZL2.I3Top.hdr_ok iwb F ->
  ZRepro14.zr_inf_call14 0 (Core.ZL2.I3Top.rt_stW iwb) (Core.ZL2.I3Top.rt_zW iwb) F (zlength x)
    = Some (Base.Z_STREAM_END, zlength F, s', z', x) ->
  forall (ptr : Type) (j : list Z) (p : ptr), Core.R2W.ZS2n.zdecH (iW j p iwb) F x.
Proof.
  intros iwb F x s' z' Hk Hb HF4 Hx Hh E ptr j p.
  apply (zdecH_junk j p iwb F x Hk).
  destruct Hk as [Hz | [Hr | Ha]].
  - exact (Core.ZL2.I3Top.i3_zga_zero iwb F x s' z' (or_introl Hz) Hb HF4 Hx Hh E ptr p).
  - exact (I3Raw.i3_raw_zero iwb F x s' z' Hr Hb HF4 Hx E ptr p).
  - exact (Core.ZL2.I3Top.i3_zga_zero iwb F x s' z' (or_intror Ha) Hb HF4 Hx Hh E ptr p).
Qed.
