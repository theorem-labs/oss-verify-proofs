(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2Glue — from RtGlueIface's inflate sessions to Z1's (pc-inflate,           ;        plain tops). NEW.

    - the frame's settings: [rt_iwb_ok_ok] (the harness's windowBits are I3Init.iwb_ok ones), [weff_le_iwbits]
      (a nonzero window is at least the stream's), [hdr_ok_of_J1] (I3Top's header premise from the frame);
    - the sessions: [irun_zrun] (RtGlueIface.irun at ZL2/Z2Inst.zo2 is I4bRun.zrun at the reference variant, the
      window granted, codes read off the observations), [ifed_zfed]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.RtLoop
  Core.ZL2.RtGlueIface Core.ZL2.DhRt Core.ZL2.I3Init Core.ZL2.I3Top Core.ZL2.I4bRun NoAsan.ZL2.Z2Inst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.DeclIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The frame's settings *)

Lemma weff_rng : forall f w, j1_window_ok f w -> 9 <= j1_weff w <= 15 /\ (f <> J1Zlib -> j1_weff w = w).
Proof.
  intros f w H. unfold j1_weff.
  destruct f; cbn [j1_window_ok] in H; destruct (Z.eqb_spec w 8); split; try lia;
    intros X; try (exfalso; apply X; reflexivity); lia.
Qed.

Lemma rt_iwb_ok_ok : forall f w iwb, j1_window_ok f w -> rt_iwb_ok f w iwb -> iwb_ok iwb.
Proof.
  intros f w iwb Hw H. destruct (weff_rng f w Hw) as (We & We2).
  unfold iwb_ok, iwb_zg, iwb_raw, iwb_auto.
  destruct f; cbn [rt_iwb_ok j1_window_ok] in H, Hw; lia.
Qed.

Lemma iwbits_pos : forall iwb, 0 <= iwb < 48 -> iwbits iwb = iwb mod 16.
Proof.
  intros iwb H. unfold iwbits. destruct (Z.ltb_spec iwb 0); [lia|]. destruct (Z.ltb_spec iwb 48); [|lia].
  change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma iwbits_neg : forall iwb, iwb < 0 -> iwbits iwb = - iwb.
Proof. intros iwb H. unfold iwbits. destruct (Z.ltb_spec iwb 0); [reflexivity | lia]. Qed.

Lemma weff_le_iwbits : forall f w iwb, j1_window_ok f w -> rt_iwb_ok f w iwb -> iwbits iwb <> 0 ->
  0 <= j1_weff w <= iwbits iwb /\ 0 < iwbits iwb <= 15.
Proof.
  intros f w iwb Hw H Hnz. destruct (weff_rng f w Hw) as (We & We2).
  destruct (Z.ltb_spec iwb 0) as [Hn | Hn].
  - rewrite (iwbits_neg iwb Hn) in *.
    destruct f; cbn [rt_iwb_ok j1_window_ok] in H, Hw; [specialize (We2 ltac:(discriminate)); lia | lia | lia].
  - assert (H48 : iwb < 48) by (destruct f; cbn [rt_iwb_ok j1_window_ok] in H, Hw; lia).
    rewrite (iwbits_pos iwb (conj Hn H48)) in *.
    assert (M0 : 0 <= iwb < 16 -> iwb mod 16 = iwb) by (intros; apply Z.mod_small; lia).
    assert (M1 : 16 <= iwb < 32 -> iwb mod 16 = iwb - 16).
    { intros. replace iwb with ((iwb - 16) + 1 * 16) at 1 by lia. rewrite Z_mod_plus_full. apply Z.mod_small. lia. }
    assert (M2 : 32 <= iwb < 48 -> iwb mod 16 = iwb - 32).
    { intros. replace iwb with ((iwb - 32) + 2 * 16) at 1 by lia. rewrite Z_mod_plus_full. apply Z.mod_small. lia. }
    destruct f; cbn [rt_iwb_ok j1_window_ok] in H, Hw.
    + lia.
    + destruct H as [E | [E | [E | E]]].
      * subst iwb. exfalso. apply Hnz. reflexivity.
      * rewrite (M0 ltac:(lia)). lia.
      * subst iwb. exfalso. apply Hnz. reflexivity.
      * rewrite (M2 ltac:(lia)). lia.
    + specialize (We2 ltac:(discriminate)). destruct H as [E | [E | [E | E]]].
      * subst iwb. exfalso. apply Hnz. reflexivity.
      * rewrite (M1 ltac:(lia)). lia.
      * subst iwb. exfalso. apply Hnz. reflexivity.
      * rewrite (M2 ltac:(lia)). lia.
Qed.

Lemma iwrap_pos : forall iwb, 0 <= iwb -> iwrap iwb = iwb / 16 + 5.
Proof.
  intros iwb H. unfold iwrap. destruct (Z.ltb_spec iwb 0); [lia|].
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma hdr_ok_of_J1 : forall f w F X iwb, J1Frame f w F X -> rt_iwb_ok f w iwb -> hdr_ok iwb F.
Proof.
  intros f w F X iwb (Hw & HJ) H. destruct (weff_rng f w Hw) as (We & We2). unfold hdr_ok.
  destruct f; cbn [rt_iwb_ok j1_window_ok] in H, Hw; hnf in HJ.
  - assert (E : iwrap iwb = 0) by (unfold iwrap; destruct (Z.ltb_spec iwb 0); [reflexivity | lia]).
    rewrite E. split; intros X'; discriminate X'.
  - destruct HJ as (b0 & b1 & body & ad & Hfr & Hb0 & Hb1 & Hok' & _).
    hnf in Hfr. destruct Hok' as (Hcm & _).
    rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Base.u8_id b0 Hb0) in Hcm.
    rewrite (iwrap_pos iwb ltac:(lia)). split.
    + intros E. exfalso. pose proof (Z.div_mod iwb 16 ltac:(lia)) as D. pose proof (Z.mod_pos_bound iwb 16 ltac:(lia)).
      lia.
    + intros _ E0 _. exfalso. rewrite Hfr in E0. cbn in E0. subst b0. cbv in Hcm. discriminate Hcm.
  - destruct HJ as (hd & body & Hfr & _). rewrite Hfr. split; intros; split; reflexivity.
Qed.

(** ** The sessions *)

Section Map.
Context {ptr : Type}.
Variables (p : ptr) (junk : list Z) (grant : ptr * list Z) (ie : istate ptr -> Z).
Variable cu : list Z -> Z -> Z * list Z * Z.

Definition to_zf (o : iop) : @ziopF ptr := mkZIOpF (io_extra o) (io_ao o) (Some grant) (io_fl o).

Lemma irun_zrun : forall ops s u,
  let '(s', u', obs, outs) := irun (zo2 p junk grant ie cu) s u ops in
  zrun ivar_ref s u (map to_zf ops) = (s', u', map obs_code obs, outs).
Proof.
  induction ops as [|o ops IH]; intros s u; [reflexivity|].
  cbn [irun zrun map]. rewrite zo2_i_call. cbn [to_zf zf_extra zf_ao zf_alloc zf_fl].
  destruct (zstep ivar_ref s (u ++ io_extra o) (io_ao o) (Some grant) (io_fl o)) as [[[[i1 used] outb] rc] msg].
  specialize (IH i1 (skipn (Z.to_nat used) (u ++ io_extra o))).
  destruct (irun (zo2 p junk grant ie cu) i1 (skipn (Z.to_nat used) (u ++ io_extra o)) ops) as [[[s2 u2] obs] outs].
  rewrite IH. reflexivity.
Qed.

Lemma ifed_zfed : forall ops, ifed ops = zfed (map to_zf ops).
Proof. intros ops. unfold ifed, zfed. rewrite map_map. reflexivity. Qed.

End Map.
