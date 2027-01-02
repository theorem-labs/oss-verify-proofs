(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z1fInit — the round-trip harness's fresh handle meets HStartF at every windowBits with a nonzero window
      (pc-inflate,           ;       , Z1 at zlib / raw / auto handles). NEW.

    ZL2/UB.ZL2.I3Init.hstart_iW gives R2W/ZS2n.HStart (the gzip-only start premise) at a gzip windowBits. [hstartF_iW] gives
    ZL2/UB.ZL2.Z1fS2n31.HStartF at every harness windowBits ([UB.ZL2.I3Init.iwb_ok]: zlib, gzip, auto-detect, raw) whose window is
    not 0 (windowBits 0 and 32 take the window from the zlib header: I4c). FMTs and LWs hold vacuously at the fresh
    state: inflateResetKeep sets flags to -1 and mode to HEAD. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.GzI.IRealSU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.ZS2iH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.Z1fFmtDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.Z1fSess.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.Z1fS2n31.
Import ListNotations.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma iW_flags : forall (ptr : Type) j (p : ptr) iwb, is_flags (ii_x (iW j p iwb)) = -1.
Proof. intros ptr j p iwb. reflexivity. Qed.

Theorem hstartF_iW : forall (ptr : Type) j (p : ptr) iwb, iwb_ok iwb -> iwbits iwb <> 0 ->
  HStartF (iwbits iwb) (iW j p iwb).
Proof.
  intros ptr j p iwb H Hnz.
  split; [exact (UIW_okb j iwb H)|].
  split.
  { unfold FMTs. rewrite iW_flags, iW_mode. split.
    - intros F. discriminate F.
    - intros E. exfalso. unfold HEAD, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC in E. lia. }
  split.
  { unfold LWs. rewrite iW_mode. intros E. exfalso. unfold HEAD, LENGTH in E. lia. }
  split; [exact (iW_wbits j p iwb)|].
  split.
  { rewrite iW_z. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2iH.zsok.
    assert (A : 0 <= (if iwrap iwb =? 0 then 0 else Z.land (iwrap iwb) 1) <= 1).
    { destruct (iwrap iwb =? 0); [lia|]. change 1 with (Z.ones 1). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound (iwrap iwb) (2 ^ 1) ltac:(lia)) as M. change (Z.ones 1) with 1. lia. }
    set (v := if iwrap iwb =? 0 then 0 else Z.land (iwrap iwb) 1) in *. clearbody v.
    cbn [zs_set_adler iz0 zs_total_in zs_total_out zs_adler zs_data_type]. clear - rtbud_ge__ A. lia. }
  split; [exact (iW_whave j p iwb)|]. split; [exact (iW_wsize j p iwb)|].
  split; [exact (iW_mode j p iwb) | exact (iW_w j p iwb)].
Qed.

End RtBudS.
