(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2Junk2 — Z2Junk at two different window grants (pc-inflate,           , DRAFT r0; for               's
    R-sim, asked        section 2). NEW.

    [zstep_rj2]: one I4bRun.zstep from RJ states, the two sides allowed DIFFERENT window grants (pointer and junk),
    gives RJ states and the same consumed count, output and code, as long as both or neither side grant. The window
    junk never reaches an answer: InflateIeqHarness.inflate_p_cong relates runs under any two oracles that fail
    alike ([hq]), and IRealSL.ho_grant never fails, whatever its junk.
    [zrun_rj2]: the same over a run whose ops agree except for the grant. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms
  ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateIeq
  Core.ZlibSpec.zmodel.InflateIeqApi Core.ZlibSpec.zmodel.InflateIeqHarness Core.ZlibSpec.zmodel.InflateInvCall
  ubsan_halts.ZlibSpec.zmodel.InflateInvW Core.ZlibSpec.zmodel.InflateCall Core.ZlibSpec.zmodel.InflateSmodR
  Core.ZlibSpec.zmodel.InflateCarDef.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzI.IRepS Core.GzI.IRealSL Core.GzI.IJunkRS
  Core.GzI.IRealSPost Core.GzI.IRealSCong.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.I3Init Core.ZL2.I4bRun
  NoAsan.ZL2.Z2Junk.
Import ListNotations.
Local Open Scope Z_scope.

Section J2.
Context {ptr : Type}.

Lemma hq_grant : forall g1 g2, InflateIeqHarness.hq (IRealSL.ho_grant g1) (IRealSL.ho_grant g2).
Proof. intros g1 g2 k. reflexivity. Qed.

Theorem zstep_rj2 : forall (i1 i2 : istate ptr) inb ao (a1 a2 : option (ptr * list Z)) fl, RJ i1 i2 ->
  (a1 = None <-> a2 = None) ->
  RQ (zstep ivar_ref i1 inb ao a1 fl) (zstep ivar_ref i2 inb ao a2 fl).
Proof.
  intros i1 i2 inb ao a1 a2 fl HJ Ha. pose proof HJ as (SM & Q & ZE & ZS & HW). pose proof SM as (U & W & B & X).
  unfold zstep. destruct (izc_ok inb ao) eqn:EK; cbn [negb].
  2:{ unfold RQ, zq_st, zq_obs. cbn [fst snd]. split; [exact HJ | reflexivity]. }
  assert (HZ : IRealSL.ZCz (izc i1 inb ao)) by (apply IJunkRS.ZCz_of_ok; assumption).
  cbv zeta. rewrite (IJunkRS.izc_dt _ _ i1 i2 inb ao ZE).
  set (zc := izc i1 inb ao) in *. set (d := zs_data_type (ii_z i2)).
  pose proof HZ as [ZC N4].
  pose proof (InflateIeqHarness.inflate_p_cong IRealSL.ho_none IRealSL.ho_none 0 (ii_x i1) (ii_x i2) zc d fl
                (fun _ => eq_refl) U ZC W Q) as [ASK R0].
  rewrite !IRealSL.hans_none in ASK, R0.
  pose proof (smod_p None (ii_x i1) zc fl SM HZ) as S0.
  pose proof (post_p None (ii_x i1) zc fl U ZC W) as P0.
  destruct (ii_w i1) as [w1|] eqn:EW1; destruct (ii_w i2) as [w2|] eqn:EW2.
  { exact (rj_fin i1 i2 (Some w1) (Some w2) inb ao _ _ ltac:(split; intros Xn; discriminate Xn) S0 R0 P0). }
  { exfalso. destruct HW as [_ HW']. specialize (HW' eq_refl). discriminate HW'. }
  { exfalso. destruct HW as [HW' _]. specialize (HW' eq_refl). discriminate HW'. }
  rewrite ASK.
  destruct (snd (inflate_p ivar_ref None (ii_x i1) zc fl)) as [n|] eqn:EA.
  - destruct a1 as [[pw1 jw1]|]; destruct a2 as [[pw2 jw2]|].
    + pose proof (InflateIeqHarness.inflate_p_cong (IRealSL.ho_grant (jorc jw1)) (IRealSL.ho_grant (jorc jw2))
                    (Z.of_N IB_WINDOW) (ii_x i1) (ii_x i2) zc d fl (hq_grant _ _) U ZC W Q) as [_ R1].
      rewrite !IRealSL.hans_grant in R1.
      exact (rj_fin i1 i2 (Some pw1) (Some pw2) inb ao _ _ ltac:(split; intros Xn; discriminate Xn)
               (smod_p _ (ii_x i1) zc fl SM HZ) R1 (post_p _ (ii_x i1) zc fl U ZC W)).
    + exfalso. destruct Ha as [_ Ha']. specialize (Ha' eq_refl). discriminate Ha'.
    + exfalso. destruct Ha as [Ha' _]. specialize (Ha' eq_refl). discriminate Ha'.
    + assert (ASK1 : snd (inflate_p ivar_ref None (ii_x i1) zc fl) <> None) by (rewrite EA; discriminate).
      pose proof (IRealSPost.smod_inflate_den (ii_x i1) zc fl U W B X ZC N4 ASK1) as SD. cbv zeta in SD.
      pose proof (proj2 (IRealSPost.inflate_den_post ivar_ref (ii_x i1) zc fl U ZC W)) as PD.
      exact (rj_fin i1 i2 None None inb ao _ _ ltac:(split; intros _; reflexivity) SD
               (IRealSCong.inflate_den_cong (ii_x i1) (ii_x i2) zc d fl U ZC W Q) PD).
  - exact (rj_fin i1 i2 None None inb ao _ _ ltac:(split; intros _; reflexivity) S0 R0 P0).
Qed.

(** Ops that agree except for the grant (both or neither grant). *)
Definition OPEQ (o1 o2 : @ziopF ptr) : Prop :=
  zf_extra o1 = zf_extra o2 /\ zf_ao o1 = zf_ao o2 /\ zf_fl o1 = zf_fl o2 /\ (zf_alloc o1 = None <-> zf_alloc o2 = None).

Theorem zrun_rj2 : forall ops1 ops2 (i1 i2 : istate ptr) u, Forall2 OPEQ ops1 ops2 -> RJ i1 i2 ->
  RJ (fst (fst (fst (zrun ivar_ref i1 u ops1)))) (fst (fst (fst (zrun ivar_ref i2 u ops2))))
  /\ snd (fst (fst (zrun ivar_ref i1 u ops1))) = snd (fst (fst (zrun ivar_ref i2 u ops2)))
  /\ snd (fst (zrun ivar_ref i1 u ops1)) = snd (fst (zrun ivar_ref i2 u ops2))
  /\ snd (zrun ivar_ref i1 u ops1) = snd (zrun ivar_ref i2 u ops2).
Proof.
  intros ops1 ops2 i1 i2 u HO. revert i1 i2 u.
  induction HO as [|o1 o2 ops1 ops2 (Ee & Ea & Ef & Eal) _ IH]; intros i1 i2 u HJ.
  - cbn [zrun fst snd]. split; [exact HJ|]. split; [reflexivity|]. split; reflexivity.
  - cbn [zrun]. rewrite <- Ee, <- Ea, <- Ef.
    pose proof (zstep_rj2 i1 i2 (u ++ zf_extra o1) (zf_ao o1) (zf_alloc o1) (zf_alloc o2) (zf_fl o1) HJ Eal) as R.
    destruct (zstep ivar_ref i1 (u ++ zf_extra o1) (zf_ao o1) (zf_alloc o1) (zf_fl o1)) as [[[[j1 us1] ob1] c1] m1].
    destruct (zstep ivar_ref i2 (u ++ zf_extra o1) (zf_ao o1) (zf_alloc o2) (zf_fl o1)) as [[[[j2 us2] ob2] c2] m2].
    unfold RQ, zq_st, zq_obs in R. cbn [fst snd] in R. destruct R as [RJ1 E].
    injection E as E1 E2 E3. subst us2 ob2 c2.
    destruct (IH j1 j2 (skipn (Z.to_nat us1) (u ++ zf_extra o1)) RJ1) as (H1 & H2 & H3 & H4).
    destruct (zrun ivar_ref j1 (skipn (Z.to_nat us1) (u ++ zf_extra o1)) ops1) as [[[k1 v1] cs1] os1].
    destruct (zrun ivar_ref j2 (skipn (Z.to_nat us1) (u ++ zf_extra o1)) ops2) as [[[k2 v2] cs2] os2].
    cbn [fst snd] in H1, H2, H3, H4 |- *. subst v2 cs2 os2.
    split; [exact H1|]. split; [reflexivity|]. split; reflexivity.
Qed.

End J2.
