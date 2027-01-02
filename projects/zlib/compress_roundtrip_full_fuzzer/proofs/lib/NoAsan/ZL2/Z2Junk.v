(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2Junk — JUNK_IRREL holds: a session from the handle whose state block holds malloc junk answers every call
      as the zero-junk handle does, at every harness windowBits (pc-inflate,           ;        I1). NEW.

    GzI/IJunkRS + GzADrv/GzuIE1RS's junk argument (wrap 6, one flush, the gz allocator) at ZL2's handle
    [I3Init.iW], every windowBits I3Init.iwb_ok admits, every flush and a fixed window grant:
    - [RJ i1 i2]: the first state has GzI/IRepS's [smodS] (UI, WCL, bits <= 39, LXSw; no wrap or wbits clause), the
      two are spec/zmodel's [SEQ], their stream fields agree but data_type ([IJunkRS.ZEQ]), the first's are in C's
      ranges ([IJunkRS.ZSOK]), and both or neither hold a window;
    - [rj_iW]: the zero-junk handle and the junk handle are RJ (I3Junk.iW_seq / iW_ui / iW_wcl, LXSw by its fields);
    - [zstep_rj]: one I4bRun.zstep from RJ states gives the same consumed count, output and code, and RJ states
      (InflateSmodR.smod_inflate_ref / IRealSPost.smod_inflate_den keep smodS; InflateIeqHarness.inflate_p_cong /
      IRealSCong.inflate_den_cong give the results; the post gives ZSOK);
    - [zrun_rj], then [junk_irrel : JUNK_IRREL p junk] for every block and junk. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.I3Init Core.ZL2.I4bRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.I3Junk NoAsan.ZL2.Z2IH2.
Import ListNotations.
Local Open Scope Z_scope.

Section J.
Context {ptr : Type}.

Definition RJ (i1 i2 : istate ptr) : Prop :=
  IRepS.smodS (ii_x i1) /\ InflateIeq.SEQ (ii_x i1) (ii_x i2) /\ IJunkRS.ZEQ (ii_z i1) (ii_z i2)
  /\ IJunkRS.ZSOK (ii_z i1) /\ (ii_w i1 = None <-> ii_w i2 = None).

Definition zq_st (r : istate ptr * Z * list Z * Z * option (list Z)) : istate ptr := fst (fst (fst (fst r))).
Definition zq_obs (r : istate ptr * Z * list Z * Z * option (list Z)) : Z * list Z * Z :=
  (snd (fst (fst (fst r))), snd (fst (fst r)), snd (fst r)).
Definition RQ (r1 r2 : istate ptr * Z * list Z * Z * option (list Z)) : Prop :=
  RJ (zq_st r1) (zq_st r2) /\ zq_obs r1 = zq_obs r2.

(** One finished call on both sides. *)
Lemma rj_fin : forall (i1 i2 : istate ptr) w1 w2 inb ao r1 r2,
  (w1 = None <-> w2 = None) -> IRepS.smodS (fst r1) -> InflateIeqApi.RZS r1 r2 ->
  InflateCall.IPOST (izc i1 inb ao) (snd r1) ->
  RQ (ifin i1 w1 r1) (ifin i2 w2 r2).
Proof.
  intros i1 i2 w1 w2 inb ao [s1 zr1] [s2 zr2] HW S1 (DT & Q) P. cbn [fst snd] in S1, DT, Q, P.
  destruct DT as (Ec & Eu & Eo & Ei & Eto & Ea & Em).
  unfold RQ, RJ, ifin, zq_st, zq_obs. cbn [fst snd ii_x ii_z ii_w].
  split.
  - split; [exact S1|]. split; [exact Q|]. split; [exact (conj Ei (conj Eto (conj Ea Em)))|].
    split; [exact (IJunkRS.ZSOK_post _ _ P) | exact HW].
  - rewrite Eu, Eo, Ec. reflexivity.
Qed.

Lemma post_p : forall ans s zc fl, InflateInvCall.UI s -> InflateInvCall.zcall_ok zc -> InflateInvW.WCL s ->
  InflateCall.IPOST zc (snd (fst (inflate_p ivar_ref ans s zc fl))).
Proof.
  intros ans s zc fl U ZC W.
  pose proof (InflateCall.inflate_p_post ivar_ref ans s zc fl U ZC W) as P.
  destruct (inflate_p ivar_ref ans s zc fl) as [p asked]. exact (proj2 P).
Qed.

Lemma smod_p : forall ans s zc fl, IRepS.smodS s -> IRealSL.ZCz zc ->
  IRepS.smodS (fst (fst (inflate_p ivar_ref ans s zc fl))).
Proof.
  intros ans s zc fl (U & W & B & X) (ZC & N4).
  exact (InflateSmodR.smod_inflate_ref ans s zc fl U W B X ZC N4).
Qed.

Theorem zstep_rj : forall (i1 i2 : istate ptr) inb ao a fl, RJ i1 i2 ->
  RQ (zstep ivar_ref i1 inb ao a fl) (zstep ivar_ref i2 inb ao a fl).
Proof.
  intros i1 i2 inb ao a fl HJ. pose proof HJ as (SM & Q & ZE & ZS & HW). pose proof SM as (U & W & B & X).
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
  - destruct a as [[pw jw]|].
    + pose proof (InflateIeqHarness.inflate_p_cong (IRealSL.ho_grant (jorc jw)) (IRealSL.ho_grant (jorc jw))
                    (Z.of_N IB_WINDOW) (ii_x i1) (ii_x i2) zc d fl (fun _ => eq_refl) U ZC W Q) as [_ R1].
      rewrite !IRealSL.hans_grant in R1.
      exact (rj_fin i1 i2 (Some pw) (Some pw) inb ao _ _ ltac:(split; intros Xn; discriminate Xn)
               (smod_p _ (ii_x i1) zc fl SM HZ) R1 (post_p _ (ii_x i1) zc fl U ZC W)).
    + assert (ASK1 : snd (inflate_p ivar_ref None (ii_x i1) zc fl) <> None) by (rewrite EA; discriminate).
      pose proof (IRealSPost.smod_inflate_den (ii_x i1) zc fl U W B X ZC N4 ASK1) as SD. cbv zeta in SD.
      pose proof (proj2 (IRealSPost.inflate_den_post ivar_ref (ii_x i1) zc fl U ZC W)) as PD.
      exact (rj_fin i1 i2 None None inb ao _ _ ltac:(split; intros _; reflexivity) SD
               (IRealSCong.inflate_den_cong (ii_x i1) (ii_x i2) zc d fl U ZC W Q) PD).
  - exact (rj_fin i1 i2 None None inb ao _ _ ltac:(split; intros _; reflexivity) S0 R0 P0).
Qed.

Theorem zrun_rj : forall ops (i1 i2 : istate ptr) u, RJ i1 i2 ->
  RJ (fst (fst (fst (zrun ivar_ref i1 u ops)))) (fst (fst (fst (zrun ivar_ref i2 u ops))))
  /\ snd (fst (fst (zrun ivar_ref i1 u ops))) = snd (fst (fst (zrun ivar_ref i2 u ops)))
  /\ snd (fst (zrun ivar_ref i1 u ops)) = snd (fst (zrun ivar_ref i2 u ops))
  /\ snd (zrun ivar_ref i1 u ops) = snd (zrun ivar_ref i2 u ops).
Proof.
  induction ops as [|o ops IH]; intros i1 i2 u HJ.
  - cbn [zrun fst snd]. split; [exact HJ|]. split; [reflexivity|]. split; reflexivity.
  - cbn [zrun].
    pose proof (zstep_rj i1 i2 (u ++ zf_extra o) (zf_ao o) (zf_alloc o) (zf_fl o) HJ) as R.
    destruct (zstep ivar_ref i1 (u ++ zf_extra o) (zf_ao o) (zf_alloc o) (zf_fl o)) as [[[[j1 us1] ob1] c1] m1].
    destruct (zstep ivar_ref i2 (u ++ zf_extra o) (zf_ao o) (zf_alloc o) (zf_fl o)) as [[[[j2 us2] ob2] c2] m2].
    unfold RQ, zq_st, zq_obs in R. cbn [fst snd] in R. destruct R as [RJ1 E].
    injection E as E1 E2 E3. subst us2 ob2 c2.
    destruct (IH j1 j2 (skipn (Z.to_nat us1) (u ++ zf_extra o)) RJ1) as (H1 & H2 & H3 & H4).
    destruct (zrun ivar_ref j1 (skipn (Z.to_nat us1) (u ++ zf_extra o)) ops) as [[[k1 v1] cs1] os1].
    destruct (zrun ivar_ref j2 (skipn (Z.to_nat us1) (u ++ zf_extra o)) ops) as [[[k2 v2] cs2] os2].
    cbn [fst snd] in H1, H2, H3, H4 |- *. subst v2 cs2 os2.
    split; [exact H1|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** The two fresh handles. *)
Lemma lxs_iW : forall (p : ptr) iwb, iwb_ok iwb -> InflateCarDef.LXSw (ii_x (iW [] p iwb)).
Proof.
  intros p iwb Hk.
  assert (Ef : is_flags (ii_x (iW [] p iwb)) = -1) by reflexivity.
  assert (Eh : is_havedict (ii_x (iW [] p iwb)) = 0) by reflexivity.
  unfold InflateCarDef.LXSw. rewrite iW_wrap, iW_wbits, iW_mode, Ef, Eh.
  assert (Hm : HEAD <> LENEXT /\ HEAD <> DIST /\ HEAD <> FLAGS) by (unfold HEAD, LENEXT, DIST, FLAGS; lia).
  destruct Hm as (M1 & M2 & M3).
  split.
  { destruct Hk as [Hz | [Hr | Ha]].
    - destruct (iwb_zg_wrap iwb Hz) as [E|E]; rewrite E; [left; left; left; reflexivity | right; right; right; left; reflexivity].
    - rewrite (iwb_raw_wrap iwb Hr). left; right. split; [reflexivity | apply (iwb_raw_wbits iwb Hr)].
    - rewrite (iwb_auto_wrap iwb Ha). right; right; right; right; reflexivity. }
  split.
  { destruct (iwb_ok_wbits iwb Hk) as [E|E]; [left; split; [exact E | left; reflexivity] | right; lia]. }
  split; [right; left; split; [reflexivity | left; reflexivity]|].
  split; [left; reflexivity|].
  split; [split; intros Hx; exfalso; [exact (M1 Hx) | exact (M2 Hx)]|].
  intros Hx; exfalso; exact (M3 Hx).
Qed.

Lemma rj_iW : forall (p : ptr) junk iwb, iwb_ok iwb -> RJ (iW [] p iwb) (iW junk p iwb).
Proof.
  intros p junk iwb Hk.
  assert (Eb : is_bits (ii_x (iW [] p iwb)) = 0) by reflexivity.
  split; [split; [exact (I3Junk.iW_ui p iwb Hk)| split; [exact (I3Junk.iW_wcl p iwb Hk)|
           split; [rewrite Eb; lia | exact (lxs_iW p iwb Hk)]]]|].
  split; [exact (I3Junk.iW_seq junk p iwb Hk)|].
  split; [rewrite (I3Junk.iW_z_junk junk p iwb); unfold IJunkRS.ZEQ; repeat split|].
  split; [|split; intros _; reflexivity].
  assert (Hadl : 0 <= (if iwrap iwb =? 0 then 0 else Z.land (iwrap iwb) 1) <= 1).
  { destruct (iwb_ok_wrap iwb Hk) as [E|[E|[E|E]]]; rewrite E; vm_compute; split; discriminate. }
  unfold IJunkRS.ZSOK. rewrite iW_z. cbn [zs_set_adler iz0 zs_total_in zs_total_out zs_adler zs_data_type]. lia.
Qed.

Theorem junk_irrel : forall (p : ptr) junk, Z2IH2.JUNK_IRREL p junk.
Proof.
  intros p junk iwb ops Hk.
  destruct (zrun_rj ops (iW [] p iwb) (iW junk p iwb) [] (rj_iW p junk iwb Hk)) as (_ & E1 & E2 & E3).
  split; [symmetry; exact E1|]. split; [symmetry; exact E2 | symmetry; exact E3].
Qed.

End J.
