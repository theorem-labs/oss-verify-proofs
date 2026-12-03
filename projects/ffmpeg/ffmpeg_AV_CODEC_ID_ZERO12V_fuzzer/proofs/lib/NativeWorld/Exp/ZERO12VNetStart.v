(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: written for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.  The allocator invariant RK
   (DrvBRes.v: WF, EMP, KB hmax Lm, |user_blocks| <= Ub) holds at every leaf of the driver's allocator tree with
   Ub = 2 (start_RK), so it holds at the first harness call; and ZERO12V's plain_halts from the net harness contract
   (ZNet.tgt_harness_contract_r) with RI := RK 8000 (2 ^ 28 + 8192) 2 _ 0 and Bd := bnd 2 8000 (2 ^ 28 + 8192) 6 (zero12v_plain_halts_net). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import SmallMapBudget.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VHI.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZNet.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation HP1 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0x.HP1 native_image_ctx) (only parsing).
Local Notation HP2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0x.HP2 native_image_ctx) (only parsing).
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation HW' := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.HW' native_image_ctx) (only parsing).

(* Copied from VNULL's NetStart2.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer with the harness invariant renamed (ZERO12VHI); the
   bound RIa/BdA is VNULL's and is one admissible instance, not a claim that ZERO12V's harness stays within it. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f YO0g YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o YO04 YL04.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib Require Import ZNet.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA ReaAllocRealloc ReaAllocReallocOK ReaRes RnBig1 Bal2 Bal3 Bal4a Bal5c Bal6b Bal7a Bal7b Bal7i Bal7j DrvBRes NetStart.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VHI.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.
Section s. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variables (hmax Lm sb : Z).
Hypothesis HLm : 2 ^ 20 <= Lm.
Hypothesis HLN : page_round (2 ^ 28 + IB + UNIT) <= Lm.
Hypothesis Hsb : 0 <= sb.
Hypothesis Hsbh : hmax < 101 * (2 ^ (sb + 1) - 2 - sb).
Hypothesis Hhmax : Z.of_nat (64 * (S 2 + 48) + 130) <= hmax.
Hypothesis ROOMK : room (bnd 2 hmax Lm sb) (2 ^ 28).

Definition J (c : nat) (A : astate) : Prop := WF A /\ EMP A /\ KB hmax Lm A /\ small_maps A /\ (length (user_blocks A) <= c)%nat.
Lemma J_mono c c' A : (c <= c')%nat -> J c A -> J c' A.
Proof. intros H (H1 & H2 & H3 & HSM & H4). split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact HSM|]. lia. Qed.

Lemma malloc_J : forall c A n, J c A -> (c <= 2)%nat -> 0 <= n <= 2 ^ 28 ->
  leaves (fun r => J (S c) (snd r) /\ malloc_postP A n r) (malloc n A).
Proof.
intros c A n (HW & HE & HK & HSM & Hl) Hc Hn. apply leaves_of_yields. intros tr [r A'] Hy.
pose proof (leaves_yields _ _ _ _ (itok_leaves _ _ (malloc_itok A n HW (proj1 Hn))) Hy) as HP.
pose proof HP as (HW' & _). cbn [snd] in HW' |- *.
split; [|exact HP].
split; [exact HW'|]. split; [exact (EMP_malloc_y A n tr r A' HE Hy)|].
split; [exact (KB_malloc_y hmax Lm sb 2 (2 ^ 28) HLm HLN Hsb Hsbh Hhmax ROOMK A n tr r A' Hn HW HE HK ltac:(lia) Hy HW')|].
split.
- pose proof HK as (_ & _ & _ & HNR & _ & HMO & _). exact (leaves_yields _ _ _ _ (malloc_small_maps A n HW HNR HMO HSM (proj1 Hn)) Hy).
- pose proof (ub_len_malloc_y A n tr r A' HW (proj1 Hn) Hy). lia.
Qed.

Lemma free_J : forall c A p n, J c A -> In (p, n) (user_blocks A) ->
  leaves (fun r => J (pred c) (snd r) /\ free_postP A p n r) (free (Some p) A).
Proof.
intros c A p n (HW & HE & HK & HSM & Hl) Hin. apply leaves_of_yields. intros tr [u A'] Hy.
pose proof (leaves_yields _ _ _ _ (itok_leaves _ _ (free_itok A p n HW Hin)) Hy) as HP.
pose proof HP as (HW' & l1 & l2 & E1 & E2). cbn [snd] in HW', E1, E2 |- *.
split; [|exact HP].
split; [exact HW'|]. split; [exact (free_EMP_y A p n tr u A' HW Hin HE Hy HW')|].
split; [exact (KB_free_y hmax Lm A p n tr u A' HW Hin HE HK Hy HW')|].
split; [exact (leaves_yields _ _ _ _ (free_small_maps p A HW HSM) Hy)|].
rewrite E1 in Hl. rewrite E2. rewrite length_app in *. cbn [length] in Hl. lia.
Qed.

Lemma In_drop {X} (x y : X) l1 l2 : In x (l1 ++ y :: l2) -> x <> y -> In x (l1 ++ l2).
Proof. rewrite !in_app_iff. cbn. intros [H|[H|H]] Hne; auto. congruence. Qed.

Lemma read_J : forall fuel L cap k buf s, J 1 s -> In (buf, cap) (user_blocks s) -> cap = 2 ^ k -> 16 <= k ->
  cap <= MAX_INPUT ->
  leaves (fun r => J 1 (snd r) /\ match fst r with RdLoaded _ cap' => L < cap' <= MAX_INPUT | _ => True end)
    (read_phase fuel L cap buf s).
Proof.
induction fuel as [|fuel IH]; intros L cap k buf s HJ Hin Hk Hk16 Hmax; cbn [read_phase].
- apply leaves_ret. cbn. split; [exact HJ | exact I].
- destruct (Z.ltb_spec L cap) as [Hlt|Hge].
  { apply leaves_ret. cbn. split; [exact HJ | lia]. }
  destruct (Z.leb_spec MAX_INPUT cap) as [Hm|Hm].
  { apply leaves_ret. cbn. split; [exact HJ | exact I]. }
  assert (Hk26 : k < 26).
  { destruct (Z_lt_le_dec k 26) as [H|H]; [exact H|].
    pose proof (Z.pow_le_mono_r 2 26 k ltac:(lia) H). unfold MAX_INPUT in Hm. lia. }
  assert (H2c : 2 * cap = 2 ^ (k + 1)) by (rewrite Hk, Z.pow_add_r by lia; lia).
  assert (H2m : 2 * cap <= MAX_INPUT).
  { change (2 * cap <= 2 ^ 26). rewrite H2c. apply Z.pow_le_mono_r; lia. }
  assert (Hcp : 0 < cap) by (rewrite Hk; apply Z.pow_pos_nonneg; lia).
  eapply leaves_mbind; [apply (malloc_J 1 s (2 * cap) HJ ltac:(lia) ltac:(unfold MAX_INPUT in H2m; lia))|].
  intros [nb|] s1 tr1 Hy1 [HJ1 HP1]; cbv beta iota.
  2:{ apply leaves_ret. cbn [snd fst]. split; [|exact I].
      destruct HP1 as (_ & E). cbn [snd fst] in E. destruct HJ1 as (? & ? & ? & HSM1 & Hl). destruct HJ as (_ & _ & _ & _ & Hl0).
      split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact HSM1|]. rewrite E. exact Hl0. }
  destruct HP1 as (_ & l1 & l2 & E1 & E2). cbn [snd fst] in E1, E2.
  assert (Hin1 : In (buf, cap) (user_blocks s1)).
  { rewrite E1. rewrite E2 in Hin. apply in_app_iff in Hin as [H|H]; apply in_app_iff; [left | right; right]; exact H. }
  eapply leaves_mbind; [apply (free_J 2 s1 buf cap HJ1 Hin1)|].
  intros [] s2 tr2 Hy2 [HJ2 HP2]. cbn [pred] in HJ2. cbv beta iota.
  destruct HP2 as (_ & m1 & m2 & F1 & F2). cbn [snd] in F1, F2.
  assert (Hin2 : In (nb, 2 * cap) (user_blocks s2)).
  { rewrite F2. apply (In_drop _ (buf, cap)); [rewrite <- F1, E1; apply in_app_iff; right; left; reflexivity|].
    intros E. injection E as _ E. lia. }
  apply (IH L (2 * cap) (k + 1) nb s2 HJ2 Hin2 H2c ltac:(lia) H2m).
Qed.

Theorem start_J data : leaves (fun r => J 2 (snd r)) (driver_tree data).
Proof.
unfold driver_tree, driver_m.
assert (J0 : J 0 init_state).
{ split; [exact wf_init|]. split; [exact EMP_init|]. split; [apply KB_init; lia|]. split; [exact small_maps_init|]. cbn. lia. }
eapply leaves_mbind; [apply (malloc_J 0 init_state CAP0 J0 ltac:(lia) ltac:(unfold CAP0; lia))|].
intros [b0|] s1 tr1 Hy1 [HJ1 HP1]; cbv beta iota.
2:{ apply leaves_ret. exact (J_mono 1 2 _ ltac:(lia) HJ1). }
destruct HP1 as (_ & l1 & l2 & E1 & E2). cbn [snd fst] in E1, E2.
assert (Hin1 : In (b0, CAP0) (user_blocks s1)) by (rewrite E1; apply in_app_iff; right; left; reflexivity).
eapply leaves_mbind; [apply (read_J READ_FUEL (dlen data) CAP0 16 b0 s1 HJ1 Hin1 eq_refl ltac:(lia) ltac:(unfold CAP0, MAX_INPUT; lia))|].
intros [ | | buf cap] s2 tr2 Hy2 [HJ2 Hc2]; cbn [fst] in Hc2; cbv beta iota;
  try (apply leaves_ret; exact (J_mono 1 2 _ ltac:(lia) HJ2)).
destruct (Z.ltb_spec (dlen data) HDR_MIN); [apply leaves_ret; exact (J_mono 1 2 _ ltac:(lia) HJ2)|].
destruct (Z.ltb_spec (dlen data) (HDR_MIN + config_len data)); [apply leaves_ret; exact (J_mono 1 2 _ ltac:(lia) HJ2)|].
destruct (Z.eqb_spec (payload_len data) 0); [apply leaves_ret; exact (J_mono 1 2 _ ltac:(lia) HJ2)|].
pose proof (config_len_bound data).
eapply leaves_mbind; [apply (malloc_J 1 s2 (payload_len data) HJ2 ltac:(lia))|].
- unfold payload_len, HDR_MIN, MAX_INPUT in *. lia.
- intros [q|] s3 tr3 Hy3 [HJ3 _]; apply leaves_ret; exact HJ3.
Qed.

Theorem start_RK data : leaves (fun r => RK hmax Lm 2 (snd r) 0) (driver_tree data).
Proof.
eapply leaves_mono; [|exact (start_J data)]. intros r (H1 & H2 & H3 & HSM & H4). unfold RK. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact HSM|]. lia.
Qed.
End s.

(** * ZERO12V's instance: hmax = 8000, Lm = (2 ^ 28 + 8192) (the driver's input buffer reaches 2 ^ 28 bytes), sb = 6 *)
Definition hmN : Z := 8000.
Definition LmN : Z := (2 ^ 28 + 8192).
Lemma net_nums : 2 ^ 20 <= LmN /\ page_round (2 ^ 28 + IB + UNIT) <= LmN /\ 0 <= 6 /\ hmN < 101 * (2 ^ (6 + 1) - 2 - 6) /\
  Z.of_nat (64 * (S 2 + 48) + 130) <= hmN /\ room (bnd 2 hmN LmN 6) (2 ^ 28).
Proof.
unfold room, bnd, brkb, MAXD, shcap, page_round, hmN, LmN, MG_LIVE, MG_SLOTS, MG_REQ, MMAX, PGSZ, IB, UNIT, METAS_PER_AREA;
cbn; lia.
Qed.
(* the allocator invariant of the net contract, and its absolute bound after a call *)
Definition RIa (rc : YM05.RunCeil) (A : astate) : Prop := RK hmN LmN 2 A 0.
Definition BdA : rbound := bnd 2 hmN LmN 6.
Theorem net_driver_RI : driver_RI RIa.
Proof.
intros rc data. destruct net_nums as (N1 & N2 & N3 & N4 & N5 & N6).
exact (start_RK hmN LmN 6 N1 N2 N3 N4 N5 N6 data).
Qed.
(* at return, the bound res_ok A' BdA follows from RIa (Bal7a.struct_res) *)
Lemma RIa_res rc A : RIa rc A -> res_ok A BdA.
Proof.
intros (HW & HE & HK & HSM & Hl). apply (struct_res hmN LmN 6 2 A); try assumption; unfold hmN, LmN; cbn; lia.
Qed.

(** * ZERO12V's plain_halts from the net harness contract *)


Print Assumptions net_driver_RI.

End NativeWorldImage.
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f YO0g YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o YO04 YL04.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib Require Import ZNet.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA ReaAllocRealloc ReaAllocReallocOK ReaRes RnBig1 Bal2 Bal3 Bal4a Bal5c Bal6b Bal7a Bal7b Bal7i Bal7j DrvBRes NetStart.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VHI.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope mm_scope.

(* Global official composition: specialize the proved family at the actual run. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage OfficialEntryFacts.
#[local] Existing Instance PropExec.fx0.

Theorem zero12v_plain_halts_net :
  (forall image : NativeRunImage,
    @tgt_harness_contract_r image (zero12v_HI (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs image)) RIa BdA) -> Statements.plain_halts.
Proof.
  intros H.
  apply (plain_halts_from_harness_r
    (fun image => zero12v_HI (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs image)) (fun image => RIa) BdA).
  - intros image. apply zero12v_hi_local.
  - intros image. apply zero12v_hw_check.
  - intros image. apply zero12v_HI_img.
  - intros image. apply net_driver_RI.
  - exact H.
Qed.
