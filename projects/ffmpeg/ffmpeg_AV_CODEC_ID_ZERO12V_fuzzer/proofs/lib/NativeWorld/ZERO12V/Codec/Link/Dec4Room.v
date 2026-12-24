(* SPDX-License-Identifier: MIT *)
(** Dec4Room: the allocator room the decode rule's success class needs, from the driver's resource context.

    The success class of the joined ff_get_buffer contract ([FgbSok3.fgb2_cls], [FgbOkPre.GBpre_ok]) asks for
    [res_ok A b0], three [room3] steps along [rb3] for the nine buffer allocations of fuzz_get_buffer2, and
    [room (rb_fgb2 b0 w ht) 72] for the FrameDecodeData block.  The driver's rule soundness ([mruleL_okG]) gives, at a
    call node, [rctx hmax Lm sb Ub Mg N] (whose room clause is [room (bnd_small (Ub + Mg) hmax Lm sb) N]: ONE
    allocation of at most N at the structural bound) and [RK hmax Lm Ub A g] with [g <= Mg].

    This is NOT enough for the chain for an arbitrary rctx: the chain form charges every allocation 65 to the hand
    count and two pages to brk ([rb_malloc]), while [bnd_small M] keeps both at [hmax] / [brkb hmax sb] for every M;
    so the slot clause ([rb_cnt + rb_brk / PGSZ + shcap rb_hand + 5 <= MG_SLOTS]) and [2 PGSZ shcap rb_hand <= MG_REQ]
    of [room] at the ninth step are not implied by the same clauses at [bnd_small (Ub + Mg)] (a parameter choice
    meeting those with equality is an rctx for which the chain fails).  Hence the explicit side condition [Q4]:

      Q4 hmax Lm sb Ub Mg N := room (bKb (bnd_small (Ub + Mg) hmax Lm sb) 9) NMAX

    ([bKb b k] = b advanced k times by the largest step: bytes [k * LM], count k, hand [65 k], brk [2 PGSZ k]).

      [q4_rooms]   Q4 and the RK / rctx facts at the call give the whole room clause of the success class at
                   [b0 = bnd_small (Ub + Mg) hmax Lm sb], for any three sizes <= NMAX;
      [q4_zero12v]   the harness's parameters (hmax 8000, Lm = 2^28 + 8192, sb 6, Ub 2, N = 2^28 + 64) meet Q4 for every
                   Mg with 2 + Mg <= 50 (ZERO12VLarge uses Mg = TL_MG = 30; rctx's own [Hhmax] limits 2 + Mg to 74);
      [sizes_nmax] the three buffer sizes are <= NMAX in the success class (w, ht in [1, 16384], w ht <= 2^24). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YM06 YM02 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO02 YO0n YO0p YO03 YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Bal7a SmallMapBudget DrvBRes.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.RoomChain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith.
Import ListNotations.
Open Scope Z_scope.

Module RC := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.RoomChain.
Module AF := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.

Section a. Context {fx : LinuxProcessSemantics.Common.PropExec.FPState} {rc : YM05.RunCeil}.
Definition bKb (b : rbound) (k : Z) : rbound :=
  RB (rb_bytes b + k * RC.LM) (rb_cnt b + k) (rb_hand b + 65 * k) (rb_brk b + 2 * PGSZ * k).
(* the side condition on the driver's resource parameters *)
Definition Q4 (hmax Lm sb : Z) (Ub Mg : nat) (N : Z) : Prop :=
  room (bKb (bnd_small (Ub + Mg) hmax Lm sb) 9) RC.NMAX.

Lemma bKb_step : forall b0 b k n, rb_le b (bKb b0 k) -> 0 <= n <= RC.NMAX -> rb_le (rb_malloc b n) (bKb b0 (k + 1)).
Proof.
intros b0 b k n (H1 & H2 & H3 & H4) Hn. pose proof (RC.mdelta_le n Hn).
unfold rb_le, rb_malloc, bKb in *. cbn [rb_bytes rb_cnt rb_hand rb_brk] in *. unfold PGSZ in *. lia.
Qed.
Lemma bKb_mono : forall b0 k k', 0 <= k <= k' -> rb_le (bKb b0 k) (bKb b0 k').
Proof. intros b0 k k' H. unfold rb_le, bKb, RC.LM, PGSZ. cbn [rb_bytes rb_cnt rb_hand rb_brk]. nia. Qed.
Lemma bKb_room : forall b0 b k n, room (bKb b0 9) RC.NMAX -> rb_le b (bKb b0 k) -> 0 <= k <= 9 -> 0 <= n <= RC.NMAX ->
  room b n.
Proof.
intros b0 b k n HQ Hb Hk Hn. apply (room_mono b (bKb b0 9) n RC.NMAX); [|exact Hn | exact HQ].
exact (rb_le_trans _ _ _ Hb (bKb_mono b0 k 9 Hk)).
Qed.
Lemma bKb_rb3 : forall b0 b k n, rb_le b (bKb b0 k) -> 0 <= n <= RC.NMAX -> rb_le (AF.rb3 b n) (bKb b0 (k + 3)).
Proof.
intros b0 b k n Hb Hn. unfold AF.rb3. replace (k + 3) with (k + 1 + 1 + 1) by lia.
apply bKb_step; [apply bKb_step; [apply bKb_step; [exact Hb | exact Hn] | unfold RC.NMAX; lia] | unfold RC.NMAX; lia].
Qed.
Lemma bKb_room3 : forall b0 b k n, room (bKb b0 9) RC.NMAX -> rb_le b (bKb b0 k) -> 0 <= k <= 6 -> 0 <= n <= RC.NMAX ->
  RC.room3 b n.
Proof.
intros b0 b k n HQ Hb Hk Hn. split; [exact (bKb_room b0 b k n HQ Hb ltac:(lia) Hn)|]. split.
- apply (bKb_room b0 _ (k + 1)); [exact HQ | apply bKb_step; assumption | lia | unfold RC.NMAX; lia].
- apply (bKb_room b0 _ (k + 1 + 1)); [exact HQ | apply bKb_step; [apply bKb_step; assumption | unfold RC.NMAX; lia] | lia
    | unfold RC.NMAX; lia].
Qed.

(* the room clause of the success class at b0 = bnd_small (Ub + Mg) hmax Lm sb *)
Theorem q4_rooms : forall hmax Lm sb Ub Mg N A g n1 n2 n3,
  Q4 hmax Lm sb Ub Mg N -> 0 <= sb -> hmax < 101 * (2 ^ (sb + 1) - 2 - sb) -> 0 <= Lm ->
  RK hmax Lm Ub A g -> (g <= Mg)%nat -> 0 <= n1 <= RC.NMAX -> 0 <= n2 <= RC.NMAX -> 0 <= n3 <= RC.NMAX ->
  let b0 := bnd_small (Ub + Mg) hmax Lm sb in
  res_ok A b0 /\ RC.room3 b0 n1 /\ RC.room3 (AF.rb3 b0 n1) n2 /\ RC.room3 (AF.rb3 (AF.rb3 b0 n1) n2) n3 /\
  room (AF.rb3 (AF.rb3 (AF.rb3 b0 n1) n2) n3) 72.
Proof.
intros hmax Lm sb Ub Mg N A g n1 n2 n3 HQ Hsb Hsbh HLm (HW & HE & HK & HSM & Hl) Hg H1 H2 H3 b0.
assert (H0 : rb_le b0 (bKb b0 0)) by (unfold rb_le, bKb; cbn [rb_bytes rb_cnt rb_hand rb_brk]; lia).
pose proof (bKb_rb3 b0 b0 0 n1 H0 H1) as L1. pose proof (bKb_rb3 b0 _ _ n2 L1 H2) as L2.
pose proof (bKb_rb3 b0 _ _ n3 L2 H3) as L3. cbn [Z.add] in L1, L2, L3.
split; [apply struct_res_small; try assumption; lia|].
split; [exact (bKb_room3 b0 b0 0 n1 HQ H0 ltac:(lia) H1)|].
split; [exact (bKb_room3 b0 _ 3 n2 HQ L1 ltac:(lia) H2)|].
split; [exact (bKb_room3 b0 _ 6 n3 HQ L2 ltac:(lia) H3)|].
exact (bKb_room b0 _ 9 72 HQ L3 ltac:(lia) ltac:(unfold RC.NMAX; lia)).
Qed.

(* the harness's parameters meet Q4 *)
Lemma q4_50 : room (bKb (bnd_small 50 8000 (2 ^ 28 + 8192) 6) 9) RC.NMAX.
Proof.
unfold room, bKb, bnd_small, RC.NMAX, RC.LM, SMALL_LIMIT, brkb, shcap, page_round, MG_LIVE, MG_SLOTS, MG_REQ, MMAX, PGSZ,
  IB, UNIT, METAS_PER_AREA. cbn; lia.
Qed.
Lemma bnd_small_mono : forall M M' hmax Lm sb, (M <= M')%nat -> 0 <= Lm -> rb_le (bnd_small M hmax Lm sb) (bnd_small M' hmax Lm sb).
Proof. intros M M' hmax Lm sb H HL. unfold rb_le, bnd_small, SMALL_LIMIT. cbn [rb_bytes rb_cnt rb_hand rb_brk]. nia. Qed.
Theorem q4_zero12v : forall (Mg : nat) N, (2 + Mg <= 50)%nat -> Q4 8000 (2 ^ 28 + 8192) 6 2 Mg N.
Proof.
intros Mg N HM. unfold Q4. apply (room_mono _ (bKb (bnd_small 50 8000 (2 ^ 28 + 8192) 6) 9) _ RC.NMAX);
  [| unfold RC.NMAX; lia | exact q4_50].
pose proof (bnd_small_mono (2 + Mg) 50 8000 (2 ^ 28 + 8192) 6 HM ltac:(lia)) as (B1 & B2 & B3 & B4).
unfold rb_le, bKb in *. cbn [rb_bytes rb_cnt rb_hand rb_brk] in *. lia.
Qed.

(* the three buffer sizes of fuzz_get_buffer2 in the success class *)
Lemma sizes_nmax : forall w ht, 1 <= w <= 16384 -> 1 <= ht <= 16384 -> w * ht <= 2 ^ 24 ->
  0 <= sz0 w ht <= RC.NMAX /\ 0 <= sz12 w ht <= RC.NMAX.
Proof.
intros w ht Hw Hh Hp.
destruct (aw_facts w Hw) as (A1 & _ & A3). destruct (ah_facts ht Hh) as (B1 & B2).
unfold sz0, sz12. rewrite (ls0_eq w Hw), (ls12_eq w Hw). unfold RC.NMAX.
assert (aw w * ah ht <= (w + 15) * (ht + 31)) by (apply Z.mul_le_mono_nonneg; lia).
split; nia.
Qed.
End a.
Print Assumptions q4_rooms.
Print Assumptions q4_zero12v.
