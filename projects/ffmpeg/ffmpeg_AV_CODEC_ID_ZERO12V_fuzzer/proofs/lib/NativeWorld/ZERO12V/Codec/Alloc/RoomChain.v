(* Experiment 15: the harness-side resource bound mapped onto the res_ok / room chain of the allocation contracts.
   The harness invariant gives res_ok A (bnd_small M hmax Lm sb) for at most M live blocks (SmallMapBudget.struct_res_small).
   From B20 = bnd_small 20 8000 (2^28 + 8192) 6 -- the bound at the decode call -- every one of up to twelve further
   allocations of at most 2^28 + 64 bytes has room, whatever their order: rb_malloc is monotone and bounded by bK. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YM06 YM02 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO02 YO0n YO0p YO03 YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Bal7a SmallMapBudget DrvBRes.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.
Import ListNotations.
Open Scope Z_scope.
Section a. Context {fx : LinuxProcessSemantics.Common.PropExec.FPState} {rc : YM05.RunCeil}.
Definition NMAX : Z := 2 ^ 28 + 64.
Definition LM : Z := 2 ^ 28 + 8192.
Definition B20 : rbound := bnd_small 20 8000 LM 6.
Definition bK (k : Z) : rbound :=
  RB (rb_bytes B20 + k * LM) (rb_cnt B20 + k) (rb_hand B20 + 65 * k) (rb_brk B20 + 2 * PGSZ * k).
Lemma mdelta_le : forall n, 0 <= n <= NMAX -> mdelta n <= LM.
Proof.
intros n Hn. unfold mdelta, NMAX, LM in *. destruct (MMAP_THRESHOLD <=? n); [|unfold MMAX; lia].
pose proof (page_round_mono (n + IB + UNIT) (2 ^ 28 + 64 + IB + UNIT) ltac:(lia)) as H.
assert (E : page_round (2 ^ 28 + 64 + IB + UNIT) = 2 ^ 28 + 4096) by (vm_compute; reflexivity). lia.
Qed.
Lemma step_le : forall b k n, rb_le b (bK k) -> 0 <= n <= NMAX -> rb_le (rb_malloc b n) (bK (k + 1)).
Proof.
intros b k n (H1 & H2 & H3 & H4) Hn. pose proof (mdelta_le n Hn). unfold rb_le, rb_malloc, bK in *. cbn [rb_bytes rb_cnt rb_hand rb_brk] in *. unfold PGSZ in *. lia.
Qed.
Lemma bK_mono : forall k k', 0 <= k <= k' -> rb_le (bK k) (bK k').
Proof. intros k k' H. unfold rb_le, bK, LM, PGSZ. cbn [rb_bytes rb_cnt rb_hand rb_brk]. nia. Qed.
Lemma room_bK12 : room (bK 12) NMAX.
Proof.
unfold room, bK, B20, bnd_small, NMAX, LM, SMALL_LIMIT, brkb, shcap, page_round, MG_LIVE, MG_SLOTS, MG_REQ, MMAX, PGSZ, IB, UNIT, METAS_PER_AREA. cbn; lia.
Qed.
Theorem room_k : forall b k n, rb_le b (bK k) -> 0 <= k <= 12 -> 0 <= n <= NMAX -> room b n.
Proof.
intros b k n Hb Hk Hn. apply (room_mono b (bK 12) n NMAX); [|exact Hn | exact room_bK12].
exact (rb_le_trans _ _ _ Hb (bK_mono k 12 Hk)).
Qed.
Definition room3 (b : rbound) (n : Z) : Prop := room b n /\ room (rb_malloc b n) 48 /\ room (rb_malloc (rb_malloc b n) 48) 24.
Lemma rb3_le : forall b k n, rb_le b (bK k) -> 0 <= n <= NMAX -> rb_le (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.rb3 b n) (bK (k + 3)).
Proof.
intros b k n Hb Hn. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.rb3. replace (k + 3) with (k + 1 + 1 + 1) by lia.
apply step_le; [apply step_le; [apply step_le; [exact Hb | exact Hn] | unfold NMAX; lia] | unfold NMAX; lia].
Qed.
Lemma room3_k : forall b k n, rb_le b (bK k) -> 0 <= k <= 9 -> 0 <= n <= NMAX -> room3 b n.
Proof.
intros b k n Hb Hk Hn. split; [exact (room_k b k n Hb ltac:(lia) Hn)|]. split.
- apply (room_k _ (k + 1)); [apply step_le; assumption | lia | unfold NMAX; lia].
- apply (room_k _ (k + 1 + 1)); [apply step_le; [apply step_le; assumption | unfold NMAX; lia] | lia | unfold NMAX; lia].
Qed.
(* fuzz_get_buffer2's nine allocations (three av_buffer_allocz), from any bound below B20; one to three further blocks still fit *)
Theorem fgb2_rooms : forall b0 n1 n2 n3, rb_le b0 B20 -> 0 <= n1 <= NMAX -> 0 <= n2 <= NMAX -> 0 <= n3 <= NMAX ->
  room3 b0 n1 /\ room3 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.rb3 b0 n1) n2 /\ room3 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.rb3 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.rb3 b0 n1) n2) n3 /\
  rb_le (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.rb3 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.rb3 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.rb3 b0 n1) n2) n3) (bK 9).
Proof.
intros b0 n1 n2 n3 Hb H1 H2 H3.
assert (H0 : rb_le b0 (bK 0)) by (destruct Hb as (A1 & A2 & A3 & A4); unfold rb_le, bK; cbn [rb_bytes rb_cnt rb_hand rb_brk]; lia).
pose proof (rb3_le b0 0 n1 H0 H1) as L1. pose proof (rb3_le _ _ n2 L1 H2) as L2. pose proof (rb3_le _ _ n3 L2 H3) as L3.
split; [exact (room3_k b0 0 n1 H0 ltac:(lia) H1)|]. split; [exact (room3_k _ _ n2 L1 ltac:(lia) H2)|].
split; [exact (room3_k _ _ n3 L2 ltac:(lia) H3) | exact L3].
Qed.
(* ---------- back to the harness invariant ---------- *)
(* at the call: the driver's RK invariant with at most 20 live blocks gives res_ok at B20 *)
Lemma RK_res20 : forall Ub A g, RK 8000 LM Ub A g -> (Ub + g <= 20)%nat -> res_ok A B20.
Proof.
intros Ub A g (HW & HE & HK & HSM & Hl) Hg. unfold B20.
apply (struct_res_small 8000 LM 6 20 A); try assumption; [lia | vm_compute; reflexivity | unfold LM; lia | lia].
Qed.
(* after the call: the abstract paths the allocation contracts export advance RK, one RK_malloc per allocation *)
Section link.
Variables (hmax Lm sb N : Z) (Ub Mg : nat).
Hypothesis HLm : 2 ^ 20 <= Lm.
Hypothesis HLN : page_round (N + IB + UNIT) <= Lm.
Hypothesis Hsb : 0 <= sb.
Hypothesis Hsbh : hmax < 101 * (2 ^ (sb + 1) - 2 - sb).
Hypothesis Hhmax : Z.of_nat (64 * (S (Ub + Mg) + 48) + 130) <= hmax.
Hypothesis ROOMK : room (bnd_small (Ub + Mg) hmax Lm sb) N.
Theorem RK_mchain : forall A l A', OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mchain A l A' -> forall g, RK hmax Lm Ub A g -> (g + length l <= Mg)%nat ->
  Forall (fun x => 0 <= snd x <= N) l -> RK hmax Lm Ub A' (g + length l).
Proof.
induction 1 as [A | A p n A1 l A' Hs Hc IH]; intros g HR Hg Hf.
- cbn [length]. rewrite Nat.add_0_r. exact HR.
- cbn [length] in *. inversion Hf as [|? ? Hn Hf']; subst. cbn [snd] in Hn. destruct Hs as (HW1 & (tr & Hp) & Hsp).
  destruct (RK_malloc hmax Lm sb N Ub Mg HLm HLN Hsb Hsbh Hhmax ROOMK A g n HR ltac:(lia) Hn) as [_ K].
  pose proof (K tr p A1 (cpath04_cpath _ _ _ Hp) HW1 Hsp) as HR1.
  replace (g + S (length l))%nat with (S g + length l)%nat by lia. apply IH; [exact HR1 | lia | exact Hf'].
Qed.
End link.
End a.
Print Assumptions fgb2_rooms.
Print Assumptions RK_mchain.
