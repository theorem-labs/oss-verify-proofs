(* SPDX-License-Identifier: MIT *)
(* the snprintf bridge's runtime section hypotheses at B's runtime instance RTA (B/RT_rep).  The proofs are the A
   text's, word for word; the imports are B's runtime tier (B/Layout, B/RT_iface, B/RT_state, B/RT_rep; B/F_achk for
   the shadow bounds), A/Shadow and A/R_sizeclass shared (one home: B/RT_state imports A/R_sizeclass too).
   r2 (f6l): + A/R_sizeclass (t21: `needed` was not found).
   - AF_LSH (rta_live_shadow): every live chunk lies outside the shadow.
   - AF_LHI (rta_live_segtop): every live chunk lies at or above SEGTOP_A (B/RT_iface's 0x607000). *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import R_sizeclass.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_state RT_rep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require F_achk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** a secondary chunk of at least 64513 bytes leaves its map's first 6144 bytes and the chunk inside the map *)
Lemma smsz_room : forall n, 64513 <= n -> 6144 + n <= smsz n.
Proof.
  intros n Hn. unfold smsz, needed, rounded, rz_size, rz_log, pg_up.
  rewrite (Z.max_l n 1), (Z.max_l n 8) by lia.
  repeat match goal with |- context [n <=? ?k] => replace (n <=? k) with false by (symmetry; apply Z.leb_gt; lia) end.
  change (16 * 2 ^ 7) with 2048. Z.div_mod_to_equations. lia.
Qed.

Lemma rta_live_shadow_A : forall (Σ : rtsA) (m : mem) p n, ART_A Σ m -> In (p, n) (live Σ) ->
  p + n <= F_achk.SHADOW_LO \/ F_achk.SHADOW_HI <= p.
Proof.
  intros Σ m p n HA Hin. destruct HA as ((LAY & REGS & LIVE & SEC & _) & _).
  destruct LAY as (_ & _ & _ & _ & GPRB & _ & SBR & _).
  destruct GPRB as (P0 & _ & _ & PSH & _).
  destruct LIVE as (_ & _ & LIN & _).
  unfold F_achk.SHADOW_LO, F_achk.SHADOW_HI. unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in *.
  destruct (LIN p n Hin) as [(c & i & Hc & NTH & ->)|(s & Hs & _ & SN & ->)].
  - right. destruct REGS as (RW & _). destruct (RW c Hc) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FST & _).
    rewrite Forall_forall in FST. pose proof (FST _ (nth_error_In _ _ NTH)) as (N1 & CS & _).
    assert (RZ : 0 <= rz_size n) by (unfold rz_size; pose proof (Z.pow_nonneg 2 (rz_log n) ltac:(lia)); lia).
    pose proof (Z.mul_nonneg_nonneg (Z.of_nat i) (ClassSize c) ltac:(lia) ltac:(lia)) as IC.
    unfold p_ubeg, p_abeg. destruct PSH as [PSH|PSH]; [lia|]. change (2 ^ 32) with 4294967296. lia.
  - destruct SEC as (_ & _ & _ & SFA & _). rewrite Forall_forall in SFA.
    destruct (SFA s Hs) as ((NB & _) & GS & _). destruct GS as (G0 & _ & _ & GSH & _).
    pose proof (smsz_room (s_n s) NB) as SR. unfold s_ubeg. rewrite <- SN.
    unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in GSH.
    destruct GSH as [GSH|GSH]; [left | right]; lia.
Qed.

(** ISnBr's AF_LSH at RTA *)
Lemma rta_live_shadow : forall (Σ : rts RTA) (m : mem) p n, ART RTA Σ m -> In (p, n) (rt_live RTA Σ) ->
  p + n <= F_achk.SHADOW_LO \/ F_achk.SHADOW_HI <= p.
Proof. intros Σ m p n HA Hin. exact (rta_live_shadow_A Σ m p n HA Hin). Qed.

(** every live chunk lies above the image (the A text's argument, at B's SEGTOP_A) *)
Lemma rta_live_segtop_A : forall (Σ : rtsA) (m : mem) p n, ART_A Σ m -> In (p, n) (live Σ) -> SEGTOP_A <= p.
Proof.
  intros Σ m p n HA Hin. destruct HA as ((LAY & REGS & LIVE & SEC & _) & _).
  destruct LAY as (_ & _ & _ & _ & GPRB & _ & SBR & _).
  destruct GPRB as (P0 & _ & _ & PSH & _).
  destruct LIVE as (_ & _ & LIN & _).
  unfold SEGTOP_A. unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in *.
  destruct (LIN p n Hin) as [(c & i & Hc & NTH & ->)|(s & Hs & _ & SN & ->)].
  - destruct REGS as (RW & _). destruct (RW c Hc) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FST & _).
    rewrite Forall_forall in FST. pose proof (FST _ (nth_error_In _ _ NTH)) as (N1 & CS & _).
    assert (RZ : 0 <= rz_size n) by (unfold rz_size; pose proof (Z.pow_nonneg 2 (rz_log n) ltac:(lia)); lia).
    pose proof (Z.mul_nonneg_nonneg (Z.of_nat i) (ClassSize c) ltac:(lia) ltac:(lia)) as IC.
    unfold p_ubeg, p_abeg. destruct PSH as [PSH|PSH]; [lia|]. change (2 ^ 32) with 4294967296. lia.
  - destruct SEC as (_ & _ & _ & SFA & _). rewrite Forall_forall in SFA.
    destruct (SFA s Hs) as ((NB & _) & GS & _). destruct GS as (G0 & _ & _ & _ & GSEG).
    pose proof (smsz_room (s_n s) NB) as SR. unfold s_ubeg. unfold SEGTOP_A in GSEG.
    destruct GSEG as [GSEG|GSEG]; lia.
Qed.

(** the dinit2 bridge's AF_LHI at RTA *)
Lemma rta_live_segtop : forall (Σ : rts RTA) (m : mem) p n, ART RTA Σ m -> In (p, n) (rt_live RTA Σ) -> SEGTOP_A <= p.
Proof. intros Σ m p n HA Hin. exact (rta_live_segtop_A Σ m p n HA Hin). Qed.
