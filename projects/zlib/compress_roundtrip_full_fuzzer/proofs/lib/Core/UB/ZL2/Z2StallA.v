(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2StallA — IH3, the precise stall, sweep 1 (pc-inflate,           , DRAFT r0, in progress): every leave of
    an arm with no input left, room left, a live return code (RLIVE) and a flush other than BLOCK / TREES is a stall:
    Z2Stall.SCN holds at the leave state. This part: the bit-pulling primitives. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.Z2Stall.
Local Open Scope Z_scope.

(** A NEEDBITS leave keeps the state, the call and the return code, holds fewer than [n] bits, and has no input. *)
Lemma NEEDBITS_k_leave : forall k n w w', NEEDBITS_k k n w = ALeave w' ->
  w_s w' = w_s w /\ w_c w' = w_c w /\ ir_have (w_r w') = 0 /\ ir_bits (w_r w') < n
  /\ ir_ret (w_r w') = ir_ret (w_r w) /\ ir_left (w_r w') = ir_left (w_r w).
Proof.
  induction k as [|k IH]; intros n w w' E; cbn [NEEDBITS_k] in E.
  - unfold aret in E. discriminate E.
  - unfold abind, gr in E. cbv beta iota in E. destruct (ir_bits (w_r w) <? n) eqn:B.
    + unfold abind, PULLBYTE in E. destruct (ir_have (w_r w) =? 0) eqn:H0.
      * injection E as <-. apply Z.ltb_lt in B. apply Z.eqb_eq in H0. repeat split; auto.
      * destruct (IH n _ w' E) as (S1 & C1 & H1 & B1 & R1 & L1). cbn in S1, C1, R1, L1.
        repeat split; auto.
    + unfold aret in E. discriminate E.
Qed.

Lemma NEEDBITS_leave : forall n w w', NEEDBITS n w = ALeave w' ->
  w_s w' = w_s w /\ w_c w' = w_c w /\ ir_have (w_r w') = 0 /\ ir_bits (w_r w') < n
  /\ ir_ret (w_r w') = ir_ret (w_r w) /\ ir_left (w_r w') = ir_left (w_r w).
Proof. intros n w w' E. exact (NEEDBITS_k_leave 8 n w w' E). Qed.

(** A DECODE leave: the looked-up entry (at the leave's hold) needs more bits than are held. *)
Lemma DECODE_k_leave : forall k p index need w w', DECODE_k k p index need w = ALeave w' ->
  w_s w' = w_s w /\ w_c w' = w_c w /\ ir_have (w_r w') = 0
  /\ ir_bits (w_r w') < need (code_at (w_s w') p (index (ir_hold (w_r w'))))
  /\ ir_ret (w_r w') = ir_ret (w_r w) /\ ir_left (w_r w') = ir_left (w_r w).
Proof.
  induction k as [|k IH]; intros p index need w w' E; cbn [DECODE_k] in E.
  - unfold abind, HOLD, gr, gs in E. cbv beta iota in E. discriminate E.
  - unfold abind, HOLD, gr, gs in E. cbv beta iota in E.
    destruct (need (code_at (w_s w) p (index (ir_hold (w_r w)))) <=? ir_bits (w_r w)) eqn:B.
    + unfold aret in E. discriminate E.
    + unfold PULLBYTE in E. destruct (ir_have (w_r w) =? 0) eqn:H0.
      * injection E as <-. apply Z.leb_gt in B. apply Z.eqb_eq in H0. repeat split; auto.
      * destruct (IH p index need _ w' E) as (S1 & C1 & H1 & B1 & R1 & L1). cbn in S1, C1, R1, L1.
        rewrite S1. repeat split; auto. rewrite <- S1. exact B1.
Qed.

(** BITSv reads the low [n] held bits; pulling a byte above bit [bits] keeps them when [n <= bits]. *)
Lemma BITSv_mod : forall x n, 0 <= n <= 32 -> BITSv x n = x mod 2 ^ n.
Proof.
  intros x n Hn. unfold BITSv, zmask, wrap32.
  replace 4294967295 with (Z.ones 32) by reflexivity.
  rewrite Z.land_ones by lia.
  assert (Hm : Z.land (Z.shiftl 1 n - 1) (Z.ones 32) = Z.ones n).
  { rewrite Z.land_ones by lia. rewrite Z.shiftl_1_l. rewrite Z.ones_equiv.
    apply Z.mod_small. split; [| assert (2 ^ n <= 2 ^ 32) by (apply Z.pow_le_mono_r; lia)]; lia. }
  rewrite Hm, Z.land_ones by lia.
  apply Z.mod_mod_divide. exists (2 ^ (32 - n)). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma BITSv_pull : forall h b bits n, 0 <= n <= bits -> n <= 32 ->
  BITSv (wrap64 (h + shl64 b bits)) n = BITSv h n.
Proof.
  intros h b bits n Hn H32. rewrite !BITSv_mod by lia. unfold wrap64, shl64, wrap64.
  replace 18446744073709551615 with (Z.ones 64) by reflexivity.
  rewrite !Z.land_ones by lia. rewrite Z.shiftl_mul_pow2 by lia.
  assert (D : (2 ^ n | 2 ^ 64)) by (exists (2 ^ (64 - n)); rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite (Z.mod_mod_divide _ _ _ D).
  rewrite Zplus_mod. rewrite (Z.mod_mod_divide _ _ _ D).
  replace (b * 2 ^ bits) with (b * 2 ^ (bits - n) * 2 ^ n)
    by (rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia; f_equal; f_equal; lia).
  rewrite Z_mod_mult, Z.add_0_r, Zmod_mod. reflexivity.
Qed.

(** A DECODE leave keeps the low [n] held bits of its start, for [n] at most the bits held at its start, and the
    held count only grows (while it stays far below 2^32). *)
Lemma DECODE_k_leave_hold : forall k p index need w w' n, DECODE_k k p index need w = ALeave w' ->
  (forall e, need e <= 1000) -> 0 <= n <= ir_bits (w_r w) -> n <= 32 ->
  BITSv (ir_hold (w_r w')) n = BITSv (ir_hold (w_r w)) n /\ ir_bits (w_r w) <= ir_bits (w_r w').
Proof.
  induction k as [|k IH]; intros p index need w w' n E Hneed Hn H32; cbn [DECODE_k] in E.
  - unfold abind, HOLD, gr, gs in E. cbv beta iota in E. discriminate E.
  - unfold abind, HOLD, gr, gs in E. cbv beta iota in E.
    destruct (need (code_at (w_s w) p (index (ir_hold (w_r w)))) <=? ir_bits (w_r w)) eqn:B.
    + unfold aret in E. discriminate E.
    + apply Z.leb_gt in B. pose proof (Hneed (code_at (w_s w) p (index (ir_hold (w_r w))))) as HN.
      unfold PULLBYTE in E. destruct (ir_have (w_r w) =? 0).
      * injection E as <-. split; [reflexivity | lia].
      * set (w1 := wset_r w _) in E.
        assert (B1 : ir_bits (w_r w1) = ir_bits (w_r w) + 8).
        { subst w1. cbn. apply wrap32_id. lia. }
        destruct (IH p index need w1 w' n E Hneed ltac:(lia) H32) as (E1 & L1).
        split; [| lia]. rewrite E1. subst w1. cbn. apply BITSv_pull; lia.
Qed.

(** A DECODE that returns: the state is kept, the entry is read at the final hold, and either the entry's need is
    met or the fuel ran out after [k] pulls of 8 bits each. *)
Lemma DECODE_k_run : forall k p index need w here w1, DECODE_k k p index need w = ARun here w1 ->
  (forall e, need e <= 1000) -> 0 <= ir_bits (w_r w) ->
  w_s w1 = w_s w /\ here = code_at (w_s w) p (index (ir_hold (w_r w1)))
  /\ (need here <= ir_bits (w_r w1) \/ ir_bits (w_r w) + 8 * Z.of_nat k <= ir_bits (w_r w1)).
Proof.
  induction k as [|k IH]; intros p index need w here w1 E Hneed H0; cbn [DECODE_k] in E.
  - unfold abind, HOLD, gr, gs in E. cbv beta iota in E. injection E as <- <-.
    split; [reflexivity|]. split; [reflexivity|]. right. lia.
  - unfold abind, HOLD, gr, gs in E. cbv beta iota in E.
    destruct (need (code_at (w_s w) p (index (ir_hold (w_r w)))) <=? ir_bits (w_r w)) eqn:B.
    + unfold aret in E. injection E as <- <-. apply Z.leb_le in B.
      split; [reflexivity|]. split; [reflexivity|]. left. exact B.
    + apply Z.leb_gt in B. pose proof (Hneed (code_at (w_s w) p (index (ir_hold (w_r w))))) as HN.
      unfold PULLBYTE in E. destruct (ir_have (w_r w) =? 0); [discriminate E|].
      set (w2 := wset_r w _) in E.
      assert (B2 : ir_bits (w_r w2) = ir_bits (w_r w) + 8) by (subst w2; cbn; apply wrap32_id; lia).
      destruct (IH p index need w2 here w1 E Hneed ltac:(lia)) as (S1 & H1 & D1).
      assert (S2 : w_s w2 = w_s w) by (subst w2; reflexivity).
      rewrite S2 in S1, H1. split; [exact S1|]. split; [exact H1|].
      destruct D1 as [D1|D1]; [left; exact D1 | right; rewrite B2 in D1; lia].
Qed.

(** ** The sweep's postcondition and composition rules *)

(** A leave's return code that is neither the end nor a data error (r1: was [= Z_OK]; a call that answers Z_OK or
    Z_BUF_ERROR gives exactly this at its loop's leave, since only DONE and BAD leave with another code). *)
Definition RLIVE (r : Z) : Prop := r <> Z_STREAM_END /\ r <> Z_DATA_ERROR.

Definition SL (fl : Z) (w : iw) : Prop :=
  ir_have (w_r w) = 0 -> ir_left (w_r w) <> 0 -> RLIVE (ir_ret (w_r w)) -> fl <> Z_BLOCK -> fl <> Z_TREES ->
  SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)).

Definition spost {A} (fl : Z) (a : ares A) : Prop := match a with ALeave w' => SL fl w' | _ => True end.

(** [SA P m]: from any state with [P], a leave of [m] is a stall. *)
Definition SA {A} (fl : Z) (P : iw -> Prop) (m : AM A) : Prop := forall w, P w -> spost fl (m w).

(** [NL m]: [m] never leaves, and [KM m]: an ARun of [m] keeps the mode. *)
Definition NL {A} (m : AM A) : Prop := forall w w', m w <> ALeave w'.
Definition KM {A} (m : AM A) : Prop := forall w a w', m w = ARun a w' -> is_mode (w_s w') = is_mode (w_s w).

Section Rules.
Context {A B : Type}.
Variable fl : Z.

Lemma SA_bind : forall (P : iw -> Prop) (Q : A -> iw -> Prop) (m : AM A) (f : A -> AM B),
  (forall w, P w -> spost fl (m w) /\ forall a w', m w = ARun a w' -> Q a w') ->
  (forall a, SA fl (Q a) (f a)) -> SA fl P (abind m f).
Proof.
  intros P Q m f H Hf w Hw. unfold abind. destruct (H w Hw) as [H1 H2].
  destruct (m w) as [a w'|w'|rc w'] eqn:E; cbn in *; auto. exact (Hf a w' (H2 a w' eq_refl)).
Qed.

Lemma SA_if : forall (P : iw -> Prop) (b : bool) (m1 m2 : AM A), SA fl P m1 -> SA fl P m2 -> SA fl P (if b then m1 else m2).
Proof. intros P [|] m1 m2 H1 H2; assumption. Qed.

Lemma SA_ret : forall (P : iw -> Prop) (a : A), SA fl P (aret a).
Proof. intros P a w _. exact I. Qed.

(** A step that never leaves and keeps the mode, then [f]. *)
Lemma SA_pure_then : forall (M : Z) (m : AM A) (f : A -> AM B), NL m -> KM m ->
  (forall a, SA fl (fun w => is_mode (w_s w) = M) (f a)) -> SA fl (fun w => is_mode (w_s w) = M) (abind m f).
Proof.
  intros M m f Hn Hk Hf. apply (SA_bind (fun w => is_mode (w_s w) = M) (fun _ w' => is_mode (w_s w') = M)).
  - intros w Hw. split.
    + destruct (m w) as [a w'|w'|rc w'] eqn:E; cbn; [exact I | exfalso; exact (Hn w w' E) | exact I].
    + intros a w' E. rewrite (Hk w a w' E). exact Hw.
  - exact Hf.
Qed.

(** Any step that never leaves, then [f] with no precondition. *)
Lemma SA_nl_then : forall (P : iw -> Prop) (m : AM A) (f : A -> AM B), NL m ->
  (forall a, SA fl (fun _ => True) (f a)) -> SA fl P (abind m f).
Proof.
  intros P m f Hn Hf. apply (SA_bind P (fun _ _ => True)).
  - intros w Hw. split; [| intros; exact I].
    destruct (m w) as [a w'|w'|rc w'] eqn:E; cbn; [exact I | exfalso; exact (Hn w w' E) | exact I].
  - exact Hf.
Qed.
End Rules.

Lemma NEEDBITS_k_run : forall k n w a w', NEEDBITS_k k n w = ARun a w' -> w_s w' = w_s w.
Proof.
  induction k as [|k IH]; intros n w a w' E; cbn [NEEDBITS_k] in E.
  - unfold aret in E. injection E as _ <-. reflexivity.
  - unfold abind, gr in E. cbv beta iota in E. destruct (ir_bits (w_r w) <? n).
    + unfold abind, PULLBYTE in E. destruct (ir_have (w_r w) =? 0); [discriminate E|].
      rewrite (IH n _ a w' E). reflexivity.
    + unfold aret in E. injection E as _ <-. reflexivity.
Qed.

(** The arm's own NEEDBITS at its entry mode [M], whose need covers [n]. *)
Lemma SA_NEEDBITS_then : forall fl {B} (M n : Z) (k : AM B),
  (forall s h b, is_mode s = M -> b < n -> SCN s h b) ->
  SA fl (fun w => is_mode (w_s w) = M) k -> SA fl (fun w => is_mode (w_s w) = M) (NEEDBITS n ;; k)%am.
Proof.
  intros fl B M n k Hn Hk. apply (SA_bind fl (fun w => is_mode (w_s w) = M) (fun _ w' => is_mode (w_s w') = M)).
  - intros w Hw. split.
    + destruct (NEEDBITS n w) as [a w'|w'|rc w'] eqn:E; cbn; [exact I | | exact I].
      destruct (NEEDBITS_leave n w w' E) as (S1 & _ & H0 & B1 & _ & _). intros _ _ _ _ _.
      apply Hn; [rewrite S1; exact Hw | exact B1].
    + intros a w' E. rewrite (NEEDBITS_k_run 8 n w a w' E). exact Hw.
  - intros _. exact Hk.
Qed.

(** [set_mode M'] then an arm stated at [M']. *)
Lemma SA_set_mode_then : forall fl {B} (P : iw -> Prop) (M' : Z) (k : AM B),
  SA fl (fun w => is_mode (w_s w) = M') k -> SA fl P (set_mode M' ;; k)%am.
Proof.
  intros fl B P M' k Hk w Hw. unfold abind, set_mode, us. cbv beta iota. apply Hk. cbn. reflexivity.
Qed.

(** ** Pure steps: they never leave, and (for those that touch the state) keep the mode *)

Lemma NL_gs : forall {A} (f : inflate_state -> A), NL (gs f).
Proof. intros A f w w' E. discriminate E. Qed.
Lemma NL_gr : forall {A} (f : iregs -> A), NL (gr f).
Proof. intros A f w w' E. discriminate E. Qed.
Lemma NL_gc : forall {A} (f : icall -> A), NL (gc f).
Proof. intros A f w w' E. discriminate E. Qed.
Lemma NL_us : forall f, NL (us f).
Proof. intros f w w' E. discriminate E. Qed.
Lemma NL_uc : forall f, NL (uc f).
Proof. intros f w w' E. discriminate E. Qed.
Lemma NL_ur : forall f, NL (ur f).
Proof. intros f w w' E. discriminate E. Qed.
Lemma NL_aget : NL aget.
Proof. intros w w' E. discriminate E. Qed.
Lemma NL_amodify : forall f, NL (amodify f).
Proof. intros f w w' E. discriminate E. Qed.
Lemma NL_crc_input : forall n, NL (crc_input n).
Proof. intros n w w' E. discriminate E. Qed.
Lemma NL_aux : forall iv f, NL (aux iv f).
Proof. intros iv f w w' E. unfold aux in E. destruct (iv_aux iv); discriminate E. Qed.

Lemma KM_gs : forall {A} (f : inflate_state -> A), KM (gs f).
Proof. intros A f w a w' E. injection E as _ <-. reflexivity. Qed.
Lemma KM_gr : forall {A} (f : iregs -> A), KM (gr f).
Proof. intros A f w a w' E. injection E as _ <-. reflexivity. Qed.
Lemma KM_gc : forall {A} (f : icall -> A), KM (gc f).
Proof. intros A f w a w' E. injection E as _ <-. reflexivity. Qed.
Lemma KM_uc : forall f, KM (uc f).
Proof. intros f [s c r] a w' E. injection E as _ <-. reflexivity. Qed.
Lemma KM_ur : forall f, KM (ur f).
Proof. intros f [s c r] a w' E. injection E as _ <-. reflexivity. Qed.
Lemma KM_aget : KM aget.
Proof. intros w a w' E. injection E as _ <-. reflexivity. Qed.
Lemma KM_crc_input : forall n, KM (crc_input n).
Proof. intros n [s c r] a w' E. unfold crc_input in E. injection E as _ <-. reflexivity. Qed.
Lemma KM_us : forall f, (forall s, is_mode (f s) = is_mode s) -> KM (us f).
Proof. intros f Hf [s c r] a w' E. injection E as _ <-. cbn. apply Hf. Qed.
(** ** State-predicate form: [SAs fl Ps m], the precondition reads the state only *)

Definition SAs {A} (fl : Z) (Ps : inflate_state -> Prop) (m : AM A) : Prop := SA fl (fun w => Ps (w_s w)) m.

Section SRules.
Context {A B : Type}.
Variable fl : Z.

Lemma SAs_ret : forall Ps (a : A), SAs fl Ps (aret a).
Proof. intros Ps a w _. exact I. Qed.

Lemma SAs_gs_then : forall Ps (g : inflate_state -> A) (f : A -> AM B),
  (forall a, SAs fl (fun s => Ps s /\ g s = a) (f a)) -> SAs fl Ps (abind (gs g) f).
Proof. intros Ps g f H w Hw. unfold abind, gs. cbv beta iota. apply (H (g (w_s w))). split; [exact Hw | reflexivity]. Qed.

Lemma SAs_nl_then : forall Ps (m : AM A) (f : A -> AM B), NL m ->
  (forall a, SAs fl (fun _ => True) (f a)) -> SAs fl Ps (abind m f).
Proof.
  intros Ps m f Hn Hf w Hw. unfold abind. destruct (m w) as [a w'|w'|rc w'] eqn:E; cbn.
  - exact (Hf a w' I).
  - exfalso. exact (Hn w w' E).
  - exact I.
Qed.

Lemma SAs_keep_then : forall Ps (m : AM A) (f : A -> AM B), NL m ->
  (forall w a w', Ps (w_s w) -> m w = ARun a w' -> Ps (w_s w')) ->
  (forall a, SAs fl Ps (f a)) -> SAs fl Ps (abind m f).
Proof.
  intros Ps m f Hn Hk Hf w Hw. unfold abind. destruct (m w) as [a w'|w'|rc w'] eqn:E; cbn.
  - exact (Hf a w' (Hk w a w' Hw E)).
  - exfalso. exact (Hn w w' E).
  - exact I.
Qed.
End SRules.

Lemma SAs_NEEDBITS_then : forall fl {B} Ps (n : Z) (k : AM B),
  (forall s h b, Ps s -> b < n -> SCN s h b) -> SAs fl Ps k -> SAs fl Ps (NEEDBITS n ;; k)%am.
Proof.
  intros fl B Ps n k Hn Hk w Hw. unfold abind. destruct (NEEDBITS n w) as [a w'|w'|rc w'] eqn:E; cbn.
  - apply Hk. rewrite (NEEDBITS_k_run 8 n w a w' E). exact Hw.
  - destruct (NEEDBITS_leave n w w' E) as (S1 & _ & H0 & B1 & _ & _). intros _ _ _ _ _.
    apply Hn; [rewrite S1; exact Hw | exact B1].
  - exact I.
Qed.

Lemma SAs_set_mode_then : forall fl {B} Ps (M' : Z) (k : AM B),
  SAs fl (fun s => is_mode s = M') k -> SAs fl Ps (set_mode M' ;; k)%am.
Proof.
  intros fl B Ps M' k Hk w Hw. unfold abind, set_mode, us. cbv beta iota. apply Hk. cbn. reflexivity.
Qed.

Lemma SAs_aleave_flush : forall fl {B} Ps, fl = Z_BLOCK \/ fl = Z_TREES -> SAs fl Ps (@aleave B).
Proof.
  intros fl B Ps [E|E] w _; cbn; intros _ _ _ HB HT; [exfalso; exact (HB E) | exfalso; exact (HT E)].
Qed.

(** NL composes, and the helper steps of the arms never leave. *)
Lemma NL_bind : forall {A B} (m : AM A) (f : A -> AM B), NL m -> (forall a, NL (f a)) -> NL (abind m f).
Proof.
  intros A B m f Hm Hf w w' E. unfold abind in E. destruct (m w) as [a w1|w1|rc w1] eqn:Em.
  - exact (Hf a w1 w' E).
  - exact (Hm w w1 Em).
  - discriminate E.
Qed.
Lemma NL_ret : forall {A} (a : A), NL (aret a).
Proof. intros A a w w' E. discriminate E. Qed.

Lemma NL_set_mode : forall m, NL (set_mode m). Proof. intros m. apply NL_us. Qed.
Lemma NL_set_msg : forall m, NL (set_msg m). Proof. intros m. apply NL_uc. Qed.
Lemma NL_go_bad : forall m, NL (go_bad m).
Proof. intros m. unfold go_bad. apply NL_bind; [apply NL_set_msg | intros _; apply NL_set_mode]. Qed.
Lemma NL_set_adler_check : forall v, NL (set_adler_check v).
Proof. intros v. unfold set_adler_check. apply NL_bind; [apply NL_us | intros _; apply NL_uc]. Qed.
Lemma NL_BITS : forall n, NL (BITS n). Proof. intros n. apply NL_gr. Qed.
Lemma NL_HOLD : NL HOLD. Proof. apply NL_gr. Qed.
Lemma NL_DROPBITS : forall n, NL (DROPBITS n). Proof. intros n. apply NL_ur. Qed.
Lemma NL_INITBITS : NL INITBITS. Proof. apply NL_ur. Qed.
Lemma NL_BYTEBITS : NL BYTEBITS. Proof. apply NL_ur. Qed.
Lemma NL_CRC2 : forall v, NL (CRC2 v). Proof. intros v. apply NL_us. Qed.
Lemma NL_CRC4 : forall v, NL (CRC4 v). Proof. intros v. apply NL_us. Qed.
Lemma NL_set_back : forall iv v, NL (set_back iv v). Proof. intros iv v. apply NL_aux. Qed.
Lemma NL_add_back : forall iv v, NL (add_back iv v). Proof. intros iv v. apply NL_aux. Qed.
Lemma NL_set_lens : forall i v, NL (set_lens i v). Proof. intros i v. apply NL_us. Qed.
Lemma NL_lens_repeat : forall c l, NL (lens_repeat c l). Proof. intros c l. apply NL_us. Qed.

Lemma SAs_of_NL : forall fl {A} Ps (m : AM A), NL m -> SAs fl Ps m.
Proof.
  intros fl A Ps m Hn w _. destruct (m w) as [a w'|w'|rc w'] eqn:E; cbn; [exact I | exfalso; exact (Hn w w' E) | exact I].
Qed.

Lemma KM_aux : forall iv f, (forall s, is_mode (f s) = is_mode s) -> KM (aux iv f).
Proof.
  intros iv f Hf w a w' E. unfold aux in E. destruct (iv_aux iv).
  - exact (KM_us f Hf w a w' E).
  - injection E as _ <-. reflexivity.
Qed.

(** ** The arms, in dependency order (non-decoding ones; the decoding arms LEN / DIST / CODELENS and the register-
    guarded LIT / MATCH / COPY / gzip-name ones follow) *)

Ltac nl_prim :=
  first [ apply NL_gs | apply NL_gr | apply NL_gc | apply NL_us | apply NL_uc | apply NL_ur | apply NL_aget
        | apply NL_amodify | apply NL_crc_input | apply NL_aux | apply NL_set_msg | apply NL_go_bad
        | apply NL_set_adler_check | apply NL_BITS | apply NL_HOLD | apply NL_DROPBITS | apply NL_INITBITS
        | apply NL_BYTEBITS | apply NL_CRC2 | apply NL_CRC4 | apply NL_set_back | apply NL_add_back | apply NL_set_lens
        | apply NL_lens_repeat | apply NL_ret | apply NL_set_mode ].

Ltac scn_side :=
  let s := fresh "s" in let h := fresh "h" in let b := fresh "b" in let Hp := fresh "Hp" in let Hb := fresh "Hb" in
  intros s h b Hp Hb;
  repeat match goal with H : _ /\ _ |- _ => destruct H | H : _ \/ _ |- _ => destruct H end;
  subst; unfold SCN;
  repeat match goal with H : negb _ = false |- _ => apply negb_false_iff in H end;
  repeat match goal with H : (_ =? _) = true |- _ => apply Z.eqb_eq in H end;
  repeat match goal with H : is_mode _ = _ |- _ => rewrite H end;
  cbv beta iota zeta delta [HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY
                            TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC
                            Z.eqb Pos.eqb orb];
  repeat split; try lia;
  repeat match goal with H : (_ =? _) = false |- _ => apply Z.eqb_neq in H end;
  repeat match goal with H : negb _ = true |- _ => apply negb_true_iff in H end;
  repeat match goal with H : (_ =? _) = false |- _ => apply Z.eqb_neq in H end;
  try assumption; try lia.

Lemma SAs_bind_any : forall fl {A B} Ps (m : AM A) (f : A -> AM B),
  SAs fl Ps m -> (forall a, SAs fl (fun _ => True) (f a)) -> SAs fl Ps (abind m f).
Proof.
  intros fl A B Ps m f Hm Hf w Hw. specialize (Hm w Hw). unfold abind.
  destruct (m w) as [a w'|w'|rc w']; cbn in *; [exact (Hf a w' I) | exact Hm | exact I].
Qed.

Lemma SAs_assoc : forall fl {A B C} Ps (m : AM A) (f : A -> AM B) (g : B -> AM C),
  SAs fl Ps (abind m (fun x => abind (f x) g)) -> SAs fl Ps (abind (abind m f) g).
Proof.
  intros fl A B C Ps m f g H w Hw. specialize (H w Hw). unfold abind in *. destruct (m w); exact H.
Qed.

Lemma SAs_areturn : forall fl {A} Ps rc, SAs fl Ps (@areturn A rc).
Proof. intros fl A Ps rc w _. exact I. Qed.

Ltac sa :=
  repeat first
    [ assumption
    | apply SAs_ret
    | apply SAs_areturn
    | (apply SAs_NEEDBITS_then; [scn_side |])
    | apply SAs_set_mode_then
    | (apply SAs_gs_then; intros ?)
    | (apply SAs_nl_then; [nl_prim | intros ?])
    | (apply SAs_of_NL; nl_prim)
    | match goal with
      | |- SAs _ _ (if ?b then _ else _) => let E := fresh "E" in destruct b eqn:E
      | |- SAs _ _ (match ?x with _ => _ end) => destruct x
      | |- SAs _ _ (abind (if ?b then _ else _) _) => let E := fresh "E" in destruct b eqn:E
      | |- SAs _ _ (abind (abind _ _) _) => apply SAs_assoc
      end
    | (apply SAs_bind_any; [| intros ?]) ].

Section Arms.
Variable iv : ivariant.
Variable fl : Z.

Lemma SA_DONE : SAs fl (fun s => is_mode s = DONE) arm_DONE.
Proof. intros w _. unfold arm_DONE, abind, ur, aleave. cbn. intros _ _ [R _]. exfalso. apply R. reflexivity. Qed.
Lemma SA_BAD : SAs fl (fun s => is_mode s = BAD) arm_BAD.
Proof. intros w _. unfold arm_BAD, abind, ur, aleave. cbn. intros _ _ [_ R]. exfalso. apply R. reflexivity. Qed.
Lemma SA_MEM : SAs fl (fun s => is_mode s = MEM) arm_MEM.
Proof. intros w _. exact I. Qed.
Lemma SA_SYNC : SAs fl (fun s => is_mode s = SYNC) arm_SYNC.
Proof. intros w _. exact I. Qed.

Lemma SA_LENGTH : SAs fl (fun s => is_mode s = LENGTH) arm_LENGTH.
Proof. pose proof SA_DONE. unfold arm_LENGTH. sa. Qed.
Lemma SA_CHECK : SAs fl (fun s => is_mode s = CHECK) arm_CHECK.
Proof. pose proof SA_LENGTH. unfold arm_CHECK. sa. Qed.

(** A guard on no room left: such a leave is not a stall (SL asks for room). *)
Lemma SA_guard_left : forall Ps (k : iregs -> AM unit), (forall r, SAs fl Ps (k r)) ->
  SAs fl Ps (abind (gr (fun r => r)) (fun r => if ir_left r =? 0 then aleave else k r)).
Proof.
  intros Ps k H w Hw. cbn [abind gr]. destruct (ir_left (w_r w) =? 0) eqn:E.
  - cbn. intros _ L. exfalso. apply L. apply Z.eqb_eq. exact E.
  - exact (H (w_r w) w Hw).
Qed.

Lemma SA_LIT : SAs fl (fun s => is_mode s = LIT) arm_LIT.
Proof. unfold arm_LIT. apply SA_guard_left. intros r. sa. Qed.

Lemma SA_MATCH : SAs fl (fun s => is_mode s = MATCH) (arm_MATCH iv).
Proof.
  unfold arm_MATCH. apply SA_guard_left. intros r. apply SAs_of_NL.
  repeat first
    [ nl_prim
    | (apply NL_bind; [| intros ?])
    | match goal with
      | |- NL (if ?b then _ else _) => destruct b
      | |- NL (match ?x with _ => _ end) => destruct x
      end
    | (let w := fresh "w" in let w' := fresh "w'" in let E := fresh "E" in
       intros w w' E; cbv beta in E; destruct (match_copy _ _) as [[[? ?] ?] ?]; discriminate E) ].
Qed.

Lemma SA_DISTEXT : SAs fl (fun s => is_mode s = DISTEXT) (arm_DISTEXT iv).
Proof. pose proof SA_MATCH. unfold arm_DISTEXT. sa. Qed.

Lemma SA_COPY : SAs fl (fun s => is_mode s = COPY) arm_COPY.
Proof.
  intros w Hm. unfold arm_COPY. cbn [abind gs]. destruct (negb (is_length (w_s w) =? 0)) eqn:L.
  - cbn [abind gr]. set (r := w_r w).
    destruct ((if ir_left r <? (if ir_have r <? is_length (w_s w) then ir_have r else is_length (w_s w))
               then ir_left r else (if ir_have r <? is_length (w_s w) then ir_have r else is_length (w_s w))) =? 0)
      eqn:C.
    + cbn. intros H0 HL _ _ _. unfold SCN. rewrite Hm. cbv beta iota zeta delta [COPY_ COPY HEAD FLAGS TIME OS EXLEN
        EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED Z.eqb Pos.eqb orb].
      apply negb_true_iff in L. apply Z.eqb_neq in L. exact L.
    + unfold abind, uc, ur, us. cbn. exact I.
  - unfold set_mode, us. cbn. exact I.
Qed.

Lemma SA_COPY_ : SAs fl (fun s => is_mode s = COPY_) arm_COPY_.
Proof. pose proof SA_COPY. unfold arm_COPY_. sa. Qed.

(** A BLOCK / TREES stop: excluded by SL. *)
Ltac sa_flush :=
  match goal with
  | E : (iv_flush_exits _ && (_ =? Z_TREES)) = true |- SAs _ _ aleave =>
      apply SAs_aleave_flush; right; apply andb_prop in E; destruct E as [_ E]; apply Z.eqb_eq in E; exact E
  | E : (iv_flush_exits _ && ((_ =? Z_BLOCK) || (_ =? Z_TREES))) = true |- SAs _ _ aleave =>
      apply SAs_aleave_flush; apply andb_prop in E; destruct E as [_ E]; apply orb_prop in E;
      destruct E as [E|E]; apply Z.eqb_eq in E; [left|right]; exact E
  end.

Lemma SA_STORED : SAs fl (fun s => is_mode s = STORED) (arm_STORED iv fl).
Proof.
  pose proof SA_COPY_. unfold arm_STORED.
  apply (SAs_keep_then fl (fun s => is_mode s = STORED) BYTEBITS); [apply NL_BYTEBITS | |].
  { intros [s c r] a w' Hm E. unfold BYTEBITS, ur in E. injection E as _ <-. exact Hm. }
  intros _. sa; try sa_flush.
Qed.

(** TYPEDO is also run from TYPE with the mode still TYPE. *)
Lemma SA_TYPEDO : SAs fl (fun s => is_mode s = TYPE \/ is_mode s = TYPEDO) (arm_TYPEDO iv fl).
Proof. unfold arm_TYPEDO. sa; try sa_flush. Qed.

Lemma SA_TYPE : SAs fl (fun s => is_mode s = TYPE) (arm_TYPE iv fl).
Proof.
  unfold arm_TYPE. destruct (iv_flush_exits iv && ((fl =? Z_BLOCK) || (fl =? Z_TREES))) eqn:E; [sa_flush|].
  intros w Hw. apply SA_TYPEDO. left. exact Hw.
Qed.

Lemma SA_DICT : SAs fl (fun s => is_mode s = DICT) (arm_DICT iv fl).
Proof. pose proof SA_TYPE. unfold arm_DICT. sa. Qed.
Lemma SA_DICTID : SAs fl (fun s => is_mode s = DICTID) (arm_DICTID iv fl).
Proof. pose proof SA_DICT. unfold arm_DICTID. sa. Qed.
Lemma SA_HCRC : SAs fl (fun s => is_mode s = HCRC) arm_HCRC.
Proof. unfold arm_HCRC. sa. Qed.

(** The gzip name / comment reader: a leave there has its flag set (and no input left). *)
Lemma SA_name_guard : forall f M (k : AM unit),
  (forall s h b, is_mode s = M -> Z.land (is_flags s) f <> 0 -> SCN s h b) ->
  SAs fl (fun _ => True) k ->
  SAs fl (fun s => is_mode s = M) (abind (name_like f) (fun ok => if ok then k else aleave)).
Proof.
  intros f M k Hs Hk [s c r] Hm. cbn [w_s] in Hm. unfold name_like.
  cbv beta iota zeta delta [abind gs gr aget aret aleave ur crc_input w_s w_c w_r wset_r wset_s].
  destruct (negb (Z.land (is_flags s) f =? 0)) eqn:F; cbv beta iota zeta.
  - apply negb_true_iff in F. apply Z.eqb_neq in F.
    destruct (ir_have r =? 0) eqn:H0; cbv beta iota zeta.
    + unfold spost, SL. cbn. intros _ _ _ _ _. exact (Hs s _ _ Hm F).
    + destruct (scan_zero (ic_input c) (ir_next r) (ir_have r)) as [copy len].
      destruct (hcrc_on s); cbv beta iota zeta;
        (destruct (negb (len =? 0)); cbv beta iota zeta;
         [ unfold spost, SL; cbn; intros _ _ _ _ _; apply Hs; cbn; assumption
         | apply Hk; exact I ]).
  - apply Hk. exact I.
Qed.

Lemma SA_COMMENT : SAs fl (fun s => is_mode s = COMMENT) arm_COMMENT.
Proof. unfold arm_COMMENT. apply SA_name_guard; [scn_side | apply SAs_set_mode_then; exact SA_HCRC]. Qed.

Lemma SA_NAME : SAs fl (fun s => is_mode s = NAME) arm_NAME.
Proof. pose proof SA_COMMENT. unfold arm_NAME. apply SA_name_guard; [scn_side | sa]. Qed.

(** EXTRA: a leave there has its flag set and length left (the state after the copy). *)
(* PARKED SA_EXTRA r0 (fails: see the TODO below)
Lemma SA_EXTRA : SAs fl (fun s => is_mode s = EXTRA) arm_EXTRA.
Proof.
  assert (Hk : SAs fl (fun _ => True) (us (fun s => iset_length s 0) ;; set_mode NAME ;; arm_NAME)%am).
  { pose proof SA_NAME. sa. }
  intros [s c r] Hm. cbn [w_s] in Hm. unfold arm_EXTRA.
  cbv beta iota zeta delta [abind gs gr aret aleave ur us crc_input w_s w_c w_r wset_r wset_s].
  destruct (negb (Z.land (is_flags s) 1024 =? 0)) eqn:F; cbv beta iota zeta; [| exact (Hk _ I)].
  apply negb_true_iff in F. apply Z.eqb_neq in F.
  assert (Hscn : forall s' h b, is_mode s' = EXTRA -> is_flags s' = is_flags s -> is_length s' <> 0 -> SCN s' h b).
  { intros s' h b M1 F1 L1. unfold SCN. rewrite M1.
    cbv beta iota zeta delta [HEAD FLAGS TIME OS EXLEN EXTRA Z.eqb Pos.eqb orb]. rewrite F1. split; assumption. }
  destruct (ir_have r <? is_length s) eqn:HL; cbv beta iota zeta.
  - destruct (negb (ir_have r =? 0)) eqn:C; cbv beta iota zeta.
    + destruct (hcrc_on s); cbv beta iota zeta; cbn [is_length iset_length iset_check ir_have irset_next irset_have];
        (destruct (negb (wrap32 (is_length s - ir_have r) =? 0)) eqn:L; cbv beta iota zeta;
         [ unfold spost, SL; intros _ _ _ _ _; apply Hscn; cbn; try reflexivity; try exact Hm;
           apply negb_true_iff in L; apply Z.eqb_neq in L; exact L
         | exact (Hk _ I) ]).
    + destruct (negb (is_length s =? 0)) eqn:L; cbv beta iota zeta.
      * unfold spost, SL; intros _ _ _ _ _. apply Hscn; [exact Hm | reflexivity |].
        apply negb_true_iff in L. apply Z.eqb_neq in L. exact L.
      * exact (Hk _ I).
  - destruct (negb (is_length s =? 0)) eqn:C; cbv beta iota zeta.
    + destruct (hcrc_on s); cbv beta iota zeta; cbn [is_length iset_length iset_check ir_have irset_next irset_have];
        (rewrite Z.sub_diag; change (wrap32 0) with 0; cbv beta iota zeta; exact (Hk _ I)).
    + cbv beta iota zeta. rewrite C. cbv beta iota zeta. exact (Hk _ I).
Abort. *)
(* TODO (pc-inflate): SA_EXTRA: the cbv form of the continuation does not unify with Hk; redo with an explicit
   SA_bind whose ARun postcondition carries (ok = false -> flag set /\ length <> 0) and the mode. *)

Lemma SA_HEAD : SAs fl (fun s => is_mode s = HEAD) (arm_HEAD iv).
Proof. unfold arm_HEAD. sa. Qed.

Lemma SA_EXTRA : SAs fl (fun s => is_mode s = EXTRA) arm_EXTRA.
Proof.
  assert (Hk : SAs fl (fun _ => True) (us (fun s => iset_length s 0) ;; set_mode NAME ;; arm_NAME)%am)
    by (pose proof SA_NAME; sa).
  unfold arm_EXTRA. apply SAs_gs_then. intros a.
  apply (SA_bind fl _ (fun ok w' => ok = false -> is_mode (w_s w') = EXTRA
                          /\ Z.land (is_flags (w_s w')) 1024 <> 0 /\ is_length (w_s w') <> 0)).
  - intros [s c r] [Hm Ha]. cbn [w_s] in Hm, Ha. subst a.
    cbv beta iota zeta delta [abind gs gr aret ur us crc_input w_s w_c w_r wset_r wset_s].
    destruct (negb (Z.land (is_flags s) 1024 =? 0)) eqn:F; cbv beta iota zeta;
      [| split; [exact I | intros ok w' E X; injection E as E1 _; subst ok; discriminate X]].
    apply negb_true_iff in F. apply Z.eqb_neq in F.
    destruct (ir_have r <? is_length s) eqn:HL; cbv beta iota zeta.
    + destruct (negb (ir_have r =? 0)) eqn:C; cbv beta iota zeta.
      * destruct (hcrc_on s); cbv beta iota zeta; cbn [is_length iset_length iset_check is_flags is_mode];
          (destruct (negb (wrap32 (is_length s - ir_have r) =? 0)) eqn:L; cbv beta iota zeta;
           (split; [exact I|]); intros ok w' E X; injection E as E1 E2; subst ok w'; try discriminate X;
           cbn; split; [exact Hm|]; split; [exact F|];
           apply negb_true_iff in L; apply Z.eqb_neq in L; exact L).
      * destruct (negb (is_length s =? 0)) eqn:L; cbv beta iota zeta;
          (split; [exact I|]); intros ok w' E X; injection E as E1 E2; subst ok w'; try discriminate X.
        cbn. split; [exact Hm|]. split; [exact F|]. apply negb_true_iff in L. apply Z.eqb_neq in L. exact L.
    + destruct (negb (is_length s =? 0)) eqn:C; cbv beta iota zeta.
      * destruct (hcrc_on s); cbv beta iota zeta; cbn [is_length iset_length iset_check is_flags is_mode];
          (rewrite Z.sub_diag; change (wrap32 0) with 0; cbv beta iota zeta;
           (split; [exact I|]); intros ok w' E X; injection E as E1 E2; subst ok; discriminate X).
      * cbv beta iota zeta. rewrite C. cbv beta iota zeta.
        (split; [exact I|]); intros ok w' E X; injection E as E1 E2; subst ok; discriminate X.
  - intros [|].
    + intros w _. exact (Hk w I).
    + intros w Q. cbn. intros _ _ _ _ _. destruct (Q eq_refl) as (M1 & F1 & L1).
      unfold SCN. rewrite M1. cbv beta iota zeta delta [HEAD FLAGS TIME OS EXLEN EXTRA Z.eqb Pos.eqb orb].
      split; assumption.
Qed.

Lemma SA_EXLEN : SAs fl (fun s => is_mode s = EXLEN) arm_EXLEN.
Proof. pose proof SA_EXTRA. unfold arm_EXLEN. sa. Qed.
Lemma SA_OS : SAs fl (fun s => is_mode s = OS) arm_OS.
Proof. pose proof SA_EXLEN. unfold arm_OS. sa. Qed.
Lemma SA_TIME : SAs fl (fun s => is_mode s = TIME) arm_TIME.
Proof. pose proof SA_OS. unfold arm_TIME. sa. Qed.
Lemma SA_FLAGS : SAs fl (fun s => is_mode s = FLAGS) arm_FLAGS.
Proof. pose proof SA_TIME. unfold arm_FLAGS. sa. Qed.

End Arms.
