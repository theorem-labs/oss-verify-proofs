(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZRestart — layer 3: a trip that starved, restarted with more input, ends as the big run's trip (pc-inflate,
                ; Z1's S2)

    Call k's trip from [Ws] leaves at [V'] because the input ran out in a NEEDBITS or a DECODE. The big run [W]
    ([More dI dO Ws W]) does not leave there. [partner dI dO W V'] is [V'] with [W]'s extra input and room: the state
    the next call's run starts from. Restarting the pull there ends where [W]'s pull ends. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Lemma partner_more_eq : forall dI dO V u, More dI dO V u -> partner dI dO u V = u.
Proof.
  intros dI dO V u M. more_open M.
  destruct u as [su [ci cni cai co cno cao cti cto cad cdt cms] [rn rh rp rl rho rb ri ro rr]].
  cbn [w_s w_c w_r ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out
       ic_adler ic_data_type ic_msg ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret]
    in Hs, Hnx, Hhv, Hpt, Hlf, Hhd, Hbt, Hin, Hou, Hrt, Hti, Hto, Had, Hdt, Hms.
  unfold partner. cbn [w_s w_c w_r ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out].
  subst. reflexivity.
Qed.

Lemma partner_icall : forall dI dO W W1 V, w_c W = w_c W1 -> partner dI dO W V = partner dI dO W1 V.
Proof. intros dI dO W W1 V E. unfold partner. rewrite E. reflexivity. Qed.

Lemma pull_bits : forall w w1, PULLBYTE w = ARun tt w1 ->
  w_s w1 = w_s w /\ w_c w1 = w_c w /\ ir_bits (w_r w1) = wrap32 (ir_bits (w_r w) + 8)
  /\ ir_have (w_r w1) = (ir_have (w_r w) - 1).
Proof.
  intros w w1 E. unfold PULLBYTE in E. destruct (ir_have (w_r w) =? 0); [discriminate E|].
  injection E as <-. cbn. repeat split.
Qed.

(** ** NEEDBITS *)

Lemma nb_unfold : forall k n w, NEEDBITS_k (S k) n w =
  if ir_bits (w_r w) <? n then
    match PULLBYTE w with ARun _ w1 => NEEDBITS_k k n w1 | ALeave w1 => ALeave w1 | ARet rc w1 => ARet rc w1 end
  else ARun tt w.
Proof. intros k n w. cbn [NEEDBITS_k]. cbv [abind gr aret]. destruct (_ <? _); reflexivity. Qed.

Lemma nb_fuel : forall k k' n w, 0 <= ir_bits (w_r w) -> n <= 32 ->
  n <= ir_bits (w_r w) + 8 * Z.of_nat k -> n <= ir_bits (w_r w) + 8 * Z.of_nat k' ->
  NEEDBITS_k k n w = NEEDBITS_k k' n w.
Proof.
  induction k as [|k IH]; intros k' n w Hb Hn Hk Hk'.
  - destruct k' as [|k']; [reflexivity|]. cbn [Z.of_nat] in Hk. rewrite nb_unfold.
    destruct (Z.ltb_spec (ir_bits (w_r w)) n); [lia | reflexivity].
  - destruct k' as [|k'].
    + cbn [Z.of_nat] in Hk'. rewrite nb_unfold. destruct (Z.ltb_spec (ir_bits (w_r w)) n); [lia | reflexivity].
    + rewrite !nb_unfold. destruct (Z.ltb_spec (ir_bits (w_r w)) n) as [Lt|Ge]; [| reflexivity].
      destruct (PULLBYTE w) as [[] w1 | w1 | rc w1] eqn:P; [| reflexivity | reflexivity].
      destruct (pull_bits w w1 P) as (_ & _ & B1 & _). rewrite ?wrap32_id in B1 by lia.
      apply IH; rewrite ?B1; rewrite ?Nat2Z.inj_succ in Hk, Hk'; lia.
Qed.

Lemma nb_leave : forall k n w w', NEEDBITS_k k n w = ALeave w' -> 0 <= ir_bits (w_r w) -> n <= 32 ->
  w_s w' = w_s w /\ w_c w' = w_c w /\ ir_bits (w_r w) <= ir_bits (w_r w').
Proof.
  induction k as [|k IH]; intros n w w' E Hb Hn.
  - cbn [NEEDBITS_k] in E. discriminate E.
  - rewrite nb_unfold in E. destruct (Z.ltb_spec (ir_bits (w_r w)) n) as [Lt|Ge]; [| discriminate E].
    destruct (PULLBYTE w) as [[] w1 | w1 | rc w1] eqn:P; [| | discriminate E].
    + destruct (pull_bits w w1 P) as (S1 & C1 & B1 & _). rewrite ?wrap32_id in B1 by lia.
      destruct (IH n w1 w' E ltac:(lia) Hn) as (S2 & C2 & B2). rewrite S2, S1, C2, C1. split; [reflexivity|].
      split; [reflexivity | lia].
    + injection E as <-. unfold PULLBYTE in P. destruct (ir_have (w_r w) =? 0); [| discriminate P].
      injection P as <-. split; [reflexivity|]. split; [reflexivity | lia].
Qed.

Theorem needbits_restart : forall k n dI dO Ws W V', More dI dO Ws W -> NEEDBITS_k k n Ws = ALeave V' ->
  0 <= ir_bits (w_r Ws) -> n <= 32 -> n <= ir_bits (w_r Ws) + 8 * Z.of_nat k ->
  NEEDBITS_k k n (partner dI dO W V') = NEEDBITS_k k n W.
Proof.
  induction k as [|k IH]; intros n dI dO Ws W V' M E Hb Hn Hk.
  - cbn [NEEDBITS_k] in E. discriminate E.
  - pose proof M as M'. more_open M'.
    rewrite nb_unfold in E. destruct (Z.ltb_spec (ir_bits (w_r Ws)) n) as [Lt|Ge]; [| discriminate E].
    destruct (pull_more dI dO Ws W M) as (P1 & P2 & _).
    destruct (PULLBYTE Ws) as [[] Ws1 | Ws1 | rc Ws1] eqn:P; [| | discriminate E].
    + destruct (P1 Ws1 eq_refl) as (W1 & PW & M1).
      destruct (pull_bits Ws Ws1 P) as (_ & _ & B1 & _). rewrite ?wrap32_id in B1 by lia.
      destruct (pull_bits W W1 PW) as (_ & C1 & _ & _).
      assert (IHk : NEEDBITS_k k n (partner dI dO W1 V') = NEEDBITS_k k n W1).
      { apply (IH n dI dO Ws1 W1 V' M1 E); rewrite ?B1; rewrite ?Nat2Z.inj_succ in Hk; lia. }
      rewrite (nb_unfold k n W), Hbt. destruct (Z.ltb_spec (ir_bits (w_r Ws)) n) as [_|X]; [| lia]. rewrite PW.
      rewrite (partner_icall dI dO W W1 V' (eq_sym C1)), <- IHk.
      destruct (nb_leave k n Ws1 V' E ltac:(lia) Hn) as (_ & _ & B2).
      apply nb_fuel; unfold partner; cbn [w_r ir_bits]; rewrite ?Nat2Z.inj_succ in Hk; lia.
    + injection E as <-. destruct (P2 Ws1 eq_refl) as (-> & _). rewrite (partner_more_eq dI dO Ws W M). reflexivity.
Qed.

(** ** DECODE *)

Lemma dk_unfold : forall k p index need w, DECODE_k (S k) p index need w =
  if need (code_at (w_s w) p (index (ir_hold (w_r w)))) <=? ir_bits (w_r w) then
    ARun (code_at (w_s w) p (index (ir_hold (w_r w)))) w
  else match PULLBYTE w with ARun _ w1 => DECODE_k k p index need w1 | ALeave w1 => ALeave w1
       | ARet rc w1 => ARet rc w1 end.
Proof. intros k p index need w. cbn [DECODE_k]. cbv [abind gr gs aret HOLD]. destruct (_ <=? _); reflexivity. Qed.

Lemma dk_zero : forall p index need w, DECODE_k 0 p index need w = ARun (code_at (w_s w) p (index (ir_hold (w_r w)))) w.
Proof. reflexivity. Qed.

Lemma dk_fuel : forall k k' p index need N w, (forall h, need (code_at (w_s w) p (index h)) <= N) ->
  0 <= ir_bits (w_r w) -> N < 2 ^ 31 ->
  N <= ir_bits (w_r w) + 8 * Z.of_nat k -> N <= ir_bits (w_r w) + 8 * Z.of_nat k' ->
  DECODE_k k p index need w = DECODE_k k' p index need w.
Proof.
  induction k as [|k IH]; intros k' p index need N w HN Hb HNr Hk Hk'.
  - destruct k' as [|k']; [reflexivity|]. cbn [Z.of_nat] in Hk. rewrite dk_unfold, dk_zero.
    pose proof (HN (ir_hold (w_r w))) as H1. destruct (Z.leb_spec (need (code_at (w_s w) p (index (ir_hold (w_r w)))))
                                                             (ir_bits (w_r w))); [reflexivity | lia].
  - destruct k' as [|k'].
    + cbn [Z.of_nat] in Hk'. rewrite dk_unfold, dk_zero.
      pose proof (HN (ir_hold (w_r w))) as H1. destruct (Z.leb_spec (need (code_at (w_s w) p (index (ir_hold (w_r w)))))
                                                               (ir_bits (w_r w))); [reflexivity | lia].
    + rewrite !dk_unfold. destruct (Z.leb_spec (need (code_at (w_s w) p (index (ir_hold (w_r w))))) (ir_bits (w_r w)))
        as [Le|Gt]; [reflexivity|].
      pose proof (HN (ir_hold (w_r w))) as H1.
      destruct (PULLBYTE w) as [[] w1 | w1 | rc w1] eqn:P; [| reflexivity | reflexivity].
      destruct (pull_bits w w1 P) as (S1 & _ & B1 & _). rewrite ?wrap32_id in B1 by lia.
      apply (IH k' p index need N w1); [rewrite S1; exact HN | | | |]; rewrite ?B1; rewrite ?Nat2Z.inj_succ in Hk, Hk';
        lia.
Qed.

Lemma dk_leave : forall k p index need N w w', DECODE_k k p index need w = ALeave w' ->
  (forall h, need (code_at (w_s w) p (index h)) <= N) -> 0 <= ir_bits (w_r w) -> N < 2 ^ 31 ->
  w_s w' = w_s w /\ w_c w' = w_c w /\ ir_bits (w_r w) <= ir_bits (w_r w').
Proof.
  induction k as [|k IH]; intros p index need N w w' E HN Hb HNr.
  - rewrite dk_zero in E. discriminate E.
  - rewrite dk_unfold in E. destruct (Z.leb_spec (need (code_at (w_s w) p (index (ir_hold (w_r w))))) (ir_bits (w_r w)))
      as [Le|Gt]; [discriminate E|].
    pose proof (HN (ir_hold (w_r w))) as H1.
    destruct (PULLBYTE w) as [[] w1 | w1 | rc w1] eqn:P; [| | discriminate E].
    + destruct (pull_bits w w1 P) as (S1 & C1 & B1 & _). rewrite ?wrap32_id in B1 by lia.
      destruct (IH p index need N w1 w' E ltac:(rewrite S1; exact HN) ltac:(lia) HNr) as (S2 & C2 & B2).
      rewrite S2, S1, C2, C1. split; [reflexivity|]. split; [reflexivity | lia].
    + injection E as <-. unfold PULLBYTE in P. destruct (ir_have (w_r w) =? 0); [| discriminate P].
      injection P as <-. split; [reflexivity|]. split; [reflexivity | lia].
Qed.

Theorem decode_restart : forall k p index need N dI dO Ws W V', More dI dO Ws W ->
  DECODE_k k p index need Ws = ALeave V' ->
  (forall h, need (code_at (w_s Ws) p (index h)) <= N) -> 0 <= ir_bits (w_r Ws) -> N < 2 ^ 31 ->
  N <= ir_bits (w_r Ws) + 8 * Z.of_nat k ->
  DECODE_k k p index need (partner dI dO W V') = DECODE_k k p index need W.
Proof.
  induction k as [|k IH]; intros p index need N dI dO Ws W V' M E HN Hb HNr Hk.
  - rewrite dk_zero in E. discriminate E.
  - pose proof M as M'. more_open M'.
    rewrite dk_unfold in E.
    destruct (Z.leb_spec (need (code_at (w_s Ws) p (index (ir_hold (w_r Ws))))) (ir_bits (w_r Ws))) as [Le|Gt];
      [discriminate E|].
    pose proof (HN (ir_hold (w_r Ws))) as H1.
    destruct (pull_more dI dO Ws W M) as (P1 & P2 & _).
    destruct (PULLBYTE Ws) as [[] Ws1 | Ws1 | rc Ws1] eqn:P; [| | discriminate E].
    + destruct (P1 Ws1 eq_refl) as (W1 & PW & M1).
      destruct (pull_bits Ws Ws1 P) as (S1 & _ & B1 & _). rewrite ?wrap32_id in B1 by lia.
      destruct (pull_bits W W1 PW) as (_ & C1 & _ & _).
      assert (IHk : DECODE_k k p index need (partner dI dO W1 V') = DECODE_k k p index need W1).
      { apply (IH p index need N dI dO Ws1 W1 V' M1 E); [rewrite S1; exact HN | | | ];
          rewrite ?B1; rewrite ?Nat2Z.inj_succ in Hk; lia. }
      rewrite (dk_unfold k p index need W), Hs, Hhd, Hbt.
      destruct (Z.leb_spec (need (code_at (w_s Ws) p (index (ir_hold (w_r Ws))))) (ir_bits (w_r Ws))) as [X|_];
        [lia|]. rewrite PW.
      rewrite (partner_icall dI dO W W1 V' (eq_sym C1)), <- IHk.
      destruct (dk_leave k p index need N Ws1 V' E ltac:(rewrite S1; exact HN) ltac:(lia) HNr) as (S2 & _ & B2).
      apply (dk_fuel _ _ p index need N); unfold partner; cbn [w_r w_s ir_bits];
        [rewrite S2, S1; exact HN | | | |]; rewrite ?Nat2Z.inj_succ in Hk; lia.
    + injection E as <-. destruct (P2 Ws1 eq_refl) as (-> & _). rewrite (partner_more_eq dI dO Ws W M). reflexivity.
Qed.
