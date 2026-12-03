(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.S1Len — the length symbol's decode, both machines, at a boundary (            ,           ; S1)

    [PLD]: from S1's premises, the fast trip is [dolen 1] at the leaf [e] the fast lookup reaches, and the slow
    LEN dispatch is [LENK e] at a slow state [w1] related to the fast state after the same drops, below 8 bits. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Fast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Bits.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Copy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Fwd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Slow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Arms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Pre.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma BS_of_FRc : forall x s f v, FRc x s f v -> BS (x_input x) f (w_r v).
Proof. intros x s f v H. destruct H. constructor; assumption. Qed.

Lemma cons_at_nonneg : forall s p R h, 0 <= cons_at s p R h.
Proof.
  intros s p R h. unfold cons_at. destruct (_ && _).
  - pose proof (code_bits_range (code_at s p (Z.land h (Z.ones R)))).
    match goal with |- 0 <= _ + code_bits ?e => pose proof (code_bits_range e) end. lia.
  - apply code_bits_range.
Qed.

Lemma PLD : forall fl x s f v,
  TabOK s (is_lencode s) (is_lenbits s) true -> XOK x s -> FR x s f v -> f_in f < x_last x ->
  (forall i, ir_next (w_r v) <= i < x_last x + 5 -> 0 <= arr_get (x_input x) i < 256) ->
  (ir_bits (w_r v) < 8 \/ ir_bits (w_r v) < s1_lcons (w_s v) (ir_hold (w_r v))) ->
  exists f1 e g0, f1 = fpull2_if x f /\ fdec s (is_lencode s) (is_lenbits s) f1 = (e, g0)
    /\ fast_trip x s f = dolen 1 x s e g0
    /\ exists w1, dispatch ivar_slow fl v = LENK e w1
      /\ w_c w1 = w_c v /\ (exists b, w_s w1 = iset_back (iset_back (w_s v) 0) b)
      /\ BS (x_input x) (fdrop g0 (code_bits e)) (w_r w1) /\ RegsSame (w_r v) (w_r w1)
      /\ Avail (x_last x + 5) (w_r w1)
      /\ leaf_ok_e true e /\ ir_bits (w_r w1) < 8
      /\ 15 <= f_bits f1 /\ f_bits f1 < 64 /\ f_bits f1 - 15 <= f_bits (fdrop g0 (code_bits e))
      /\ f_in g0 = f_in f1 /\ f_in f1 <= f_in f + 2
      /\ 8 * f_in f1 - f_bits f1 = 8 * f_in f - f_bits f
      /\ f_out g0 = f_out f /\ f_ob g0 = f_ob f
      /\ 0 <= code_bits e /\ f_bits (fdrop g0 (code_bits e)) = f_bits g0 - code_bits e
      /\ f_bits g0 <= f_bits f1 /\ f_bits f1 - f_bits g0 + code_bits e <= 15.
Proof.
  intros fl x s f v Ttl Hx [Hm Fr] Hin Hby Hpb.
  pose proof (BS_of_FRc _ _ _ _ Fr) as Bs0. pose proof Fr as [Fs Fi Fo Fp Fl Fw Fa Fah Fb Fh Fc F64 Fn0 Finb Fbeg Frm].
  destruct (iclean_fields _ _ Fs) as (Ec & Elc & Elb & Edc & Edb & Ewin & Ews & Ewh & Ewn & Esa).
  destruct Hx as (Xws & Xwh & Xwn & Xwi & Xlm & Xdm & Xsa & Xw0 & Xbeg & Xend & Xlast).
  pose proof (bs_bits_nonneg _ _ _ Bs0) as B0.
  destruct (fpull2_ok x f (w_r v) Bs0 F64 ltac:(intros _ i Hi; apply Hby; lia))
    as (Bs1 & L15 & L64 & Cs1 & O1 & Ob1 & Ln1 & D1).
  set (f1 := fpull2_if x f) in *.
  assert (Fin1 : f_in f1 <= f_in f + 2 /\ 8 * f_in f1 - f_bits f1 = 8 * f_in f - f_bits f)
    by (destruct Cs1 as [(_ & I & Bt)|(_ & E)]; [lia | rewrite E; lia]).
  set (w0 := wset_s v (iset_back (w_s v) 0)).
  assert (T0 : TabOK (w_s w0) (is_lencode (w_s v)) (is_lenbits (w_s v)) true).
  { rewrite Elc, Elb. apply (TabOK_codes s); [unfold w0; cbn [w_s wset_s iset_back is_codes]; rewrite Ec; reflexivity | exact Ttl]. }
  destruct (SDEC_ok (is_lencode (w_s v)) (is_lenbits (w_s v)) true TL LENK f1 (x_last x + 5) w0 T0
              (fun i Hi => TL_iff _ _ _ _ T0 Hi) ltac:(unfold w0; cbn [w_c wset_s w_r]; rewrite Fi; exact Bs1) L15 L64
              ltac:(unfold w0; cbn [w_r wset_s]; split; [exact Fa | exact Fn0]) ltac:(lia) ltac:(lia)
              ltac:(unfold w0; cbn [w_c wset_s w_r]; rewrite Fi; intros i Hi; apply Hby; lia))
    as (w1 & E1 & C1 & (b & S1) & Bs2 & Rs2 & Av2 & Lf & Fb15 & Dis).
  unfold w0 in *; cbn [w_c w_s w_r wset_s] in *.
  assert (Fd : fdec (iset_back (w_s v) 0) (is_lencode (w_s v)) (is_lenbits (w_s v)) f1
               = fdec s (is_lencode s) (is_lenbits s) f1)
    by (rewrite Elc, Elb; apply fdec_codes; exact Ec).
  unfold dec_g, dec_e in *. rewrite Fd in *.
  destruct (fdec s (is_lencode s) (is_lenbits s) f1) as [e g0] eqn:Fde. cbn [fst snd] in *.
  assert (G0 : (g0 = f1 \/ g0 = fdrop f1 (is_lenbits s)) /\ f_in g0 = f_in f1 /\ f_out g0 = f_out f1
               /\ f_ob g0 = f_ob f1 /\ f_bits f1 - f_bits g0 <= is_lenbits s /\ f_bits g0 <= f_bits f1
               /\ f_bits f1 - f_bits g0 + code_bits e <= 15).
  { unfold fdec in Fde. cbv zeta in Fde. destruct Ttl as (Hr & _ & Hent).
    assert (Ri : 0 <= f_hold f1 mod 2 ^ is_lenbits s < 2 ^ is_lenbits s)
      by (apply Z.mod_pos_bound; apply pow2_pos; lia).
    destruct ((1 <=? code_op (code_at s (is_lencode s) (f_hold f1 mod 2 ^ is_lenbits s)))
              && (code_op (code_at s (is_lencode s) (f_hold f1 mod 2 ^ is_lenbits s)) <=? 15)) eqn:Lk;
      injection Fde as <- <-.
    - destruct (Hent _ Ri) as [[[Lf0 _] _]|(_ & Cb & Ro & _ & Sub)].
      + exfalso. apply andb_true_iff in Lk. destruct Lk as [K1 K2]. apply Z.leb_le in K1, K2.
        cbv beta iota in Lf0. destruct Lf0 as [[L|L]|[_ L]]; [lia|lia|].
        destruct (link_bits _ (conj K1 K2)) as (_ & B & _). contradiction.
      + assert (Rj : 0 <= (f_hold f1 / 2 ^ code_bits (code_at s (is_lencode s) (f_hold f1 mod 2 ^ is_lenbits s)))
                          mod 2 ^ code_op (code_at s (is_lencode s) (f_hold f1 mod 2 ^ is_lenbits s))
                     < 2 ^ code_op (code_at s (is_lencode s) (f_hold f1 mod 2 ^ is_lenbits s)))
          by (apply Z.mod_pos_bound; apply pow2_pos; pose proof (code_op_range
                (code_at s (is_lencode s) (f_hold f1 mod 2 ^ is_lenbits s))); lia).
        destruct (Sub _ Rj) as [_ Cs]. rewrite Cb in *.
        unfold fdrop; cbn [fset_bits fset_hold f_in f_out f_ob f_bits].
        rewrite ?wrap32_id by lia. split; [right; reflexivity|]. repeat split; try reflexivity; lia.
    - destruct (Hent _ Ri) as [[_ Cb]|(Lk2 & _)].
      + split; [left; reflexivity|]. repeat split; try reflexivity; lia.
      + exfalso. unfold is_link in Lk2. apply andb_false_iff in Lk.
        destruct Lk as [K|K]; apply Z.leb_gt in K; lia. }
  destruct G0 as (G0 & Gin & Gout & Gob & Gc & Gle & G15).
  exists f1, e, g0. split; [reflexivity|]. split; [exact Fde|].
  split.
  { change (fast_trip x s f) with
      (dolen 4 x s (code_at s (is_lencode s) (Z.land (f_hold f1) (x_lmask x))) f1).
    rewrite dolen_dec by (first [exact Ttl | exact Xlm | exact (proj1 (BS_fhold_range _ _ _ Bs1
                            ltac:(intros i Hi; apply Hby; lia)))]).
    rewrite Fde. reflexivity. }
  pose proof (code_bits_range e) as Cre.
  assert (Bg : f_bits (fdrop g0 (code_bits e)) = f_bits g0 - code_bits e).
  { unfold fdrop; cbn [fset_bits fset_hold f_bits]. try apply wrap32_id. lia. }
  exists w1. split.
  { rewrite dispatch_LEN by exact Hm. rewrite arm_LEN_slow. exact E1. }
  split; [exact C1|]. split; [exists b; exact S1|]. split; [rewrite <- Fi; exact Bs2|].
  split; [exact Rs2|]. split; [exact Av2|]. split; [exact Lf|].
  split.
  { destruct Dis as [Lt|[Le Eq]]; [exact Lt|].
    assert (Ec2 : cons_at (iset_back (w_s v) 0) (is_lencode (w_s v)) (is_lenbits (w_s v)) (ir_hold (w_r v))
                  = s1_lcons (w_s v) (ir_hold (w_r v))) by reflexivity.
    rewrite Ec2 in Le, Eq. pose proof (cons_at_nonneg (w_s v) (is_lencode (w_s v)) (is_lenbits (w_s v)) (ir_hold (w_r v))).
    change (s1_lcons (w_s v) (ir_hold (w_r v))) with (cons_at (w_s v) (is_lencode (w_s v)) (is_lenbits (w_s v))
             (ir_hold (w_r v))) in *.
    destruct Hpb as [P|P]; lia. }
  split; [exact L15|]. split; [exact L64|]. split; [lia|].
  split; [exact Gin|]. split; [lia|]. split; [lia|]. split; [congruence|]. split; [congruence|].
  split; [lia|]. split; [exact Bg|]. split; [exact Gle|].
  lia.
Qed.

End RtBudS.
