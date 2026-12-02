(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.Z5Fast — inflate_fast's loop against the slow machine (pc-inflate,           ; Z1's piece 5a)

    [loop_sim]: the fast loop (InflateFastU.inflate_fast's iterZ over fast_trip) is matched, trip by trip, by slow
    [Steps] through             's S1 (UB.R2.S1Main.S1): its end [f'] stands for a slow state [v'] reached from the start,
    at LEN (the loop's guard or fuel ran out: [FR]) or at the break's mode ([FRc]), with the slow bits below 8 (so
    the give-back is exact). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Fast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Main.
Local Open Scope Z_scope.

(** inflate_fast's loop body *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition fbody (x : ffx) (s : inflate_state) (f : ffs) : ffs + (ffs * option (Z * option Z)) :=
  match fast_trip x s f with
  | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f' else inr (f', None)
  | FBreak f' mode msg => inr (f', Some (mode, msg))
  end.

Definition fres (x : ffx) (s : inflate_state) (n : nat) (f : ffs) : ffs * option (Z * option Z) :=
  match iterK_nat n (fbody x s) f with inl f' => (f', None) | inr b => b end.

Section Loop.
  Variable fl : Z.
  Variables (x : ffx) (s : inflate_state).
  Hypothesis HTl : TabOK s (is_lencode s) (is_lenbits s) true.
  Hypothesis HTd : TabOK s (is_distcode s) (is_distbits s) false.
  Hypothesis HX : XOK x s.
  Hypothesis Hsane : is_sane s <> 0.
  Hypothesis Hby : forall i, 0 <= i < x_last x + 5 -> 0 <= arr_get (x_input x) i < 256.

  (** What the loop's answer stands for. *)
  Definition FEND (v v' : iw) (r : ffs * option (Z * option Z)) : Prop :=
    Steps ivar_slow fl v v' /\ SAME v v' /\ ir_bits (w_r v') < 8
    /\ match r with
       | (f', None) => FR x s f' v'
       | (f', Some (mode, msg)) => is_mode (w_s v') = mode /\ FRc x s f' v'
                                   /\ match msg with Some m => ic_msg (w_c v') = m | None => True end
       end.

  Lemma SAME_refl : forall v, SAME v v.
  Proof. intros v. repeat split. Qed.

  Lemma SAME_trans : forall a b c, SAME a b -> SAME b c -> SAME a c.
  Proof. intros a b c (A1 & A2 & A3 & A4) (B1 & B2 & B3 & B4). repeat split; congruence. Qed.

  Lemma loop_sim : forall n f v, FR x s f v -> f_in f < x_last x -> f_out f < x_end x ->
    (ir_bits (w_r v) < 8 \/ ir_bits (w_r v) < s1_lcons (w_s v) (ir_hold (w_r v))) ->
    exists v', FEND v v' (fres x s (S n) f).
  Proof.
    induction n as [|n IH]; intros f v Hfr Hi Ho Hb.
    - unfold fres. cbn [iterK_nat]. unfold fbody.
      pose proof (S1 fl x s f v HTl HTd HX Hsane Hfr Hi Ho (fun i Hi' => Hby i (conj (Z.le_trans _ _ _ (fr_next0 _ _ _ _ (proj2 Hfr)) (proj1 Hi')) (proj2 Hi'))) Hb) as H1.
      destruct (fast_trip x s f) as [f' | f' mode msg].
      + destruct H1 as (v' & S' & R' & Sm & B').
        exists v'. destruct ((f_in f' <? x_last x) && (f_out f' <? x_end x)); cbn;
          (split; [exact S'|]; split; [exact Sm|]; split; [exact B' | exact R']).
      + destruct H1 as (v' & S' & M' & R' & Sm & Mg & B').
        exists v'. split; [exact S'|]. split; [exact Sm|]. split; [exact B'|]. split; [exact M'|].
        split; [exact R'|]. destruct msg; [exact Mg | exact I].
    - unfold fres. cbn [iterK_nat].
      pose proof (S1 fl x s f v HTl HTd HX Hsane Hfr Hi Ho (fun i Hi' => Hby i (conj (Z.le_trans _ _ _ (fr_next0 _ _ _ _ (proj2 Hfr)) (proj1 Hi')) (proj2 Hi'))) Hb) as H1.
      destruct (fbody x s f) as [f1 | b] eqn:Eb; unfold fbody in Eb;
        destruct (fast_trip x s f) as [f' | f' mode msg].
      + destruct H1 as (v' & S' & R' & Sm & B').
        destruct (Z.ltb_spec (f_in f') (x_last x)) as [Li | Li]; [| cbn [andb] in Eb; discriminate Eb].
        destruct (Z.ltb_spec (f_out f') (x_end x)) as [Lo | Lo]; [| cbn [andb] in Eb; discriminate Eb].
        cbn [andb] in Eb. injection Eb as <-.
        destruct (IH f' v' R' Li Lo (or_introl B')) as (v'' & S'' & Sm' & B'' & R'').
        exists v''. split; [exact (Steps_trans _ _ _ _ _ S' S'')|]. split; [exact (SAME_trans _ _ _ Sm Sm')|].
        split; [exact B''|]. unfold fres in R''. exact R''.
      + discriminate Eb.
      + destruct H1 as (v' & S' & R' & Sm & B').
        assert (Eb' : b = (f', None)).
        { destruct ((f_in f' <? x_last x) && (f_out f' <? x_end x)); [discriminate Eb|]. injection Eb as <-.
          reflexivity. }
        subst b. exists v'. split; [exact S'|]. split; [exact Sm|]. split; [exact B' | exact R'].
      + destruct H1 as (v' & S' & M' & R' & Sm & Mg & B').
        injection Eb as <-.
        exists v'. split; [exact S'|]. split; [exact Sm|]. split; [exact B'|]. split; [exact M'|].
        split; [exact R'|]. destruct msg; [exact Mg | exact I].
  Qed.
End Loop.

End RtBudS.
