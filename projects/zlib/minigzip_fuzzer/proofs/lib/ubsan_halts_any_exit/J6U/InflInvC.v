(*        (Part D, unit E cell E9p, 2026-10-27): J6U's side of the inflate loop invariant after inflatePrime.
   inflatePrime adds up to 16 bits in any mode (total <= 32), so a call can start with more saved bits than the next
   code needs: InflateInv.binv (in pinv) fails at the entry, and can fail at the exit. spec/zmodel/InflateInvC (       ,
   04a512fc) replaces it by the COUNT bound bcnt over the call's input viewed 4 bytes early (wpad): the 4 bytes below
   next_in are zero (the dsl's sc_in follows its 16-byte arena header, whose size field 8208 leaves sc_in - 1 .. sc_in - 6
   zero), and the model's arr_get reads 0 below the input too. In that padded view next never goes below 0, and
   bits <= 8 * next + 7 is inflate_fast's exit_ok (bits >> 3 <= in). Here: J6U's lemmas over pinvc, and the named
   statement of the model fact DISPATCH_OKc (       , E9p model part). The call-level pieces are in InflCallC. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate InflateInv InflateGarb.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Export InflateInvC.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** the pad's length, as a notation so that lia sees the 4 (InflateInvC writes the literal) *)
Notation IPAD := 4%Z (only parsing).

Lemma arr_len_pad4 : forall a, arr_len (arr_pad4 a) = arr_len a + IPAD.
Proof. reflexivity. Qed.
Lemma arr_get_pad4 : forall a i, arr_get (arr_pad4 a) i = arr_get a (i - IPAD).
Proof. intros a i. unfold arr_pad4. rewrite arr_get_init. reflexivity. Qed.

(** pinvc is InflateInv.pinv0 (pinv without binv) plus bcnt *)
Lemma pinvc_pinv0 : forall NI NO WN TOT0 w, pinvc NI NO WN TOT0 w <-> pinv0 NI NO WN TOT0 w /\ bcnt w.
Proof. intros NI NO WN TOT0 w. unfold pinvc, pinv0. tauto. Qed.

Lemma mrank_rangec : forall m, 0 <= mrank m <= 7.
Proof. intros m. unfold mrank. repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia. Qed.

Lemma PHI_nonnegc : forall NI NO WN TOT0 w, pinvc NI NO WN TOT0 w -> 0 <= PHI w.
Proof.
  intros NI NO WN TOT0 [s c r] (_ & LR & _). apply LRNGq_R in LR. unfold RINV in LR. unfold PHI. cbn [w_r w_s].
  pose proof (mrank_rangec (is_mode s)). lia.
Qed.

Lemma PHI_fuelc : forall NI NO WN TOT0 w, pinvc NI NO WN TOT0 w -> PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64).
Proof.
  intros NI NO WN TOT0 [s c r] (_ & LR & _ & _ & _ & KI & _). apply LRNGq_R in LR. unfold RINV in LR. unfold cinv in KI. cbn [w_s w_c w_r] in KI.
  destruct KI as (_ & _ & _ & _ & Hv & Hl). unfold PHI. cbn [w_r w_s w_c]. pose proof (mrank_rangec (is_mode s)). lia.
Qed.

(** InflateInvLoop.dispatch_ok over pinvc (a named model fact:        , E9p model part) *)
Definition dispatch_okc_stmt : Prop :=
  forall (iv : ivariant) (flush NI NO WN TOT0 : Z), 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
    forall w, pinvc NI NO WN TOT0 w -> gok iv flush w = true /\ apostc NI NO WN TOT0 w (dispatch iv flush w).
