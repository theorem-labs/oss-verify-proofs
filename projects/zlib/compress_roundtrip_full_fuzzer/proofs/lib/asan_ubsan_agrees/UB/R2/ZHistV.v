(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistV — unary facts about the bit-reading prefixes (pc-inflate,           ; Z1's S2, layer 2) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** What a bit-buffer step leaves alone. *)
Definition BFr (w w' : iw) : Prop :=
  w_s w' = w_s w /\ w_c w' = w_c w /\ ir_put (w_r w') = ir_put (w_r w) /\ ir_left (w_r w') = ir_left (w_r w)
  /\ ir_out (w_r w') = ir_out (w_r w).

Lemma BFr_refl : forall w, BFr w w.
Proof. intros w. repeat split. Qed.

Lemma BFr_trans : forall w1 w2 w3, BFr w1 w2 -> BFr w2 w3 -> BFr w1 w3.
Proof.
  intros w1 w2 w3 (A1 & A2 & A3 & A4 & A5) (B1 & B2 & B3 & B4 & B5). unfold BFr.
  rewrite B1, B2, B3, B4, B5. auto.
Qed.

Lemma pullbyte_frame : forall w x w', PULLBYTE w = ARun x w' -> BFr w w'.
Proof.
  intros w x w' E. unfold PULLBYTE in E. destruct (ir_have (w_r w) =? 0); [discriminate E|].
  injection E as _ <-. unfold BFr. cbn. repeat split.
Qed.

Lemma needbits_frame : forall k n w x w', NEEDBITS_k k n w = ARun x w' -> BFr w w'.
Proof.
  induction k as [|k IH]; intros n w x w' E; cbn [NEEDBITS_k] in E.
  - unfold aret in E. injection E as _ <-. apply BFr_refl.
  - cbv [abind gr] in E. destruct (ir_bits (w_r w) <? n).
    + destruct (PULLBYTE w) as [x1 w1 | w1 | rc w1] eqn:Ep; try discriminate E.
      apply (BFr_trans w w1 w'); [exact (pullbyte_frame w x1 w1 Ep) | exact (IH n w1 x w' E)].
    + unfold aret in E. injection E as _ <-. apply BFr_refl.
Qed.

(** DISTEXT's prefix: the offset grows by less than [2 ^ extra]; nothing else that MATCH reads moves. *)
Lemma distext_block : forall iv (s : inflate_state) w w' x,
  (if negb (is_extra s =? 0) then
     NEEDBITS (is_extra s) ;;
     do v <- BITS (is_extra s) ;
     us (fun s => iset_offset s (wrap32 (is_offset s + v))) ;;
     DROPBITS (is_extra s) ;;
     add_back iv (is_extra s)
   else aret tt) w = ARun x w' ->
  0 <= is_extra s -> 0 <= is_offset (w_s w) -> is_offset (w_s w) + 2 ^ is_extra s - 1 < 2 ^ 32 ->
  is_offset (w_s w) <= is_offset (w_s w') <= is_offset (w_s w) + 2 ^ is_extra s - 1
  /\ is_mode (w_s w') = is_mode (w_s w) /\ is_length (w_s w') = is_length (w_s w)
  /\ is_wsize (w_s w') = is_wsize (w_s w) /\ is_whave (w_s w') = is_whave (w_s w) /\ is_wnext (w_s w') = is_wnext (w_s w)
  /\ is_sane (w_s w') = is_sane (w_s w) /\ w_c w' = w_c w
  /\ ir_put (w_r w') = ir_put (w_r w) /\ ir_left (w_r w') = ir_left (w_r w) /\ ir_out (w_r w') = ir_out (w_r w).
Proof.
  intros iv s w w' x E He Ho Hb.
  destruct (Z.eqb_spec (is_extra s) 0) as [E0|E0]; cbn [negb] in E.
  - unfold aret in E. injection E as _ <-. rewrite E0. cbn [Z.pow Z.pow_pos]. repeat split; lia.
  - cbv [abind] in E. unfold NEEDBITS in E.
    destruct (NEEDBITS_k 8 (is_extra s) w) as [x1 w1 | w1 | rc w1] eqn:En; try discriminate E.
    destruct (needbits_frame 8 (is_extra s) w x1 w1 En) as (F1 & F2 & F3 & F4 & F5).
    cbv [BITS gr us DROPBITS ur add_back aux aret abind] in E.
    pose proof (BITSv_bound (ir_hold (w_r w1)) (is_extra s) He) as BV.
    destruct (iv_aux iv); injection E as _ <-; cbn [w_s w_c w_r wset_s wset_r];
      rewrite F1; cbn [is_offset is_mode is_length is_wsize is_whave is_wnext is_sane iset_offset iset_back
                            ir_put ir_left ir_out irset_bits irset_hold];
      rewrite ?F2, ?F3, ?F4, ?F5;
      (rewrite ?(wrap32_id (is_offset (w_s w) + BITSv (ir_hold (w_r w1)) (is_extra s))) by lia);
      repeat split; try lia; reflexivity.
Qed.

(** A decode returns a table entry read at [index h] for some hold [h], and moves only the bit buffer. *)
Lemma decode_k_entry : forall k p index need w here w', DECODE_k k p index need w = ARun here w' ->
  (exists h, here = code_at (w_s w) p (index h)) /\ BFr w w'.
Proof.
  induction k as [|k IH]; intros p index need w here w' E; cbn [DECODE_k] in E.
  - cbv [abind HOLD gr gs] in E. injection E as <- <-. split; [eexists; reflexivity | apply BFr_refl].
  - cbv [abind HOLD gr gs aret] in E.
    destruct (need (code_at (w_s w) p (index (ir_hold (w_r w)))) <=? ir_bits (w_r w)).
    + injection E as <- <-. split; [eexists; reflexivity | apply BFr_refl].
    + destruct (PULLBYTE w) as [x1 w1 | w1 | rc w1] eqn:Ep; try discriminate E.
      pose proof (pullbyte_frame w x1 w1 Ep) as F1.
      destruct (IH p index need w1 here w' E) as ((h & Eh) & F2).
      split; [| exact (BFr_trans w w1 w' F1 F2)].
      exists h. rewrite Eh. destruct F1 as (S1 & _). rewrite S1. reflexivity.
Qed.
