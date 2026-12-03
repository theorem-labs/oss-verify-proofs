(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZArmsD — MATCH as one function of its state (pc-inflate,           ; Z1's S2)

    - [match_fc]: where MATCH copies from (window or output) and how much at most, or [None] when the distance is
      too far back.
    - [match_res w from c]: the state after MATCH copies [c] bytes from [from].
    - [arm_MATCH_leave] / [arm_MATCH_run] / [arm_MATCH_bad]: MATCH is one of these three. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsC.
Import ListNotations.
Local Open Scope Z_scope.

Definition match_fc (iv : ivariant) (s : inflate_state) (copyw put : Z) : option (fromptr * Z) :=
  if copyw <? is_offset s then
    let d := wrap32 (is_offset s - copyw) in
    if (is_whave s <? d) && (if iv_aux iv then negb (is_sane s =? 0) else true) then None
    else
      let '(cp, from) :=
        if is_wnext s <? d
        then let cp := wrap32 (d - is_wnext s) in (cp, FWin (is_wsize s - cp))
        else (d, FWin (is_wnext s - d)) in
      let cp := if is_length s <? cp then is_length s else cp in
      Some (from, cp)
  else Some (FOut (put - is_offset s), is_length s).

Definition match_res (w : iw) (from : fromptr) (c : Z) : iw :=
  let r := w_r w in
  let s1 := iset_length (w_s w) (wrap32 (is_length (w_s w) - c)) in
  let r1 := irset_left r ((ir_left r - c)) in
  let res := mc_nat (Z.to_nat c) (is_window s1) (ic_outbuf (w_c w)) (ir_put r1) from in
  let w2 := mkW s1 (icset_outbuf (w_c w) (fst (fst res))) (irset_put r1 (snd (fst res))) in
  if is_length s1 =? 0 then mkW (iset_mode s1 LEN) (w_c w2) (w_r w2) else w2.

Lemma arm_MATCH_leave : forall iv w, ir_left (w_r w) = 0 -> arm_MATCH iv w = ALeave w.
Proof. intros iv w H. unfold arm_MATCH. cbv [abind gr aleave]. rewrite H. reflexivity. Qed.

Lemma match_copy_eq : forall win ob p f c, 0 <= c < 2 ^ 32 ->
  match_copy win (ob, p, f, c)
  = (fst (fst (mc_nat (Z.to_nat c) win ob p f)), snd (fst (mc_nat (Z.to_nat c) win ob p f)),
     snd (mc_nat (Z.to_nat c) win ob p f), 0).
Proof.
  intros win ob p f c H. destruct (Z.eqb_spec c 0) as [E|E].
  - subst c. unfold match_copy. rewrite loopZ_le0 by (cbn [snd]; lia). reflexivity.
  - replace c with (Z.of_nat (S (Z.to_nat c - 1))) by lia.
    rewrite match_copy_mc by lia. rewrite Nat2Z.id.
    destruct (mc_nat (S (Z.to_nat c - 1)) win ob p f) as [[ob' p'] f']. reflexivity.
Qed.

Lemma arm_MATCH_run : forall iv w from cp,
  ir_left (w_r w) <> 0 ->
  match_fc iv (w_s w) ((ir_out (w_r w) - ir_left (w_r w))) (ir_put (w_r w)) = Some (from, cp) ->
  0 <= Z.min (ir_left (w_r w)) cp < 2 ^ 32 ->
  arm_MATCH iv w = ARun tt (match_res w from (Z.min (ir_left (w_r w)) cp)).
Proof.
  intros iv w from cp H0 Hfc Hc. unfold arm_MATCH.
  cbv [abind gr gs ur us aret aleave go_bad set_msg set_mode uc].
  destruct (Z.eqb_spec (ir_left (w_r w)) 0) as [E|E]; [contradiction|].
  unfold match_fc in Hfc. cbv zeta in *.
  set (copyw := (ir_out (w_r w) - ir_left (w_r w))) in *.
  assert (Hm : forall c, (if ir_left (w_r w) <? c then ir_left (w_r w) else c) = Z.min (ir_left (w_r w)) c)
    by (intros c; destruct (Z.ltb_spec (ir_left (w_r w)) c); lia).
  destruct (copyw <? is_offset (w_s w)).
  - destruct ((is_whave (w_s w) <? wrap32 (is_offset (w_s w) - copyw)) && _); [discriminate Hfc|].
    destruct (is_wnext (w_s w) <? wrap32 (is_offset (w_s w) - copyw)); injection Hfc as <- <-;
      rewrite Hm; rewrite match_copy_eq by exact Hc; unfold match_res;
      cbn [w_s w_c w_r wset_s wset_r wset_c];
      match goal with |- (if ?b then _ else _) _ = _ => destruct b end; reflexivity.
  - injection Hfc as <- <-. rewrite Hm. rewrite match_copy_eq by exact Hc. unfold match_res.
    cbn [w_s w_c w_r wset_s wset_r wset_c].
    match goal with |- (if ?b then _ else _) _ = _ => destruct b end; reflexivity.
Qed.

Definition bad_res (w : iw) : iw :=
  wset_s (wset_c w (icset_msg (w_c w) MSG_invalid_distance_too_far_back)) (iset_mode (w_s w) BAD).

Lemma arm_MATCH_bad : forall iv w,
  ir_left (w_r w) <> 0 ->
  match_fc iv (w_s w) ((ir_out (w_r w) - ir_left (w_r w))) (ir_put (w_r w)) = None ->
  arm_MATCH iv w = ARun tt (bad_res w).
Proof.
  intros iv w H0 Hfc. unfold arm_MATCH.
  cbv [abind gr gs ur us aret aleave go_bad set_msg set_mode uc].
  destruct (Z.eqb_spec (ir_left (w_r w)) 0) as [E|E]; [contradiction|].
  unfold match_fc in Hfc. cbv zeta in *.
  set (copyw := (ir_out (w_r w) - ir_left (w_r w))) in *.
  destruct (copyw <? is_offset (w_s w)); [|discriminate Hfc].
  destruct ((is_whave (w_s w) <? wrap32 (is_offset (w_s w) - copyw)) && _); [|].
  - reflexivity.
  - destruct (is_wnext (w_s w) <? wrap32 (is_offset (w_s w) - copyw)); discriminate Hfc.
Qed.

(** ** [More] through the same copy *)

Lemma more_match_res : forall dI dO V u from c, More dI dO V u -> 0 <= c <= ir_left (w_r V) ->
  More dI dO (match_res V from c) (match_res u from c).
Proof.
  intros dI dO V u from c M Hc. pose proof M as M'. more_open M'.
  unfold match_res. cbv zeta. rewrite Hs.
  set (s1 := iset_length (w_s V) (wrap32 (is_length (w_s V) - c))).
  assert (Mid : More dI dO
            (mkW s1 (icset_outbuf (w_c V) (fst (fst (mc_nat (Z.to_nat c) (is_window s1) (ic_outbuf (w_c V))
                                                    (ir_put (irset_left (w_r V) ((ir_left (w_r V) - c)))) from))))
                 (irset_put (irset_left (w_r V) ((ir_left (w_r V) - c)))
                    (snd (fst (mc_nat (Z.to_nat c) (is_window s1) (ic_outbuf (w_c V))
                               (ir_put (irset_left (w_r V) ((ir_left (w_r V) - c)))) from)))))
            (mkW s1 (icset_outbuf (w_c u) (fst (fst (mc_nat (Z.to_nat c) (is_window s1) (ic_outbuf (w_c u))
                                                    (ir_put (irset_left (w_r u) ((ir_left (w_r u) - c)))) from))))
                 (irset_put (irset_left (w_r u) ((ir_left (w_r u) - c)))
                    (snd (fst (mc_nat (Z.to_nat c) (is_window s1) (ic_outbuf (w_c u))
                               (ir_put (irset_left (w_r u) ((ir_left (w_r u) - c)))) from)))))).
  { rewrite !mc_nat_pos.
    constructor; cbn [w_s w_c w_r ic_input ic_outbuf ic_total_in ic_total_out ic_adler ic_data_type ic_msg icset_outbuf
                      ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret irset_put irset_left];
      rewrite ?Hnx, ?Hpt, ?Hhd, ?Hbt, ?Hrt, ?Hti, ?Hto, ?Had, ?Hdt, ?Hms, ?Hhv, ?Hin, ?Hou;
      first [ reflexivity
            | assumption
            | (rewrite ?Hlf; rewrite ?wrap32_id by lia; lia)
            | (intros i; apply mc_nat_agree; [exact Hob | lia | lia | lia])
            | (rewrite mc_nat_len; rewrite ?Hlf; rewrite ?wrap32_id by lia; lia)
            | apply wrap32_range
            | lia ]. }
  destruct (is_length s1 =? 0).
  - destruct Mid. constructor; cbn [w_s w_c w_r] in *; first [assumption | reflexivity].
  - exact Mid.
Qed.
