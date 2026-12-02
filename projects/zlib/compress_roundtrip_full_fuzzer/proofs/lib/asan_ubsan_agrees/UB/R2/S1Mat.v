(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.S1Mat — MATCH on both machines, piece by piece (            ,           ; S1)

    - [fmatch]: the fast path's match tail (dodist after the distance extra bits), as one function.
    - [arm_MATCH] for [ivar_slow] in three normal forms: from the output, too far back, from the window; each copies
      one piece [mpiece] (or goes BAD). *)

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

(** The fast match tail, text                                 (after the distance's extra bits are dropped). *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition fmatch (x : ffx) (f : ffs) : fstep :=
      let op := (f_out f - x_beg x) in
      if op <? f_dist f then
        let op := wrap32 (f_dist f - op) in
        if (x_whave x <? op) && negb (x_sane x =? 0) then
          FBreak (fset_op f op) BAD (Some MSG_invalid_distance_too_far_back)
        else
        let f := fset_op f op in
        let f :=
          if x_wnext x =? 0 then
            let f := fset_from f (FWin (x_wsize x - f_op f)) in
            if f_op f <? f_len f then
              let f := fset_len f (wrap32 (f_len f - f_op f)) in
              let f := copy_op x f in
              fset_from f (FOut (f_out f - f_dist f))
            else f
          else if x_wnext x <? f_op f then
            let f := fset_from f (FWin (x_wsize x + x_wnext x - f_op f)) in
            let f := fset_op f (wrap32 (f_op f - x_wnext x)) in
            if f_op f <? f_len f then
              let f := fset_len f (wrap32 (f_len f - f_op f)) in
              let f := copy_op x f in
              let f := fset_from f (FWin 0) in
              if x_wnext x <? f_len f then
                let f := fset_op f (x_wnext x) in
                let f := fset_len f (wrap32 (f_len f - f_op f)) in
                let f := copy_op x f in
                fset_from f (FOut (f_out f - f_dist f))
              else f
            else f
          else
            let f := fset_from f (FWin (x_wnext x - f_op f)) in
            if f_op f <? f_len f then
              let f := fset_len f (wrap32 (f_len f - f_op f)) in
              let f := copy_op x f in
              fset_from f (FOut (f_out f - f_dist f))
            else f in
        let f := copy_while3 x f in
        FCont (copy_tail x f)
      else
        let f := fset_from f (FOut (f_out f - f_dist f)) in
        let f := copy_do3 x f in
        FCont (copy_tail x f).

(** The distance's extra-bit pulls. *)
Definition dextra (x : ffx) (op : Z) (f : ffs) : ffs :=
  if f_bits f <? op then let f := fpull x f in if f_bits f <? op then fpull x f else f else f.

(** The fast state at the match tail: base, extra pulls, extra value, drop. *)
Definition dbase (x : ffx) (ed : Z) (g : ffs) : ffs :=
  let f := dextra x (Z.land (code_op ed) 15) (fset_dist (fdrop g (code_bits ed)) (code_val ed)) in
  fdrop (fset_dist f (wrap32 (f_dist f + Z.land (wrap32 (f_hold f)) (zmask (Z.land (code_op ed) 15)))))
        (Z.land (code_op ed) 15).

(** One step of [dodist] with the base branch named.  Proved by conversion: no zeta-reduction of the match tail's
    nested lets (cbn [dodist] expands them exponentially; 240 s and still running). *)
Lemma dodist_S_eq : forall k x s here f, dodist (S k) x s here f =
  if negb (Z.land (code_op here) 16 =? 0) then fmatch x (dbase x here f)
  else if Z.land (code_op here) 64 =? 0 then
    dodist k x s (code_at s (is_distcode s) (code_val here + Z.land (f_hold (fdrop f (code_bits here)))
                                                                   (zmask (code_op here))))
                 (fdrop f (code_bits here))
  else FBreak (fdrop f (code_bits here)) BAD (Some MSG_invalid_distance_code).
Proof. intros k x s here f. exact_no_check (eq_refl (dodist (S k) x s here f)). Qed.

Lemma dodist1_base : forall x s ed g, 16 <= code_op ed <= 31 -> dodist 1 x s ed g = fmatch x (dbase x ed g).
Proof.
  intros x s ed g H. destruct (base_bits (code_op ed) H) as (B16 & _). rewrite dodist_S_eq, B16. reflexivity.
Qed.

Lemma dodist1_bad : forall x s ed g, Z.land (code_op ed) 16 = 0 -> Z.land (code_op ed) 64 <> 0 ->
  dodist 1 x s ed g = FBreak (fdrop g (code_bits ed)) BAD (Some MSG_invalid_distance_code).
Proof.
  intros x s ed g H16 H64. rewrite dodist_S_eq, H16. apply Z.eqb_neq in H64. rewrite H64. reflexivity.
Qed.

(** The length's extra bits and the distance pre-pull, named. *)
Definition lext (x : ffx) (op : Z) (f : ffs) : ffs :=
  if negb (op =? 0) then
    let f := if f_bits f <? op then fpull x f else f in
    let f := fset_len f (wrap32 (f_len f + Z.land (wrap32 (f_hold f)) (zmask op))) in
    fdrop f op
  else f.
Definition lbase (x : ffx) (here : Z) (f : ffs) : ffs :=
  fpull2_if x (lext x (Z.land (code_op here) 15) (fset_len f (code_val here))).

Lemma dolen_S_eq : forall k x s here f, dolen (S k) x s here f =
  if code_op here =? 0 then
    FCont (fset_out (fset_ob (fdrop f (code_bits here))
                       (arr_set (f_ob (fdrop f (code_bits here))) (f_out (fdrop f (code_bits here)))
                                (wrap8 (code_val here))))
                    (f_out (fdrop f (code_bits here)) + 1))
  else if negb (Z.land (code_op here) 16 =? 0) then
    dodist 4 x s (code_at s (is_distcode s) (Z.land (f_hold (lbase x here (fdrop f (code_bits here)))) (x_dmask x)))
                 (lbase x here (fdrop f (code_bits here)))
  else if Z.land (code_op here) 64 =? 0 then
    dolen k x s (code_at s (is_lencode s) (code_val here + Z.land (f_hold (fdrop f (code_bits here)))
                                                                 (zmask (code_op here))))
                (fdrop f (code_bits here))
  else if negb (Z.land (code_op here) 32 =? 0) then FBreak (fdrop f (code_bits here)) TYPE None
  else FBreak (fdrop f (code_bits here)) BAD (Some MSG_invalid_literal_length_code).
Proof. intros k x s here f. exact_no_check (eq_refl (dolen (S k) x s here f)). Qed.

(** ** The slow MATCH, one piece *)

Definition mpiece (w : iw) (from : fromptr) (n : Z) : iw :=
  mkW (if is_length (w_s w) - n =? 0 then iset_mode (iset_length (w_s w) (is_length (w_s w) - n)) LEN
       else iset_length (w_s w) (is_length (w_s w) - n))
      (icset_outbuf (w_c w) (fst (fst (cpn (is_window (w_s w)) (Z.to_nat n) (ic_outbuf (w_c w), ir_put (w_r w), from)))))
      (irset_put (irset_left (w_r w) (ir_left (w_r w) - n))
                 (snd (fst (cpn (is_window (w_s w)) (Z.to_nat n) (ic_outbuf (w_c w), ir_put (w_r w), from))))).

Definition mbad (w : iw) : iw :=
  wset_s (wset_c w (icset_msg (w_c w) MSG_invalid_distance_too_far_back)) (iset_mode (w_s w) BAD).

(** The piece's tail: left / length updates, the copy, the mode. *)
Lemma mtail_eq : forall w from n, 1 <= n <= ir_left (w_r w) -> n <= is_length (w_s w) ->
  ir_left (w_r w) < 2 ^ 64 -> is_length (w_s w) < 2 ^ 32 ->
  abind (ur (fun r => irset_left r ((ir_left r - n)))) (fun _ =>
  abind (us (fun s => iset_length s (wrap32 (is_length s - n)))) (fun _ =>
  abind (fun w => let '(ob, put, _, _) :=
                    match_copy (is_window (w_s w)) (ic_outbuf (w_c w), ir_put (w_r w), from, n) in
                  ARun tt (wset_r (wset_c w (icset_outbuf (w_c w) ob)) (irset_put (w_r w) put))) (fun _ =>
  abind (gs (fun s => s)) (fun s => if is_length s =? 0 then set_mode LEN else aret tt)))) w
  = ARun tt (mpiece w from n).
Proof.
  intros w from n Hn Hl H32 Hl32.
  cbv [abind ur us gs]. cbn [w_s w_c w_r wset_s wset_c wset_r irset_left iset_length is_length is_window ic_outbuf
                             ir_put ir_left].
  rewrite ?(wrap32_id (ir_left (w_r w) - n)) by lia. rewrite ?(wrap32_id (is_length (w_s w) - n)) by lia.
  rewrite match_copy_eq by lia.
  unfold mpiece.
  destruct (cpn (is_window (w_s w)) (Z.to_nat n) (ic_outbuf (w_c w), ir_put (w_r w), from)) as [[ob put] fr].
  cbn [fst snd w_s w_c w_r wset_s wset_c wset_r is_length iset_length].
  destruct (is_length (w_s w) - n =? 0); reflexivity.
Qed.

(** The written count and the window distance of a MATCH state. *)
Definition mW (w : iw) : Z := ir_out (w_r w) - ir_left (w_r w).
Definition mop (w : iw) : Z := is_offset (w_s w) - mW w.

Lemma MATCH_out : forall w, 0 < ir_left (w_r w) < 2 ^ 64 -> 0 <= mW w < 2 ^ 64 -> is_offset (w_s w) <= mW w ->
  1 <= is_length (w_s w) <= ir_left (w_r w) -> is_length (w_s w) < 2 ^ 32 ->
  arm_MATCH ivar_slow w = ARun tt (mpiece w (FOut (ir_put (w_r w) - is_offset (w_s w))) (is_length (w_s w))).
Proof.
  intros w H1 H2 H3 H4 H5. unfold mW in *. unfold arm_MATCH. cbv [abind gr gs aret].
  replace (ir_left (w_r w) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite ?(wrap32_id (ir_out (w_r w) - ir_left (w_r w))) by lia.
  replace (ir_out (w_r w) - ir_left (w_r w) <? is_offset (w_s w)) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (ir_left (w_r w) <? is_length (w_s w)) with false by (symmetry; apply Z.ltb_ge; lia).
  cbv beta iota. apply mtail_eq; lia.
Qed.

Lemma MATCH_far : forall w, 0 < ir_left (w_r w) < 2 ^ 64 -> 0 <= mW w < 2 ^ 64 -> mW w < is_offset (w_s w) < 2 ^ 32 ->
  is_whave (w_s w) < mop w -> is_sane (w_s w) <> 0 ->
  arm_MATCH ivar_slow w = ARun tt (mbad w).
Proof.
  intros w H1 H2 H3 H4 H5. unfold mop, mW in *. unfold arm_MATCH. cbv [abind gr gs aret iv_aux ivar_slow].
  replace (ir_left (w_r w) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite ?(wrap32_id (ir_out (w_r w) - ir_left (w_r w))) by lia.
  replace (ir_out (w_r w) - ir_left (w_r w) <? is_offset (w_s w)) with true by (symmetry; apply Z.ltb_lt; lia).
  rewrite ?(wrap32_id (is_offset (w_s w) - (ir_out (w_r w) - ir_left (w_r w)))) by lia.
  replace (is_whave (w_s w) <? is_offset (w_s w) - (ir_out (w_r w) - ir_left (w_r w))) with true
    by (symmetry; apply Z.ltb_lt; lia).
  replace (is_sane (w_s w) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  reflexivity.
Qed.

Lemma MATCH_wrap : forall w, 0 < ir_left (w_r w) < 2 ^ 64 -> 0 <= mW w < 2 ^ 64 -> mW w < is_offset (w_s w) < 2 ^ 32 ->
  mop w <= is_whave (w_s w) -> 0 <= is_wnext (w_s w) < mop w ->
  1 <= is_length (w_s w) <= ir_left (w_r w) -> is_length (w_s w) < 2 ^ 32 ->
  arm_MATCH ivar_slow w
  = ARun tt (mpiece w (FWin (is_wsize (w_s w) - (mop w - is_wnext (w_s w))))
                   (if is_length (w_s w) <? mop w - is_wnext (w_s w) then is_length (w_s w)
                    else mop w - is_wnext (w_s w))).
Proof.
  intros w H1 H2 H3 H4 H5 H6 H7. unfold mop, mW in *. unfold arm_MATCH. cbv [abind gr gs aret iv_aux ivar_slow].
  replace (ir_left (w_r w) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite ?(wrap32_id (ir_out (w_r w) - ir_left (w_r w))) by lia.
  replace (ir_out (w_r w) - ir_left (w_r w) <? is_offset (w_s w)) with true by (symmetry; apply Z.ltb_lt; lia).
  rewrite ?(wrap32_id (is_offset (w_s w) - (ir_out (w_r w) - ir_left (w_r w)))) by lia.
  replace (is_whave (w_s w) <? is_offset (w_s w) - (ir_out (w_r w) - ir_left (w_r w))) with false
    by (symmetry; apply Z.ltb_ge; lia).
  replace (is_wnext (w_s w) <? is_offset (w_s w) - (ir_out (w_r w) - ir_left (w_r w))) with true
    by (symmetry; apply Z.ltb_lt; lia).
  rewrite ?(wrap32_id (is_offset (w_s w) - (ir_out (w_r w) - ir_left (w_r w)) - is_wnext (w_s w))) by lia.
  cbv beta iota delta [andb].
  assert (Hc : forall c, c <= is_length (w_s w) -> (ir_left (w_r w) <? c) = false) by (intros c Hc; apply Z.ltb_ge; lia).
  destruct (Z.ltb_spec (is_length (w_s w)) (is_offset (w_s w) - (ir_out (w_r w) - ir_left (w_r w)) - is_wnext (w_s w)));
    (rewrite Hc by lia); cbv beta iota; apply mtail_eq; lia.
Qed.

Lemma MATCH_cont : forall w, 0 < ir_left (w_r w) < 2 ^ 64 -> 0 <= mW w < 2 ^ 64 -> mW w < is_offset (w_s w) < 2 ^ 32 ->
  mop w <= is_whave (w_s w) -> mop w <= is_wnext (w_s w) ->
  1 <= is_length (w_s w) <= ir_left (w_r w) -> is_length (w_s w) < 2 ^ 32 ->
  arm_MATCH ivar_slow w
  = ARun tt (mpiece w (FWin (is_wnext (w_s w) - mop w))
                   (if is_length (w_s w) <? mop w then is_length (w_s w) else mop w)).
Proof.
  intros w H1 H2 H3 H4 H5 H6 H7. unfold mop, mW in *. unfold arm_MATCH. cbv [abind gr gs aret iv_aux ivar_slow].
  replace (ir_left (w_r w) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite ?(wrap32_id (ir_out (w_r w) - ir_left (w_r w))) by lia.
  replace (ir_out (w_r w) - ir_left (w_r w) <? is_offset (w_s w)) with true by (symmetry; apply Z.ltb_lt; lia).
  rewrite ?(wrap32_id (is_offset (w_s w) - (ir_out (w_r w) - ir_left (w_r w)))) by lia.
  replace (is_whave (w_s w) <? is_offset (w_s w) - (ir_out (w_r w) - ir_left (w_r w))) with false
    by (symmetry; apply Z.ltb_ge; lia).
  replace (is_wnext (w_s w) <? is_offset (w_s w) - (ir_out (w_r w) - ir_left (w_r w))) with false
    by (symmetry; apply Z.ltb_ge; lia).
  cbv beta iota delta [andb].
  assert (Hc : forall c, c <= is_length (w_s w) -> (ir_left (w_r w) <? c) = false) by (intros c Hc; apply Z.ltb_ge; lia).
  destruct (Z.ltb_spec (is_length (w_s w)) (is_offset (w_s w) - (ir_out (w_r w) - ir_left (w_r w))));
    (rewrite Hc by lia); cbv beta iota; apply mtail_eq; lia.
Qed.

(** ** The fast match tail in named pieces (kernel-checked unfoldings) *)

Definition toOut (f : ffs) : ffs := fset_from f (FOut (f_out f - f_dist f)).
Definition FOUT (x : ffx) (f : ffs) : fstep := FCont (copy_tail x (copy_do3 x (toOut f))).
(** One window piece of [f_op] bytes when the match is longer, then the output. *)
Definition W0 (x : ffx) (f : ffs) : ffs :=
  if f_op f <? f_len f then toOut (copy_op x (fset_len f (wrap32 (f_len f - f_op f)))) else f.
Definition WW2 (x : ffx) (f : ffs) : ffs :=
  if x_wnext x <? f_len f then toOut (copy_op x (fset_len (fset_op f (x_wnext x)) (wrap32 (f_len f - x_wnext x))))
  else f.
Definition WW1 (x : ffx) (g : ffs) : ffs :=
  if f_op g <? f_len g then WW2 x (fset_from (copy_op x (fset_len g (wrap32 (f_len g - f_op g)))) (FWin 0)) else g.
Definition WW (x : ffx) (f : ffs) : ffs := WW1 x (fset_op f (wrap32 (f_op f - x_wnext x))).
Definition WIN (x : ffx) (f : ffs) : ffs :=
  if x_wnext x =? 0 then W0 x (fset_from f (FWin (x_wsize x - f_op f)))
  else if x_wnext x <? f_op f then WW x (fset_from f (FWin (x_wsize x + x_wnext x - f_op f)))
  else W0 x (fset_from f (FWin (x_wnext x - f_op f))).
Definition FWIN (x : ffx) (f : ffs) (op : Z) : fstep :=
  if (x_whave x <? op) && negb (x_sane x =? 0) then FBreak (fset_op f op) BAD (Some MSG_invalid_distance_too_far_back)
  else FCont (copy_tail x (copy_while3 x (WIN x (fset_op f op)))).

Lemma fmatch_eq : forall x f, fmatch x f =
  if (f_out f - x_beg x) <? f_dist f then FWIN x f (wrap32 (f_dist f - (f_out f - x_beg x)))
  else FOUT x f.
Proof. intros x f. exact_no_check (eq_refl (fmatch x f)). Qed.

End RtBudS.
