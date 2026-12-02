(*         (ZIB_P,           ): the P twin of        's                   (model only, its text over IbA_DistSp).
   The model side of the copy loop. dcopy_k (IbA_DistS) as one bwhile over the trip
   (ROOM, then match_copy_trip), the trip split at ROOM, match_copy_trip on its two paths with explicit counts, and
   copy_self's array facts (length kept, bytes kept below 256). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbA_DistSp.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition dc_cond (w : iw) : bool := negb (is_length (w_s w) =? 0).
Definition dc_body : @BM ZArmsGen.ib_inst ZArmsGen.ib_outst unit :=
  bseq (ROOM ZArmsGen.ib_out) (bmod match_copy_trip).

Lemma dc_body_eq : forall (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst), dc_body b =
  match ROOM ZArmsGen.ib_out b with
  | BOk _ _ b2 => BOk unit tt (bset_w b2 (match_copy_trip (b_w b2)))
  | BOut _ b2 => BOut unit b2
  end.
Proof. intros b. unfold dc_body, bseq, bbind, bmod. destruct (ROOM ZArmsGen.ib_out b); reflexivity. Qed.

Lemma dbwhile_trip : forall F (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst), 0 < F -> is_length (w_s (b_w b)) <> 0 ->
  bwhile F dc_cond dc_body b =
  match dc_body b with BOk _ _ b' => bwhile (F - 1) dc_cond dc_body b' | BOut _ b' => BOut unit b' end.
Proof.
  intros F b HF Hl. unfold bwhile at 1. rewrite iterZ_step by exact HF. unfold dc_cond at 1. cbv beta.
  replace (negb (is_length (w_s (b_w b)) =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Hl).
  destruct (dc_body b); reflexivity.
Qed.

Lemma dbwhile_done : forall F (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst), is_length (w_s (b_w b)) = 0 ->
  bwhile F dc_cond dc_body b = BOk unit tt b.
Proof.
  intros F b Hl. unfold bwhile. destruct (Z_lt_le_dec 0 F) as [HF|HF].
  - rewrite iterZ_step by exact HF. unfold dc_cond. rewrite Hl. reflexivity.
  - rewrite iterZ_le0 by exact HF. reflexivity.
Qed.

(* the first trip is the loop's first turn *)
Lemma dcopy_k_eq : forall (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst), is_length (w_s (b_w b)) <> 0 ->
  dcopy_k b = bwhile 260 dc_cond dc_body b.
Proof.
  intros b Hl. rewrite dbwhile_trip by (first [lia | exact Hl]).
  unfold dcopy_k. cbv zeta. unfold bseq at 1, bbind at 1. fold dc_body.
  destruct (dc_body b); reflexivity.
Qed.

(** ** match_copy_trip on its two paths *)
Lemma mct_A : forall w,
  0 <= is_offset (w_s w) <= is_wsize (w_s w) -> is_wsize (w_s w) < 2 ^ 31 -> 0 < ir_left (w_r w) < 2 ^ 31 ->
  0 <= is_length (w_s w) < 2 ^ 31 -> is_wsize (w_s w) - is_offset (w_s w) < ir_left (w_r w) ->
  match_copy_trip w =
  mkW (iset_window (iset_length (w_s w) (is_length (w_s w)
                     - Z.min (ir_left (w_r w) - (is_wsize (w_s w) - is_offset (w_s w))) (is_length (w_s w))))
         (copy_self (is_window (w_s w)) (ir_put (w_r w) + (is_wsize (w_s w) - is_offset (w_s w))) (ir_put (w_r w))
            (Z.min (ir_left (w_r w) - (is_wsize (w_s w) - is_offset (w_s w))) (is_length (w_s w)))))
      (w_c w)
      (irset_left (irset_put (w_r w) (ir_put (w_r w)
                    + Z.min (ir_left (w_r w) - (is_wsize (w_s w) - is_offset (w_s w))) (is_length (w_s w))))
         (ir_left (w_r w) - Z.min (ir_left (w_r w) - (is_wsize (w_s w) - is_offset (w_s w))) (is_length (w_s w)))).
Proof.
  intros w H1 H2 H3 H4 H5. unfold match_copy_trip. cbv zeta.
  rewrite (wrap32_id (is_wsize (w_s w) - is_offset (w_s w))) by lia.
  destruct (Z.ltb_spec (is_wsize (w_s w) - is_offset (w_s w)) (ir_left (w_r w))) as [L|L]; [|lia].
  rewrite (wrap32_id (ir_left (w_r w) - (is_wsize (w_s w) - is_offset (w_s w)))) by lia.
  destruct (Z.ltb_spec (is_length (w_s w)) (ir_left (w_r w) - (is_wsize (w_s w) - is_offset (w_s w)))) as [L2|L2].
  - rewrite (Z.min_r _ (is_length (w_s w))) by lia. rewrite !wrap32_id by lia. reflexivity.
  - rewrite (Z.min_l _ (is_length (w_s w))) by lia. rewrite !wrap32_id by lia. reflexivity.
Qed.

Lemma mct_B : forall w,
  0 <= is_offset (w_s w) <= is_wsize (w_s w) -> is_wsize (w_s w) < 2 ^ 31 -> 0 < ir_left (w_r w) < 2 ^ 31 ->
  0 <= is_length (w_s w) < 2 ^ 31 -> ir_left (w_r w) <= is_wsize (w_s w) - is_offset (w_s w) ->
  match_copy_trip w =
  mkW (iset_window (iset_length (w_s w) (is_length (w_s w) - Z.min (ir_left (w_r w)) (is_length (w_s w))))
         (copy_self (is_window (w_s w)) (ir_put (w_r w) - is_offset (w_s w)) (ir_put (w_r w))
            (Z.min (ir_left (w_r w)) (is_length (w_s w)))))
      (w_c w)
      (irset_left (irset_put (w_r w) (ir_put (w_r w) + Z.min (ir_left (w_r w)) (is_length (w_s w))))
         (ir_left (w_r w) - Z.min (ir_left (w_r w)) (is_length (w_s w)))).
Proof.
  intros w H1 H2 H3 H4 H5. unfold match_copy_trip. cbv zeta.
  rewrite (wrap32_id (is_wsize (w_s w) - is_offset (w_s w))) by lia.
  destruct (Z.ltb_spec (is_wsize (w_s w) - is_offset (w_s w)) (ir_left (w_r w))) as [L|L]; [lia|].
  destruct (Z.ltb_spec (is_length (w_s w)) (ir_left (w_r w))) as [L2|L2].
  - rewrite (Z.min_r _ (is_length (w_s w))) by lia. rewrite !wrap32_id by lia. reflexivity.
  - rewrite (Z.min_l _ (is_length (w_s w))) by lia. rewrite !wrap32_id by lia. reflexivity.
Qed.

(** ** copy_self's array facts *)
Lemma arr_len_copy_self_nat : forall k (a : arr) from to, arr_len (copy_self_nat a from to k) = arr_len a.
Proof.
  induction k as [|k IH]; intros a from to; [reflexivity|]. cbn [copy_self_nat]. rewrite IH. apply arr_len_set.
Qed.

Lemma copy_self_nat_bytes : forall k (a : arr) from to n,
  (forall i, 0 <= i < n -> 0 <= arr_get a i < 256) -> 0 <= from -> from + Z.of_nat k <= n ->
  forall i, 0 <= i < n -> 0 <= arr_get (copy_self_nat a from to k) i < 256.
Proof.
  induction k as [|k IH]; intros a from to n Ha Hf Hk i Hi; cbn [copy_self_nat]; [exact (Ha i Hi)|].
  apply (IH _ (from + 1) (to + 1) n); [| lia | lia | exact Hi].
  intros j Hj. rewrite arr_get_set.
  destruct ((to =? j) && arr_inb a to); [apply Ha; lia | exact (Ha j Hj)].
Qed.
