(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2Leave — IH3 step 1 (pc-inflate,           ): why an inflate call leaves, at ANY flush (DRAFT r0).

    [LVW fl w]: a leave of the arm loop happens only with no input left (have = 0), no room left (left = 0), a
    return code already set (DONE / BAD), or at a Z_BLOCK / Z_TREES stop. Stated per arm of spec/zmodel/InflateArms
    as [LOK], an [ares]-postcondition on ALeave results only. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Local Open Scope Z_scope.

Definition RCX (rc : Z) : Prop := rc <> Z_OK /\ rc <> Z_BUF_ERROR.

Definition LVW (fl : Z) (w : iw) : Prop :=
  ir_have (w_r w) = 0 \/ ir_left (w_r w) = 0 \/ RCX (ir_ret (w_r w)) \/ fl = Z_BLOCK \/ fl = Z_TREES.

Definition lpost {A} (fl : Z) (a : ares A) : Prop :=
  match a with ALeave w' => LVW fl w' | ARet rc _ => RCX rc | _ => True end.

Definition LOK {A} (fl : Z) (m : AM A) : Prop := forall w, lpost fl (m w).

Section Rules.
Context {A B : Type}.
Variable fl : Z.

Lemma LOK_bind : forall (m : AM A) (f : A -> AM B), LOK fl m -> (forall a, LOK fl (f a)) -> LOK fl (abind m f).
Proof.
  intros m f Hm Hf w. unfold abind. specialize (Hm w). destruct (m w) as [a w'|w'|rc w']; cbn in *; auto.
  exact (Hf a w').
Qed.

Lemma LOK_ret : forall (a : A), LOK fl (aret a).
Proof. intros a w. exact I. Qed.

Lemma LOK_areturn : forall rc, RCX rc -> LOK fl (@areturn A rc).
Proof. intros rc H w. exact H. Qed.

Lemma LOK_gs : forall (f : inflate_state -> A), LOK fl (gs f).
Proof. intros f w. exact I. Qed.

Lemma LOK_gc : forall (f : icall -> A), LOK fl (gc f).
Proof. intros f w. exact I. Qed.

Lemma LOK_gr : forall (f : iregs -> A), LOK fl (gr f).
Proof. intros f w. exact I. Qed.

Lemma LOK_if : forall (b : bool) (m1 m2 : AM A), LOK fl m1 -> LOK fl m2 -> LOK fl (if b then m1 else m2).
Proof. intros [|] m1 m2 H1 H2; assumption. Qed.

(** A read whose value the rest may depend on: the read value is the one at the same [w]. *)
Lemma LOK_bind_gs : forall (f : inflate_state -> A) (k : A -> AM B),
  (forall w, lpost fl (k (f (w_s w)) w)) -> LOK fl (abind (gs f) k).
Proof. intros f k H w. exact (H w). Qed.

Lemma LOK_bind_gr : forall (f : iregs -> A) (k : A -> AM B),
  (forall w, lpost fl (k (f (w_r w)) w)) -> LOK fl (abind (gr f) k).
Proof. intros f k H w. exact (H w). Qed.

End Rules.

Lemma LOK_us : forall fl f, LOK fl (us f).
Proof. intros fl f w. exact I. Qed.
Lemma LOK_uc : forall fl f, LOK fl (uc f).
Proof. intros fl f w. exact I. Qed.
Lemma LOK_ur : forall fl f, LOK fl (ur f).
Proof. intros fl f w. exact I. Qed.

Lemma LOK_block : forall fl {A}, fl = Z_BLOCK \/ fl = Z_TREES -> LOK fl (@aleave A).
Proof. intros fl A H w. cbn. right; right; right. exact H. Qed.

(** ** The bit-pulling primitives leave only with no input left *)

Lemma LOK_PULLBYTE : forall fl, LOK fl PULLBYTE.
Proof.
  intros fl w. unfold PULLBYTE. destruct (ir_have (w_r w) =? 0) eqn:E; cbn; [|exact I].
  left. apply Z.eqb_eq. exact E.
Qed.

Lemma LOK_NEEDBITS_k : forall fl k n, LOK fl (NEEDBITS_k k n).
Proof.
  intros fl k n. induction k as [|k IH]; cbn [NEEDBITS_k]; [apply LOK_ret|].
  apply LOK_bind; [apply LOK_gr|]. intros bits. apply LOK_if; [|apply LOK_ret].
  apply LOK_bind; [apply LOK_PULLBYTE|]. intros _. exact IH.
Qed.

Lemma LOK_NEEDBITS : forall fl n, LOK fl (NEEDBITS n).
Proof. intros fl n. apply LOK_NEEDBITS_k. Qed.

Lemma LOK_DECODE_k : forall fl k p index need, LOK fl (DECODE_k k p index need).
Proof.
  intros fl k p index need. induction k as [|k IH]; cbn [DECODE_k].
  - apply LOK_bind; [apply LOK_gr|]. intros h. apply LOK_gs.
  - apply LOK_bind; [apply LOK_gr|]. intros h. apply LOK_bind; [apply LOK_gr|]. intros b.
    apply LOK_bind; [apply LOK_gs|]. intros here. apply LOK_if; [apply LOK_ret|].
    apply LOK_bind; [apply LOK_PULLBYTE|]. intros _. exact IH.
Qed.

Lemma LOK_amodify : forall fl f, LOK fl (amodify f).
Proof. intros fl f w. exact I. Qed.
Lemma LOK_aget : forall fl, LOK fl aget.
Proof. intros fl w. exact I. Qed.
Lemma LOK_crc_input : forall fl n, LOK fl (crc_input n).
Proof. intros fl n w. exact I. Qed.
Lemma LOK_aux : forall fl iv f, LOK fl (aux iv f).
Proof. intros fl iv f. unfold aux. destruct (iv_aux iv); [apply LOK_us | apply LOK_ret]. Qed.

(** The generic step: compose, case-split, and close the primitives; a guarded leave is left for the caller. *)
Ltac lok_prim :=
  first [ assumption | apply LOK_ret | (apply LOK_areturn; unfold RCX; split; cbv; congruence) | apply LOK_gs | apply LOK_gr | apply LOK_gc
        | apply LOK_us | apply LOK_uc | apply LOK_ur | apply LOK_NEEDBITS | apply LOK_PULLBYTE
        | apply LOK_DECODE_k | apply LOK_amodify | apply LOK_aget | apply LOK_crc_input | apply LOK_aux ].
Ltac lok_unf :=
  unfold set_mode, set_msg, go_bad, set_adler_check, BITS, HOLD, DROPBITS, INITBITS, BYTEBITS, CRC2, CRC4,
    aux, set_back, add_back, set_lens, lens_repeat, DECODE1, DECODE2.
Ltac lok :=
  repeat first
    [ progress lok_prim
    | apply LOK_bind; [| intros ?]
    | match goal with
      | |- LOK _ (if ?b then _ else _) => let E := fresh "E" in destruct b eqn:E
      | |- LOK _ (match ?x with _ => _ end) => destruct x
      end ].

(** ** First arms (calibration) *)

Section Arms.
Variable iv : ivariant.
Variable fl : Z.

Lemma LOK_tr : iv_flush_exits iv && (fl =? Z_TREES) = true -> forall {A}, LOK fl (@aleave A).
Proof.
  intros E A. apply LOK_block. apply andb_prop in E. destruct E as [_ E]. right. apply Z.eqb_eq. exact E.
Qed.

Lemma LOK_bt : iv_flush_exits iv && ((fl =? Z_BLOCK) || (fl =? Z_TREES)) = true -> forall {A}, LOK fl (@aleave A).
Proof.
  intros E A. apply LOK_block. apply andb_prop in E. destruct E as [_ E]. apply orb_prop in E.
  destruct E as [E|E]; apply Z.eqb_eq in E; [left|right]; exact E.
Qed.

Ltac lok_close :=
  first [ solve [eapply LOK_tr; eassumption] | solve [eapply LOK_bt; eassumption] ].

Lemma LOK_DONE : LOK fl arm_DONE.
Proof.
  intros w. unfold arm_DONE, abind, ur, aleave. cbn. right; right; left.
  unfold RCX. cbn. split; intros E; discriminate E.
Qed.

Lemma LOK_LIT : LOK fl arm_LIT.
Proof.
  intros w. unfold arm_LIT. cbn [abind gr]. destruct (ir_left (w_r w) =? 0) eqn:E.
  - cbn. right; left. apply Z.eqb_eq. exact E.
  - unfold abind, gs, uc, ur, set_mode, us. cbn. exact I.
Qed.

Lemma LOK_COPY : LOK fl arm_COPY.
Proof.
  intros w. unfold arm_COPY. cbn [abind gs]. destruct (negb (is_length (w_s w) =? 0)) eqn:L.
  - cbn [abind gr]. set (r := w_r w).
    destruct ((if ir_left r <? (if ir_have r <? is_length (w_s w) then ir_have r else is_length (w_s w))
               then ir_left r else (if ir_have r <? is_length (w_s w) then ir_have r else is_length (w_s w))) =? 0)
      eqn:C.
    + cbn. apply Z.eqb_eq in C. apply negb_true_iff in L. apply Z.eqb_neq in L.
      destruct (ir_left r <? _) eqn:E1; [right; left; exact C|].
      destruct (ir_have r <? is_length (w_s w)) eqn:E2; [left; exact C | exfalso; exact (L C)].
    + unfold abind, uc, ur, us. cbn. exact I.
  - unfold set_mode, us. cbn. exact I.
Qed.

Lemma LOK_BAD : LOK fl arm_BAD.
Proof.
  intros w. unfold arm_BAD, abind, ur, aleave. cbn. right; right; left.
  unfold RCX. cbn. split; intros E; discriminate E.
Qed.
Lemma LOK_MEM : LOK fl arm_MEM.
Proof. intros w. cbn. unfold RCX. split; cbv; congruence. Qed.
Lemma LOK_SYNC : LOK fl arm_SYNC.
Proof. intros w. cbn. unfold RCX. split; cbv; congruence. Qed.

Lemma LOK_LENGTH : LOK fl arm_LENGTH.
Proof. pose proof LOK_DONE. unfold arm_LENGTH. lok_unf. lok. Qed.

Lemma LOK_CHECK : LOK fl arm_CHECK.
Proof. pose proof LOK_LENGTH. unfold arm_CHECK. lok_unf. lok. Qed.

Lemma LOK_guard_left : forall (k : iregs -> AM unit), (forall r, LOK fl (k r)) ->
  LOK fl (abind (gr (fun r => r)) (fun r => if ir_left r =? 0 then aleave else k r)).
Proof.
  intros k H w. cbn [abind gr]. destruct (ir_left (w_r w) =? 0) eqn:E.
  - cbn. right; left. apply Z.eqb_eq. exact E.
  - exact (H (w_r w) w).
Qed.

Lemma LOK_MATCH : LOK fl (arm_MATCH iv).
Proof.
  unfold arm_MATCH. apply LOK_guard_left. intros r. lok_unf. lok.
  intros w'. destruct (match_copy _ _) as [[[? ?] ?] ?]. exact I.
Qed.

Lemma LOK_DISTEXT : LOK fl (arm_DISTEXT iv).
Proof. pose proof LOK_MATCH. unfold arm_DISTEXT. lok_unf. lok. Qed.
Lemma LOK_DIST : LOK fl (arm_DIST iv).
Proof. pose proof LOK_DISTEXT. unfold arm_DIST. lok_unf. lok. Qed.
Lemma LOK_LENEXT : LOK fl (arm_LENEXT iv).
Proof. pose proof LOK_DIST. unfold arm_LENEXT. lok_unf. lok. Qed.
Lemma LOK_LEN : LOK fl (arm_LEN iv).
Proof. pose proof LOK_LENEXT. unfold arm_LEN. lok_unf. lok. Qed.
Lemma LOK_LEN_ : LOK fl (arm_LEN_ iv).
Proof. pose proof LOK_LEN. unfold arm_LEN_. lok_unf. lok. Qed.

Lemma LOK_codelens_body : LOK fl codelens_body.
Proof. unfold codelens_body. lok_unf. lok. Qed.
Lemma LOK_codelens_while : forall k, LOK fl (codelens_while k).
Proof.
  induction k as [|k IH]; cbn [codelens_while]; [apply LOK_ret|]. pose proof LOK_codelens_body. lok.
Qed.
Lemma LOK_CODELENS : LOK fl (arm_CODELENS iv fl).
Proof.
  pose proof (LOK_codelens_while 321%nat). pose proof LOK_LEN_. unfold arm_CODELENS. lok_unf. lok; lok_close.
Qed.

Lemma LOK_lenlens_while1 : forall k, LOK fl (lenlens_while1 k).
Proof. induction k as [|k IH]; cbn [lenlens_while1]; [apply LOK_ret|]. lok_unf. lok. Qed.
Lemma LOK_lenlens_while2 : forall k, LOK fl (lenlens_while2 k).
Proof. induction k as [|k IH]; cbn [lenlens_while2]; [apply LOK_ret|]. lok_unf. lok. Qed.
Lemma LOK_LENLENS : LOK fl (arm_LENLENS iv fl).
Proof.
  pose proof (LOK_lenlens_while1 19%nat). pose proof (LOK_lenlens_while2 19%nat). pose proof LOK_CODELENS.
  unfold arm_LENLENS. lok_unf. lok.
Qed.
Lemma LOK_TABLE : LOK fl (arm_TABLE iv fl).
Proof. pose proof LOK_LENLENS. unfold arm_TABLE. lok_unf. lok. Qed.

Lemma LOK_COPY_ : LOK fl arm_COPY_.
Proof. pose proof LOK_COPY. unfold arm_COPY_. lok_unf. lok. Qed.
Lemma LOK_STORED : LOK fl (arm_STORED iv fl).
Proof. pose proof LOK_COPY_. unfold arm_STORED. lok_unf. lok; lok_close. Qed.
Lemma LOK_TYPEDO : LOK fl (arm_TYPEDO iv fl).
Proof. unfold arm_TYPEDO. lok_unf. lok; lok_close. Qed.
Lemma LOK_TYPE : LOK fl (arm_TYPE iv fl).
Proof. pose proof LOK_TYPEDO. unfold arm_TYPE. lok; lok_close. Qed.

Lemma LOK_DICT : LOK fl (arm_DICT iv fl).
Proof. pose proof LOK_TYPE. unfold arm_DICT. lok_unf. lok. Qed.
Lemma LOK_DICTID : LOK fl (arm_DICTID iv fl).
Proof. pose proof LOK_DICT. unfold arm_DICTID. lok_unf. lok. Qed.
Lemma LOK_HCRC : LOK fl arm_HCRC.
Proof. unfold arm_HCRC. lok_unf. lok. Qed.

End Arms.

(** ** The gzip header arms: their leaves need the input count in range at entry ([HR]) *)

(* U twin (pc-inflate           , R-3): the U arms lower have with no wrap32, so the invariant is have >= 0 only
   (live: 0 <= have < 2^32, which wrap32 kept for free). *)
Definition HR (w : iw) : Prop := 0 <= ir_have (w_r w).
Definition hpost {A} (fl : Z) (a : ares A) : Prop :=
  match a with ARun _ w' => HR w' | ALeave w' => LVW fl w' | ARet rc _ => RCX rc end.
Definition HT {A} (fl : Z) (m : AM A) : Prop := forall w, HR w -> hpost fl (m w).

Section HTRules.
Context {A B : Type}.
Variable fl : Z.

Lemma HT_bind : forall (m : AM A) (f : A -> AM B), HT fl m -> (forall a, HT fl (f a)) -> HT fl (abind m f).
Proof.
  intros m f Hm Hf w Hw. unfold abind. specialize (Hm w Hw). destruct (m w) as [a w'|w'|rc w']; cbn in *; auto.
  exact (Hf a w' Hm).
Qed.
Lemma HT_ret : forall (a : A), HT fl (aret a).
Proof. intros a w Hw. exact Hw. Qed.
Lemma HT_areturn : forall rc, RCX rc -> HT fl (@areturn A rc).
Proof. intros rc H w Hw. exact H. Qed.
Lemma HT_gs : forall (f : inflate_state -> A), HT fl (gs f).
Proof. intros f w Hw. exact Hw. Qed.
Lemma HT_gr : forall (f : iregs -> A), HT fl (gr f).
Proof. intros f w Hw. exact Hw. Qed.
Lemma HT_gc : forall (f : icall -> A), HT fl (gc f).
Proof. intros f w Hw. exact Hw. Qed.
End HTRules.

Lemma HT_aget : forall fl, HT fl aget.
Proof. intros fl w Hw. exact Hw. Qed.
Lemma HT_us : forall fl f, HT fl (us f).
Proof. intros fl f [s c r] Hw. exact Hw. Qed.
Lemma HT_uc : forall fl f, HT fl (uc f).
Proof. intros fl f [s c r] Hw. exact Hw. Qed.
Lemma HT_crc_input : forall fl n, HT fl (crc_input n).
Proof. intros fl n [s c r] Hw. exact Hw. Qed.
Lemma HT_ur : forall fl f, (forall r, 0 <= ir_have r -> 0 <= ir_have (f r)) -> HT fl (ur f).
Proof. intros fl f Hf [s c r] Hw. exact (Hf r Hw). Qed.
Lemma HT_PULLBYTE : forall fl, HT fl PULLBYTE.
Proof.
  intros fl [s c r] Hw. unfold PULLBYTE. cbn [w_r]. destruct (ir_have r =? 0) eqn:E; cbn.
  - left. apply Z.eqb_eq. exact E.
  - (* U: PULLBYTE lowers have by one with no wrap32 *) apply Z.eqb_neq in E.
    unfold wset_r, HR in *. cbn [w_r ir_have] in *. lia.
Qed.
Lemma HT_NEEDBITS_k : forall fl k n, HT fl (NEEDBITS_k k n).
Proof.
  intros fl k n. induction k as [|k IH]; cbn [NEEDBITS_k]; [apply HT_ret|].
  apply HT_bind; [apply HT_gr|]. intros bits. destruct (bits <? n); [|apply HT_ret].
  apply HT_bind; [apply HT_PULLBYTE|]. intros _. exact IH.
Qed.
Lemma HT_NEEDBITS : forall fl n, HT fl (NEEDBITS n).
Proof. intros fl n. apply HT_NEEDBITS_k. Qed.

Lemma HT_aux : forall fl iv f, HT fl (aux iv f).
Proof. intros fl iv f. unfold aux. destruct (iv_aux iv); [apply HT_us | apply HT_ret]. Qed.

Ltac ht_prim :=
  first [ assumption | apply HT_ret | (apply HT_areturn; unfold RCX; split; cbv; congruence) | apply HT_gs | apply HT_gr | apply HT_gc | apply HT_aget
        | apply HT_aux
        | apply HT_us | apply HT_uc | apply HT_crc_input | apply HT_NEEDBITS | apply HT_PULLBYTE
        | (apply HT_ur; let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; cbn;
           first [exact Hr | apply wrap32_range | exact (proj1 (wrap32_range _)) | lia]) ].
Ltac ht :=
  repeat first
    [ progress ht_prim
    | apply HT_bind; [| intros ?]
    | match goal with
      | |- HT _ (if ?b then _ else _) => let E := fresh "E" in destruct b eqn:E
      | |- HT _ (match ?x with _ => _ end) => destruct x
      end ].

(** scan_zero stops short of [have] only at a zero byte. *)
Lemma scan_zero_loop_full : forall k inp next have cl,
  0 <= fst cl < have -> have < 2 ^ 32 -> have - fst cl <= Z.of_nat k ->
  snd (loopZ (Z.of_nat k) (fun cl : Z * Z => let '(copy, _) := cl in
         let len := arr_get inp (next + copy) in
         let copy := copy + 1 in
         (negb (len =? 0) && (copy <? have), (copy, len))) cl) <> 0 ->
  fst (loopZ (Z.of_nat k) (fun cl : Z * Z => let '(copy, _) := cl in
         let len := arr_get inp (next + copy) in
         let copy := copy + 1 in
         (negb (len =? 0) && (copy <? have), (copy, len))) cl) = have.
Proof.
  induction k as [|k IH]; intros inp next have [copy len] Hc Hh Hk; cbn [fst snd] in Hc, Hk.
  - lia.
  - rewrite (loopZ_step (Z.of_nat (S k))) by lia. replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia.
    cbv beta iota zeta.
    destruct (negb (arr_get inp (next + copy) =? 0) && (copy + 1 <? have)) eqn:E.
    + apply andb_prop in E as [_ E]. apply Z.ltb_lt in E. apply IH; cbn; lia.
    + cbn [fst snd]. intros Hs. apply andb_false_iff in E. destruct E as [E|E].
      * exfalso. apply Hs. apply negb_false_iff in E. apply Z.eqb_eq in E. exact E.
      * apply Z.ltb_ge in E. lia.
Qed.

(* U twin (pc-inflate           , R-3): the U name_like sets have to have - copy with no wrap32, so the HR
   invariant needs copy <= have. *)
Lemma scan_zero_loop_le : forall k inp next have (cl : Z * Z), 0 <= fst cl < have ->
  0 <= fst (loopZ (Z.of_nat k) (fun cl : Z * Z => let '(copy, _) := cl in
         let len := arr_get inp (next + copy) in
         let copy := copy + 1 in
         (negb (len =? 0) && (copy <? have), (copy, len))) cl) <= have.
Proof.
  induction k as [|k IH]; intros inp next have [copy len] Hc; cbn [fst snd] in Hc.
  - rewrite loopZ_le0 by lia. cbn [fst]. lia.
  - rewrite (loopZ_step (Z.of_nat (S k))) by lia. replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia.
    cbv beta iota zeta.
    destruct (negb (arr_get inp (next + copy) =? 0) && (copy + 1 <? have)) eqn:E.
    + apply andb_prop in E as [_ E]. apply Z.ltb_lt in E. apply IH. cbn [fst]. lia.
    + cbn [fst]. lia.
Qed.

Lemma scan_zero_le : forall inp next have, 0 < have -> 0 <= fst (scan_zero inp next have) <= have.
Proof.
  intros inp next have Hh. unfold scan_zero.
  pose proof (scan_zero_loop_le (Z.to_nat have) inp next have (0, 0) ltac:(cbn [fst]; lia)) as H.
  rewrite Z2Nat.id in H by lia. exact H.
Qed.

Lemma scan_zero_loop_full0 : forall k inp next have cl,
  0 <= fst cl < have -> have - fst cl <= Z.of_nat k ->
  snd (loopZ (Z.of_nat k) (fun cl : Z * Z => let '(copy, _) := cl in
         let len := arr_get inp (next + copy) in
         let copy := copy + 1 in
         (negb (len =? 0) && (copy <? have), (copy, len))) cl) <> 0 ->
  fst (loopZ (Z.of_nat k) (fun cl : Z * Z => let '(copy, _) := cl in
         let len := arr_get inp (next + copy) in
         let copy := copy + 1 in
         (negb (len =? 0) && (copy <? have), (copy, len))) cl) = have.
Proof.
  induction k as [|k IH]; intros inp next have [copy len] Hc Hk; cbn [fst snd] in Hc, Hk.
  - lia.
  - rewrite (loopZ_step (Z.of_nat (S k))) by lia. replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia.
    cbv beta iota zeta.
    destruct (negb (arr_get inp (next + copy) =? 0) && (copy + 1 <? have)) eqn:E.
    + apply andb_prop in E as [_ E]. apply Z.ltb_lt in E. apply IH; cbn; lia.
    + cbn [fst snd]. intros Hs. apply andb_false_iff in E. destruct E as [E|E].
      * exfalso. apply Hs. apply negb_false_iff in E. apply Z.eqb_eq in E. exact E.
      * apply Z.ltb_ge in E. lia.
Qed.

Lemma scan_zero_full0 : forall inp next have, 0 < have ->
  snd (scan_zero inp next have) <> 0 -> fst (scan_zero inp next have) = have.
Proof.
  intros inp next have Hh Hs. unfold scan_zero in *.
  pose proof (scan_zero_loop_full0 (Z.to_nat have) inp next have (0, 0) ltac:(cbn; lia)) as H.
  rewrite Z2Nat.id in H by lia. apply H; [cbn; lia | exact Hs].
Qed.

Lemma scan_zero_full : forall inp next have, 0 < have < 2 ^ 32 ->
  snd (scan_zero inp next have) <> 0 -> fst (scan_zero inp next have) = have.
Proof.
  intros inp next have Hh Hs. unfold scan_zero in *.
  pose proof (scan_zero_loop_full (Z.to_nat have) inp next have (0, 0) ltac:(cbn; lia) ltac:(lia)) as H.
  rewrite Z2Nat.id in H by lia. apply H; [cbn; lia | exact Hs].
Qed.

Section Head.
Variable iv : ivariant.
Variable fl : Z.

Lemma HT_of_LOK : forall {A} (m : AM A), LOK fl m -> (forall w, HR w -> forall a w', m w = ARun a w' -> HR w') ->
  HT fl m.
Proof.
  intros A m H1 H2 w Hw. specialize (H1 w). destruct (m w) as [a w'|w'|rc w'] eqn:E; cbn in *; auto.
  exact (H2 w Hw a w' E).
Qed.

Lemma HT_name_guard : forall f (k : AM unit), HT fl k ->
  HT fl (abind (name_like f) (fun ok => if ok then k else aleave)).
Proof.
  intros f k Hk [s c r] Hw. unfold name_like.
  cbv beta iota zeta delta [abind gs gr aget aret aleave ur crc_input w_s w_c w_r wset_r wset_s].
  destruct (negb (Z.land (is_flags s) f =? 0)) eqn:F; cbv beta iota zeta.
  - destruct (ir_have r =? 0) eqn:H0; cbv beta iota zeta.
    + unfold hpost, LVW. left. cbn. apply Z.eqb_eq. exact H0.
    + destruct (scan_zero (ic_input c) (ir_next r) (ir_have r)) as [copy len] eqn:S.
      assert (Hcopy : len <> 0 -> copy = ir_have r).
      { intros Hn. apply Z.eqb_neq in H0. pose proof (scan_zero_full0 (ic_input c) (ir_next r) (ir_have r)) as Q.
        rewrite S in Q. cbn [fst snd] in Q. apply Q; [unfold HR in Hw; cbn [w_r] in Hw; lia | exact Hn]. }
      assert (Hcb : 0 <= copy <= ir_have r).
      { apply Z.eqb_neq in H0. pose proof (scan_zero_le (ic_input c) (ir_next r) (ir_have r)) as Q.
        rewrite S in Q. cbn [fst] in Q. apply Q. unfold HR in Hw; cbn [w_r] in Hw; lia. }
      unfold HR in Hw; cbn [w_r] in Hw.
      destruct (hcrc_on s); cbv beta iota zeta;
        (destruct (negb (len =? 0)) eqn:L; cbv beta iota zeta;
         [ unfold hpost, LVW; left; cbn; apply negb_true_iff in L; apply Z.eqb_neq in L; rewrite (Hcopy L);
           rewrite Z.sub_diag; reflexivity
         | apply Hk; unfold HR; cbn; first [apply wrap32_range | lia] ]).
  - exact (Hk _ Hw).
Qed.

Lemma HT_HCRC : HT fl arm_HCRC.
Proof. unfold arm_HCRC. lok_unf. ht. Qed.
Lemma HT_COMMENT : HT fl arm_COMMENT.
Proof. pose proof HT_HCRC. unfold arm_COMMENT. apply HT_name_guard. lok_unf. ht. Qed.
Lemma HT_NAME : HT fl arm_NAME.
Proof. pose proof HT_COMMENT. unfold arm_NAME. apply HT_name_guard. lok_unf. ht. Qed.

Lemma HT_EXTRA : HT fl arm_EXTRA.
Proof.
  assert (Hk : HT fl (us (fun s => iset_length s 0) ;; set_mode NAME ;; arm_NAME)%am).
  { pose proof HT_NAME. lok_unf. ht. }
  intros [s c r] Hw. unfold arm_EXTRA.
  cbv beta iota zeta delta [abind gs gr aret aleave ur us crc_input w_s w_c w_r wset_r wset_s].
  destruct (negb (Z.land (is_flags s) 1024 =? 0)) eqn:F; cbv beta iota zeta; [| exact (Hk _ Hw)].
  destruct (ir_have r <? is_length s) eqn:HL; cbv beta iota zeta.
  - destruct (negb (ir_have r =? 0)) eqn:C; cbv beta iota zeta.
    + destruct (hcrc_on s); cbv beta iota zeta; cbn [is_length iset_length iset_check ir_have irset_next irset_have];
        (destruct (negb (wrap32 (is_length s - ir_have r) =? 0)) eqn:L; cbv beta iota zeta;
         [ unfold hpost, LVW; left; cbn; rewrite Z.sub_diag; reflexivity
         | apply Hk; unfold HR; cbn; first [apply wrap32_range | lia] ]).
    + destruct (negb (is_length s =? 0)) eqn:L; cbv beta iota zeta.
      * unfold hpost, LVW; left. apply negb_false_iff in C. apply Z.eqb_eq in C. exact C.
      * exact (Hk _ Hw).
  - destruct (negb (is_length s =? 0)) eqn:C; cbv beta iota zeta.
    + destruct (hcrc_on s); cbv beta iota zeta; cbn [is_length iset_length iset_check ir_have irset_next irset_have];
        (rewrite Z.sub_diag; change (wrap32 0) with 0; cbv beta iota zeta;
         apply Hk; unfold HR; cbn; first [apply wrap32_range | lia]).
    + cbv beta iota zeta. rewrite C. cbv beta iota zeta. exact (Hk _ Hw).
Qed.

Lemma HT_EXLEN : HT fl arm_EXLEN.
Proof. pose proof HT_EXTRA. unfold arm_EXLEN. lok_unf. ht. Qed.
Lemma HT_OS : HT fl arm_OS.
Proof. pose proof HT_EXLEN. unfold arm_OS. lok_unf. ht. Qed.
Lemma HT_TIME : HT fl arm_TIME.
Proof. pose proof HT_OS. unfold arm_TIME. lok_unf. ht. Qed.
Lemma HT_FLAGS : HT fl arm_FLAGS.
Proof. pose proof HT_TIME. unfold arm_FLAGS. lok_unf. ht. Qed.
Lemma HT_HEAD : HT fl (arm_HEAD iv).
Proof. unfold arm_HEAD. lok_unf. ht. Qed.

End Head.

(** ** One dispatch step: a leave satisfies [LVW], given the input count in range *)

Lemma HT_lpost : forall {A} fl (m : AM A), HT fl m -> forall w, HR w -> lpost fl (m w).
Proof.
  intros A fl m H w Hw. specialize (H w Hw). destruct (m w); cbn in *; auto.
Qed.

Theorem dispatch_lvw : forall iv fl w, HR w -> lpost fl (dispatch iv fl w).
Proof.
  intros iv fl w Hw. unfold dispatch. unfold abind at 1, gs at 1. cbv beta iota.
  repeat match goal with |- lpost _ ((if ?b then _ else _) _) => destruct b end.
  all: match goal with
       | |- context [arm_HEAD] => eapply HT_lpost; [apply HT_HEAD | exact Hw]
       | |- context [arm_FLAGS] => eapply HT_lpost; [apply HT_FLAGS | exact Hw]
       | |- context [arm_TIME] => eapply HT_lpost; [apply HT_TIME | exact Hw]
       | |- context [arm_OS] => eapply HT_lpost; [apply HT_OS | exact Hw]
       | |- context [arm_EXLEN] => eapply HT_lpost; [apply HT_EXLEN | exact Hw]
       | |- context [arm_EXTRA] => eapply HT_lpost; [apply HT_EXTRA | exact Hw]
       | |- context [arm_NAME] => eapply HT_lpost; [apply HT_NAME | exact Hw]
       | |- context [arm_COMMENT] => eapply HT_lpost; [apply HT_COMMENT | exact Hw]
       | |- context [arm_HCRC] => apply LOK_HCRC
       | |- context [arm_DICTID] => apply LOK_DICTID
       | |- context [arm_DICT] => apply LOK_DICT
       | |- context [arm_TYPEDO] => apply LOK_TYPEDO
       | |- context [arm_TYPE] => apply LOK_TYPE
       | |- context [arm_STORED] => apply LOK_STORED
       | |- context [arm_COPY_] => apply LOK_COPY_
       | |- context [arm_COPY] => apply LOK_COPY
       | |- context [arm_TABLE] => apply LOK_TABLE
       | |- context [arm_LENLENS] => apply LOK_LENLENS
       | |- context [arm_CODELENS] => apply LOK_CODELENS
       | |- context [arm_LEN_] => apply LOK_LEN_
       | |- context [arm_LEN] => apply LOK_LEN
       | |- context [arm_LENEXT] => apply LOK_LENEXT
       | |- context [arm_DIST] => apply LOK_DIST
       | |- context [arm_DISTEXT] => apply LOK_DISTEXT
       | |- context [arm_MATCH] => apply LOK_MATCH
       | |- context [arm_LIT] => apply LOK_LIT
       | |- context [arm_CHECK] => apply LOK_CHECK
       | |- context [arm_LENGTH] => apply LOK_LENGTH
       | |- context [arm_DONE] => apply LOK_DONE
       | |- context [arm_BAD] => apply LOK_BAD
       | |- context [arm_MEM] => apply LOK_MEM
       | |- context [arm_SYNC] => apply LOK_SYNC
       end.
Qed.
