(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.Z5Dead2 — the dead-field lockstep with the mode tracked: the rules and the tactic (pc-inflate,           ;
      Z1's 5b)

    [dead m]: the fields among length / offset / extra that may differ at a state in mode [m]:
    - LIT, DIST, COPY_, COPY read length ([mL]: offset, extra dead); LENEXT reads extra and length ([mLE]); MATCH
      reads offset and length ([mLO]); DISTEXT reads all three ([mNONE]);
    - the header modes (HEAD .. DICT) and any other value keep all three ([mNONE]);
    - TYPE .. CODELENS, LEN_, LEN, CHECK, LENGTH, DONE, BAD, MEM, SYNC read none before writing ([mALL]).
    [DDm]: two states related at their mode's mask.  [EQDm X d]: related at mask [d], in mode [X].

    The tactic [lk] walks a program: it pushes binds into their branches (so the mode is always known exactly), reads
    the state by conversion ([LK_gsk_m]), picks the finest mask after a state write ([lk_us]), calls the proved arms
    through [lkcalls] and checks each exit against the exit relation ([rx_ok]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Dead.
Import ListNotations.
Local Open Scope Z_scope.

Definition mALL : dmask := mkD true true true.
Definition mNONE : dmask := mkD false false false.
Definition mL : dmask := mkD false true true.
Definition mLE : dmask := mkD false true false.
Definition mLO : dmask := mkD false false true.

Definition dead (m : Z) : dmask :=
  if (m =? LIT) || (m =? DIST) || (m =? COPY_) || (m =? COPY) then mL
  else if m =? LENEXT then mLE
  else if m =? MATCH then mLO
  else if (m =? TYPE) || (m =? TYPEDO) || (m =? STORED) || (m =? TABLE) || (m =? LENLENS) || (m =? CODELENS)
          || (m =? LEN_) || (m =? LEN) || (m =? CHECK) || (m =? LENGTH) || (m =? DONE) || (m =? BAD)
          || (m =? MEM) || (m =? SYNC) then mALL
  else mNONE.

Definition DDm (w1 w2 : iw) : Prop := EQD (dead (is_mode (w_s w1))) w1 w2.

Definition EQDm (X : Z) (d : dmask) (w1 w2 : iw) : Prop := EQD d w1 w2 /\ is_mode (w_s w1) = X.

Lemma dsD_idem : forall d s, dsD d s = dsD d (dsD d s).
Proof. intros d s. masks d; reflexivity. Qed.

Lemma EQD_mode : forall d w1 w2, EQD d w1 w2 -> is_mode (w_s w1) = is_mode (w_s w2).
Proof. intros d w1 w2 (_ & _ & E3). apply (f_equal is_mode) in E3. masks d; exact E3. Qed.

(** The view of a state that [EQD d] keeps. *)
Definition ew (d : dmask) (w : iw) : iw := mkW (dsD d (w_s w)) (dcl (w_c w)) (w_r w).

Lemma ew_eq : forall d w1 w2, EQD d w1 w2 -> ew d w1 = ew d w2.
Proof. intros d w1 w2 (E1 & E2 & E3). unfold ew. rewrite E1, E2, E3. reflexivity. Qed.

(** ** Programs that leave the state alone *)

Definition SKEEP {A} (m : AM A) : Prop := forall w,
  match m w with ARun _ w' => w_s w' = w_s w | ALeave w' => w_s w' = w_s w | ARet _ w' => w_s w' = w_s w end.

Lemma SKEEP_bind : forall {A B} (m : AM A) (f : A -> AM B), SKEEP m -> (forall x, SKEEP (f x)) -> SKEEP (abind m f).
Proof.
  intros A B m f Hm Hf w. rewrite abind_run. specialize (Hm w).
  destruct (m w) as [x w1 | w1 | c w1]; cbn in Hm |- *; [| exact Hm | exact Hm].
  specialize (Hf x w1). destruct (f x w1); cbn in Hf |- *; congruence.
Qed.
Lemma SKEEP_ret : forall {A} (a : A), SKEEP (aret a). Proof. intros A a w. exact eq_refl. Qed.
Lemma SKEEP_gr : forall {A} (f : iregs -> A), SKEEP (gr f). Proof. intros A f w. exact eq_refl. Qed.
Lemma SKEEP_gs : forall {A} (f : inflate_state -> A), SKEEP (gs f). Proof. intros A f w. exact eq_refl. Qed.
Lemma SKEEP_if : forall {A} (b : bool) (m1 m2 : AM A), SKEEP m1 -> SKEEP m2 -> SKEEP (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.

Lemma SKEEP_PULLBYTE : SKEEP PULLBYTE.
Proof. intros w. unfold PULLBYTE. cbv beta zeta. destruct (ir_have (w_r w) =? 0); exact eq_refl. Qed.

Lemma SKEEP_NEEDBITS_k : forall k n, SKEEP (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply SKEEP_ret|].
  apply SKEEP_bind; [apply SKEEP_gr | intros b]. apply SKEEP_if; [| apply SKEEP_ret].
  apply SKEEP_bind; [apply SKEEP_PULLBYTE | intros []; apply IH].
Qed.

Lemma SKEEP_DECODE_k : forall k p index need, SKEEP (DECODE_k k p index need).
Proof.
  induction k as [|k IH]; intros p index need; cbn [DECODE_k]; unfold HOLD.
  - apply SKEEP_bind; [apply SKEEP_gr | intros h; apply SKEEP_gs].
  - apply SKEEP_bind; [apply SKEEP_gr | intros h]. apply SKEEP_bind; [apply SKEEP_gr | intros b].
    apply SKEEP_bind; [apply SKEEP_gs | intros here]. apply SKEEP_if; [apply SKEEP_ret|].
    apply SKEEP_bind; [apply SKEEP_PULLBYTE | intros []; apply IH].
Qed.

Lemma LK_lift : forall {A} X d (m : AM A), LK (EQD d) (EQD d) (EQD d) m -> SKEEP m ->
  LK (EQDm X d) (EQDm X d) (EQDm X d) m.
Proof.
  intros A X d m Hm Hk w1 w2 (E & M). specialize (Hm w1 w2 E). specialize (Hk w1).
  destruct (m w1) as [x1 a1 | a1 | c1 a1]; destruct (m w2) as [x2 a2 | a2 | c2 a2]; cbn in Hm, Hk |- *;
    try contradiction.
  - destruct Hm as (<- & Hm). split; [reflexivity|]. split; [exact Hm | rewrite Hk; exact M].
  - split; [exact Hm | rewrite Hk; exact M].
  - destruct Hm as (<- & Hm). split; [reflexivity|]. split; [exact Hm | rewrite Hk; exact M].
Qed.

(** ** Pointwise rewriting of programs *)

Lemma LK_ext : forall {A} (R Rr Rx : iw -> iw -> Prop) (m m' : AM A), (forall w, m w = m' w) ->
  LK R Rr Rx m' -> LK R Rr Rx m.
Proof. intros A R Rr Rx m m' H Hm w1 w2 E. rewrite !H. exact (Hm w1 w2 E). Qed.

Lemma abind_assoc_run : forall {A B C} (m : AM A) (f : A -> AM B) (k : B -> AM C) w,
  abind (abind m f) k w = abind m (fun x => abind (f x) k) w.
Proof. intros A B C m f k w. rewrite !abind_run. destruct (m w); reflexivity. Qed.

Lemma LK_assoc : forall {A B C} (R Rr Rx : iw -> iw -> Prop) (m : AM A) (f : A -> AM B) (k : B -> AM C),
  LK R Rr Rx (abind m (fun x => abind (f x) k)) -> LK R Rr Rx (abind (abind m f) k).
Proof. intros A B C R Rr Rx m f k H. exact (LK_ext R Rr Rx _ _ (abind_assoc_run m f k) H). Qed.

Lemma LK_bind_ret : forall {A B} (R Rr Rx : iw -> iw -> Prop) (a : A) (k : A -> AM B),
  LK R Rr Rx (k a) -> LK R Rr Rx (abind (aret a) k).
Proof. intros A B R Rr Rx a k H. exact (LK_ext R Rr Rx _ (k a) (fun w => eq_refl) H). Qed.

Lemma LK_bind_leave : forall {A B} (R Rr Rx : iw -> iw -> Prop) (k : A -> AM B),
  LK R Rr Rx (@aleave B) -> LK R Rr Rx (abind (@aleave A) k).
Proof. intros A B R Rr Rx k H. exact (LK_ext R Rr Rx _ (@aleave B) (fun w => eq_refl) H). Qed.

Lemma LK_bind_return : forall {A B} (R Rr Rx : iw -> iw -> Prop) rc (k : A -> AM B),
  LK R Rr Rx (@areturn B rc) -> LK R Rr Rx (abind (@areturn A rc) k).
Proof. intros A B R Rr Rx rc k H. exact (LK_ext R Rr Rx _ (@areturn B rc) (fun w => eq_refl) H). Qed.

Lemma LK_tail : forall {A} (R Rr Rx : iw -> iw -> Prop) (m : AM A), LK R Rr Rx (abind m aret) -> LK R Rr Rx m.
Proof.
  intros A R Rr Rx m H. apply (LK_ext R Rr Rx m (abind m aret)); [| exact H].
  intros w. rewrite abind_run. destruct (m w); reflexivity.
Qed.

Definition ROR (R1 R2 : iw -> iw -> Prop) (w1 w2 : iw) : Prop := R1 w1 w2 \/ R2 w1 w2.

Lemma LK_or : forall {A} (R1 R2 Rr Rx : iw -> iw -> Prop) (m : AM A), LK R1 Rr Rx m -> LK R2 Rr Rx m ->
  LK (ROR R1 R2) Rr Rx m.
Proof. intros A R1 R2 Rr Rx m H1 H2 w1 w2 [E|E]; [exact (H1 w1 w2 E) | exact (H2 w1 w2 E)]. Qed.

(** ** The mode-tracked rules *)

Lemma EQDm_DD : forall X d w1 w2, (forall s, dsD (dead X) s = dsD (dead X) (dsD d s)) -> EQDm X d w1 w2 -> DDm w1 w2.
Proof. intros X d w1 w2 H (E & M). unfold DDm. rewrite M. exact (EQD_weak d (dead X) w1 w2 H E). Qed.

Lemma EQDm_w : forall X d d' w1 w2, (forall s, dsD d' s = dsD d' (dsD d s)) -> EQDm X d w1 w2 -> EQDm X d' w1 w2.
Proof. intros X d d' w1 w2 H (E & M). split; [exact (EQD_weak d d' w1 w2 H E) | exact M]. Qed.

Lemma DD_branch : forall X w1 w2, DDm w1 w2 -> is_mode (w_s w1) = X -> EQDm X (dead X) w1 w2.
Proof. intros X w1 w2 E M. unfold DDm in E. rewrite M in E. split; [exact E | exact M]. Qed.

Lemma LK_mweak : forall {A} X d d0 (Rr Rx : iw -> iw -> Prop) (m : AM A), LK (EQDm X d0) Rr Rx m ->
  (forall s, dsD d0 s = dsD d0 (dsD d s)) -> LK (EQDm X d) Rr Rx m.
Proof.
  intros A X d d0 Rr Rx m Hm H. refine (LK_weak _ _ _ _ _ _ m _ (fun _ _ E => E) (fun _ _ E => E) Hm).
  intros w1 w2 E. exact (EQDm_w X d d0 w1 w2 H E).
Qed.

Lemma LK_xw : forall {A} X d (Rr Rx : iw -> iw -> Prop) (m : AM A), (forall w1 w2, EQDm X d w1 w2 -> Rx w1 w2) ->
  LK (EQDm X d) Rr (EQDm X d) m -> LK (EQDm X d) Rr Rx m.
Proof.
  intros A X d Rr Rx m H Hm. exact (LK_weak _ _ _ _ _ _ m (fun _ _ E => E) (fun _ _ E => E) H Hm).
Qed.

Lemma LK_gsk_m : forall {A B} X d (Rr Rx : iw -> iw -> Prop) (f : inflate_state -> A) (k : A -> AM B),
  (forall s, k (f s) = k (f (dsD d s))) ->
  (forall x, LK (EQDm X d) Rr Rx (k x)) -> LK (EQDm X d) Rr Rx (abind (gs f) k).
Proof.
  intros A B X d Rr Rx f k Hk H w1 w2 (E & M). rewrite !abind_run. cbn [gs].
  pose proof E as (E1 & E2 & E3).
  assert (Ek : k (f (w_s w1)) = k (f (w_s w2))) by (rewrite (Hk (w_s w1)), (Hk (w_s w2)), E3; reflexivity).
  rewrite Ek. exact (H (f (w_s w2)) w1 w2 (conj E M)).
Qed.

Lemma LK_aget_m : forall {B} X d (Rr Rx : iw -> iw -> Prop) (k : iw -> AM B), (forall w, k w = k (ew d w)) ->
  (forall x, LK (EQDm X d) Rr Rx (k x)) -> LK (EQDm X d) Rr Rx (abind aget k).
Proof.
  intros B X d Rr Rx k Hk H w1 w2 (E & M). rewrite !abind_run. cbn [aget].
  rewrite (Hk w1), (Hk w2), (ew_eq d w1 w2 E). exact (H (ew d w2) w1 w2 (conj E M)).
Qed.

Lemma LK_agets_m : forall {A} X d Rx (f : iw -> A), (forall w, f w = f (ew d w)) ->
  LK (EQDm X d) (EQDm X d) Rx (fun w => ARun (f w) w).
Proof.
  intros A X d Rx f Hf w1 w2 (E & M). cbn. split; [| split; [exact E | exact M]].
  rewrite (Hf w1), (Hf w2), (ew_eq d w1 w2 E). reflexivity.
Qed.

Lemma LK_us_m : forall X d d' Rx f, (forall s, dsD d' (f s) = dsD d' (f (dsD d s))) ->
  (forall s, is_mode (f s) = is_mode s) -> LK (EQDm X d) (EQDm X d') Rx (us f).
Proof.
  intros X d d' Rx f Hf Hm w1 w2 (E & M). pose proof (LK_us' d d' Rx f Hf w1 w2 E) as H. cbn in H |- *.
  destruct H as (_ & H). split; [reflexivity|]. split; [exact H|]. exact (eq_trans (Hm _) M).
Qed.

Lemma LK_uc_m : forall X d Rx f, (forall c, dcl (f c) = dcl (f (dcl c))) -> LK (EQDm X d) (EQDm X d) Rx (uc f).
Proof.
  intros X d Rx f Hf w1 w2 (E & M). pose proof (LK_uc' d Rx f Hf w1 w2 E) as H. cbn in H |- *.
  destruct H as (_ & H). split; [reflexivity|]. split; [exact H | exact M].
Qed.

Lemma LK_ur_m : forall X d Rx f, LK (EQDm X d) (EQDm X d) Rx (ur f).
Proof.
  intros X d Rx f w1 w2 (E & M). cbn. split; [reflexivity|]. split; [exact (EQD_ur d f w1 w2 E) | exact M].
Qed.

Lemma LK_gr_m : forall {A} X d Rx (f : iregs -> A), LK (EQDm X d) (EQDm X d) Rx (gr f).
Proof.
  intros A X d Rx f w1 w2 (E & M). cbn. split; [rewrite (EQD_regs _ _ _ E); reflexivity | split; [exact E | exact M]].
Qed.

Lemma LK_amodify_m : forall X d Rx f, (forall w1 w2, EQD d w1 w2 -> EQD d (f w1) (f w2)) ->
  (forall w, is_mode (w_s (f w)) = is_mode (w_s w)) -> LK (EQDm X d) (EQDm X d) Rx (amodify f).
Proof.
  intros X d Rx f Hf Hm w1 w2 (E & M). cbn. split; [reflexivity|].
  split; [exact (Hf w1 w2 E) | exact (eq_trans (Hm _) M)].
Qed.

Lemma LK_set_mode_m : forall X Y d Rx, LK (EQDm X d) (EQDm Y d) Rx (set_mode Y).
Proof.
  intros X Y d Rx w1 w2 (E & M). pose proof (LK_set_mode d Rx Y w1 w2 E) as H. cbn in H |- *.
  destruct H as (_ & H). split; [reflexivity|]. split; [exact H | reflexivity].
Qed.

Lemma LK_set_msg_m : forall X d Rx m, LK (EQDm X d) (EQDm X d) Rx (set_msg m).
Proof. intros. apply LK_uc_m. intros c. reflexivity. Qed.

Lemma LK_go_bad_m : forall X d Rx m, LK (EQDm X d) (EQDm BAD d) Rx (go_bad m).
Proof.
  intros X d Rx m w1 w2 (E & M). pose proof (LK_go_bad d Rx m w1 w2 E) as H. cbn in H |- *.
  destruct H as (_ & H). split; [reflexivity|]. split; [exact H | reflexivity].
Qed.

Lemma LK_PULLBYTE_m : forall X d, LK (EQDm X d) (EQDm X d) (EQDm X d) PULLBYTE.
Proof. intros. apply LK_lift; [apply LK_PULLBYTE | apply SKEEP_PULLBYTE]. Qed.
Lemma LK_NEEDBITS_m : forall X d n, LK (EQDm X d) (EQDm X d) (EQDm X d) (NEEDBITS n).
Proof. intros. apply LK_lift; [apply LK_NEEDBITS | apply SKEEP_NEEDBITS_k]. Qed.
Lemma LK_DECODE1_m : forall X d p n, LK (EQDm X d) (EQDm X d) (EQDm X d) (DECODE1 p n).
Proof. intros. apply LK_lift; [apply LK_DECODE1 | apply SKEEP_DECODE_k]. Qed.
Lemma LK_DECODE2_m : forall X d p l, LK (EQDm X d) (EQDm X d) (EQDm X d) (DECODE2 p l).
Proof. intros. apply LK_lift; [apply LK_DECODE2 | apply SKEEP_DECODE_k]. Qed.

(** The raw programs of the arms *)
Lemma LK_crc_input_m : forall X d Rx copy, LK (EQDm X d) (EQDm X d) Rx (crc_input copy).
Proof.
  intros X d Rx copy.
  apply (LK_ext _ _ _ _ (abind (fun w => ARun (arr_slice (ic_input (w_c w)) (ir_next (w_r w)) copy) w)
                         (fun bytes => us (fun s => iset_check s (icrc32_upd (is_check s) bytes))))).
  { intros w. reflexivity. }
  eapply LK_bind; [apply LK_agets_m; intros w; reflexivity | intros bytes].
  apply LK_us_m; [masks d; intros s; reflexivity | intros s; reflexivity].
Qed.

Lemma LK_mcopy_m : forall X d Rx (from : fromptr) (copy : Z),
  LK (EQDm X d) (EQDm X d) Rx
    (fun w => let '(ob, put, _, _) :=
                match_copy (is_window (w_s w)) (ic_outbuf (w_c w), ir_put (w_r w), from, copy) in
              ARun tt (wset_r (wset_c w (icset_outbuf (w_c w) ob)) (irset_put (w_r w) put))).
Proof.
  intros X d Rx from copy.
  apply (LK_ext _ _ _ _ (abind (fun w => ARun (match_copy (is_window (w_s w))
                                                 (ic_outbuf (w_c w), ir_put (w_r w), from, copy)) w)
                         (fun st => let '(ob, put, _, _) := st in
                                    abind (uc (fun c => icset_outbuf c ob)) (fun _ => ur (fun r => irset_put r put))))).
  { intros w. rewrite abind_run. cbv beta iota. destruct (match_copy _ _) as [[[ob put] f] c]. reflexivity. }
  eapply LK_bind; [apply LK_agets_m; masks d; intros w; reflexivity | intros [[[ob put] f] c]].
  eapply LK_bind; [apply LK_uc_m; intros c0; reflexivity | intros []]. apply LK_ur_m.
Qed.

(** A state write that destructs a triple (lens_repeat): the triple's parts as projections, so that conversion sees
    the fields. *)
Lemma us_triple : forall {A B C} (T : inflate_state -> A * B * C) (G : inflate_state -> A -> B -> inflate_state) w,
  us (fun s => let '(a, b, _) := T s in G s a b) w = us (fun s => G s (fst (fst (T s))) (snd (fst (T s)))) w.
Proof. intros A B C T G w. unfold us. cbv beta. destruct (T (w_s w)) as [[a b] c]. reflexivity. Qed.

Lemma LK_us3_m : forall {A B C} X d d' Rx (T : inflate_state -> A * B * C) (G : inflate_state -> A -> B -> inflate_state),
  (forall s, dsD d' (G s (fst (fst (T s))) (snd (fst (T s))))
             = dsD d' (G (dsD d s) (fst (fst (T (dsD d s)))) (snd (fst (T (dsD d s)))))) ->
  (forall s, is_mode (G s (fst (fst (T s))) (snd (fst (T s)))) = is_mode s) ->
  LK (EQDm X d) (EQDm X d') Rx (us (fun s => let '(a, b, _) := T s in G s a b)).
Proof.
  intros A B C X d d' Rx T G H1 H2. apply (LK_ext _ _ _ _ _ (us_triple T G)).
  apply LK_us_m; [exact H1 | exact H2].
Qed.

(** The check updates with an abstract update, so that conversion never unfolds the CRC (a conversion check on CRC2's
    text ran past 60 s: the unifier unfolds icrc32_upd when a first-order attempt fails). *)
Lemma LK_us_check : forall X d Rx (g : Z -> Z), LK (EQDm X d) (EQDm X d) Rx (us (fun s => iset_check s (g (is_check s)))).
Proof. intros X d Rx g. apply LK_us_m; [masks d; intros s; reflexivity | intros s; reflexivity]. Qed.

Lemma LK_CRC2_m : forall X d Rx word, LK (EQDm X d) (EQDm X d) Rx (CRC2 word).
Proof.
  intros X d Rx word. unfold CRC2.
  exact (LK_us_check X d Rx (fun c => icrc32_upd c [wrap8 word; wrap8 (Z.shiftr word 8)])).
Qed.

Lemma LK_CRC4_m : forall X d Rx word, LK (EQDm X d) (EQDm X d) Rx (CRC4 word).
Proof.
  intros X d Rx word. unfold CRC4.
  exact (LK_us_check X d Rx (fun c => icrc32_upd c
           [wrap8 word; wrap8 (Z.shiftr word 8); wrap8 (Z.shiftr word 16); wrap8 (Z.shiftr word 24)])).
Qed.

(** ** The tactic *)

Create HintDb lkcalls discriminated.
Create HintDb lkprims discriminated.

(** An exit or a hand-over: [EQDm X d] into the target relation. *)
Ltac rx_ok :=
  let w1 := fresh "w1" in let w2 := fresh "w2" in let E := fresh "E" in
  intros w1 w2 E;
  first [ exact E
        | (refine (EQDm_DD _ _ w1 w2 _ E); intros ?s; reflexivity)
        | (left; refine (EQDm_w _ _ _ w1 w2 _ E); intros ?s; reflexivity)
        | (right; refine (EQDm_w _ _ _ w1 w2 _ E); intros ?s; reflexivity) ].

(** A state write: the finest mask that conversion accepts. *)
Ltac lk_us31 D := apply (LK_us3_m _ _ D); [intros ?s; reflexivity | intros ?s; reflexivity].
Ltac lk_us3 :=
  first [ lk_us31 (mkD false false false) | lk_us31 (mkD true false false) | lk_us31 (mkD false true false)
        | lk_us31 (mkD false false true) | lk_us31 (mkD true true false) | lk_us31 (mkD true false true)
        | lk_us31 (mkD false true true) | lk_us31 (mkD true true true) ].
Ltac lk_us1 D := apply (LK_us_m _ _ D); [intros ?s; reflexivity | intros ?s; reflexivity].
Ltac lk_us :=
  first [ lk_us1 (mkD false false false) | lk_us1 (mkD true false false) | lk_us1 (mkD false true false)
        | lk_us1 (mkD false false true) | lk_us1 (mkD true true false) | lk_us1 (mkD true false true)
        | lk_us1 (mkD false true true) | lk_us1 (mkD true true true) | lk_us3 ].

Ltac lk_prim :=
  lazymatch goal with
  | |- LK _ _ _ (gr _) => apply LK_gr_m
  | |- LK _ _ _ (ur _) => apply LK_ur_m
  | |- LK _ _ _ (uc _) => apply LK_uc_m; intros ?c; reflexivity
  | |- LK _ _ _ (set_mode _) => apply LK_set_mode_m
  | |- LK _ _ _ (go_bad _) => apply LK_go_bad_m
  | |- LK _ _ _ (set_msg _) => apply LK_set_msg_m
  | |- LK _ _ _ (us _) => lk_us
  | |- LK _ _ _ (amodify _) => apply LK_amodify_m; [intros ?w1 ?w2 ?E; exact E | intros ?w; reflexivity]
  | |- LK _ _ _ (NEEDBITS _) => apply LK_xw; [rx_ok | apply LK_NEEDBITS_m]
  | |- LK _ _ _ (DECODE1 _ _) => apply LK_xw; [rx_ok | apply LK_DECODE1_m]
  | |- LK _ _ _ (DECODE2 _ _) => apply LK_xw; [rx_ok | apply LK_DECODE2_m]
  | |- LK _ _ _ PULLBYTE => apply LK_xw; [rx_ok | apply LK_PULLBYTE_m]
  | |- LK _ _ _ (crc_input _) => apply LK_crc_input_m
  | |- LK _ _ _ (CRC2 _) => apply LK_CRC2_m
  | |- LK _ _ _ (CRC4 _) => apply LK_CRC4_m
  | |- LK _ _ _ (fun w => ARun _ w) => apply LK_agets_m; intros ?w; reflexivity
  | |- LK _ _ _ (fun w => match _ with _ => _ end) => apply LK_mcopy_m
  | |- _ => solve [eauto with lkprims]
  end.

Ltac lk_call := eapply LK_mweak; [solve [eauto with lkcalls] | intros ?s; reflexivity].

Ltac lk_step :=
  lazymatch goal with
  | |- LK _ _ _ (abind (match ?t with _ => _ end) _) => destruct t; cbv beta iota zeta
  | |- LK _ _ _ (abind (set_mode (match ?t with _ => _ end)) _) => destruct t; cbv beta iota zeta
  | |- LK _ _ _ (match ?t with _ => _ end) => destruct t; cbv beta iota zeta
  | |- LK (ROR _ _) _ _ _ => first [ assumption | apply LK_or ]
  | |- LK _ _ _ (abind (abind _ _) _) => apply LK_assoc; cbv beta iota zeta
  | |- LK _ _ _ (abind (aret _) _) => apply LK_bind_ret; cbv beta iota zeta
  | |- LK _ _ _ (abind aleave _) => apply LK_bind_leave
  | |- LK _ _ _ (abind (areturn _) _) => apply LK_bind_return
  | |- LK _ _ _ (abind (gs _) _) => apply LK_gsk_m; [intros ?s; reflexivity | intros ?x; cbv beta iota zeta]
  | |- LK _ _ _ (abind aget _) => apply LK_aget_m; [intros ?w; reflexivity | intros ?x; cbv beta iota zeta]
  | |- LK _ _ _ (abind _ _) => eapply LK_bind; [lk_prim | intros ?x; cbv beta iota zeta]
  | |- LK _ _ _ (aret _) => apply LK_ret; rx_ok
  | |- LK _ _ _ aleave => apply LK_leave; rx_ok
  | |- LK _ _ _ (areturn _) => apply LK_return; rx_ok
  | |- _ => first [ assumption | lk_call | apply LK_tail ]
  end.

Ltac lk := repeat lk_step.

(** Unfold the arms' helpers, and the variant's flags. *)
Ltac lk_unf :=
  cbv beta iota zeta delta [set_lens lens_repeat set_adler_check BITS HOLD DROPBITS INITBITS BYTEBITS
                             aux set_back add_back];
  try change (iv_fast ivar_slow) with false; try change (iv_aux ivar_slow) with true;
  try change (iv_flush_exits ivar_slow) with true; try change (iv_16 ivar_slow) with false;
  cbn [andb].
