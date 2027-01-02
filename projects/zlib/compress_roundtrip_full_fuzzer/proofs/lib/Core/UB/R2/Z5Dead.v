(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.Z5Dead — two slow runs that differ only in dead fields stay in lockstep (pc-inflate,           ; Z1's 5b)

    The framework.  [EQD d w1 w2]: the registers agree, the call agrees outside its four counters and its message,
    and the state agrees outside its saved hold / bits, back / was, and the fields of [d] among length / offset /
    extra.  [LK R Rr Rx m]: from R-related states, [m] answers alike, with Rr between run states and Rx between
    leave / return states.  The gs rule [LK_gsk] reads the whole state: its continuation must not tell the two
    states apart, which is checked by conversion (a read of an erased field does not convert). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
Local Open Scope Z_scope.

Record dmask : Type := mkD { d_len : bool; d_off : bool; d_ext : bool }.

Definition dsD (d : dmask) (s : inflate_state) : inflate_state :=
  let s := iset_was (iset_back (iset_bits (iset_hold s 0) 0) 0) 0 in
  let s := if d_len d then iset_length s 0 else s in
  let s := if d_off d then iset_offset s 0 else s in
  if d_ext d then iset_extra s 0 else s.

Definition dcl (c : icall) : icall :=
  icset_msg (icset_avail_out (icset_next_out (icset_avail_in (icset_next_in c 0) 0) 0) 0) 0.

Definition EQD (d : dmask) (w1 w2 : iw) : Prop :=
  w_r w1 = w_r w2 /\ dcl (w_c w1) = dcl (w_c w2) /\ dsD d (w_s w1) = dsD d (w_s w2).

Definition RR {A} (Rr Rx : iw -> iw -> Prop) (r1 r2 : ares A) : Prop :=
  match r1, r2 with
  | ARun x1 a1, ARun x2 a2 => x1 = x2 /\ Rr a1 a2
  | ALeave a1, ALeave a2 => Rx a1 a2
  | ARet c1 a1, ARet c2 a2 => c1 = c2 /\ Rx a1 a2
  | _, _ => False
  end.

Definition LK {A} (R Rr Rx : iw -> iw -> Prop) (m : AM A) : Prop := forall w1 w2, R w1 w2 -> RR Rr Rx (m w1) (m w2).

(** ** Generic rules *)

Lemma LK_bind : forall {A B} (R R1 R2 Rx : iw -> iw -> Prop) (m : AM A) (f : A -> AM B),
  LK R R1 Rx m -> (forall x, LK R1 R2 Rx (f x)) -> LK R R2 Rx (abind m f).
Proof.
  intros A B R R1 R2 Rx m f Hm Hf w1 w2 H. rewrite !abind_run. specialize (Hm w1 w2 H).
  destruct (m w1) as [x1 a1 | a1 | c1 a1]; destruct (m w2) as [x2 a2 | a2 | c2 a2]; cbn in Hm; try contradiction.
  - destruct Hm as (<- & Hm). exact (Hf x1 a1 a2 Hm).
  - exact Hm.
  - exact Hm.
Qed.

Lemma LK_ret : forall {A} (R Rr Rx : iw -> iw -> Prop) (a : A), (forall w1 w2, R w1 w2 -> Rr w1 w2) ->
  LK R Rr Rx (aret a).
Proof. intros A R Rr Rx a H w1 w2 E. cbn. split; [reflexivity | exact (H w1 w2 E)]. Qed.

Lemma LK_leave : forall {A} (R Rr Rx : iw -> iw -> Prop), (forall w1 w2, R w1 w2 -> Rx w1 w2) ->
  LK R Rr Rx (@aleave A).
Proof. intros A R Rr Rx H w1 w2 E. cbn. exact (H w1 w2 E). Qed.

Lemma LK_return : forall {A} (R Rr Rx : iw -> iw -> Prop) rc, (forall w1 w2, R w1 w2 -> Rx w1 w2) ->
  LK R Rr Rx (@areturn A rc).
Proof. intros A R Rr Rx rc H w1 w2 E. cbn. split; [reflexivity | exact (H w1 w2 E)]. Qed.

Lemma LK_if : forall {A} (R Rr Rx : iw -> iw -> Prop) (b : bool) (m1 m2 : AM A),
  LK R Rr Rx m1 -> LK R Rr Rx m2 -> LK R Rr Rx (if b then m1 else m2).
Proof. intros A R Rr Rx b m1 m2 H1 H2. destruct b; assumption. Qed.

Lemma LK_weak : forall {A} (R R0 Rr Rr0 Rx Rx0 : iw -> iw -> Prop) (m : AM A),
  (forall w1 w2, R0 w1 w2 -> R w1 w2) -> (forall w1 w2, Rr w1 w2 -> Rr0 w1 w2) ->
  (forall w1 w2, Rx w1 w2 -> Rx0 w1 w2) -> LK R Rr Rx m -> LK R0 Rr0 Rx0 m.
Proof.
  intros A R R0 Rr Rr0 Rx Rx0 m H0 Hr Hx Hm w1 w2 E. specialize (Hm w1 w2 (H0 w1 w2 E)).
  destruct (m w1); destruct (m w2); cbn in *; try contradiction.
  - destruct Hm as (<- & Hm). split; [reflexivity | exact (Hr _ _ Hm)].
  - exact (Hx _ _ Hm).
  - destruct Hm as (<- & Hm). split; [reflexivity | exact (Hx _ _ Hm)].
Qed.

Lemma LK_gr : forall {A} (R Rr Rx : iw -> iw -> Prop) (f : iregs -> A),
  (forall w1 w2, R w1 w2 -> f (w_r w1) = f (w_r w2)) -> (forall w1 w2, R w1 w2 -> Rr w1 w2) -> LK R Rr Rx (gr f).
Proof. intros A R Rr Rx f Hf H w1 w2 E. cbn. split; [exact (Hf w1 w2 E) | exact (H w1 w2 E)]. Qed.

Lemma LK_gc : forall {A} (R Rr Rx : iw -> iw -> Prop) (f : icall -> A),
  (forall w1 w2, R w1 w2 -> f (w_c w1) = f (w_c w2)) -> (forall w1 w2, R w1 w2 -> Rr w1 w2) -> LK R Rr Rx (gc f).
Proof. intros A R Rr Rx f Hf H w1 w2 E. cbn. split; [exact (Hf w1 w2 E) | exact (H w1 w2 E)]. Qed.

Lemma LK_gs : forall {A} (R Rr Rx : iw -> iw -> Prop) (f : inflate_state -> A),
  (forall w1 w2, R w1 w2 -> f (w_s w1) = f (w_s w2)) -> (forall w1 w2, R w1 w2 -> Rr w1 w2) -> LK R Rr Rx (gs f).
Proof. intros A R Rr Rx f Hf H w1 w2 E. cbn. split; [exact (Hf w1 w2 E) | exact (H w1 w2 E)]. Qed.

Lemma LK_us : forall (R Rr Rx : iw -> iw -> Prop) f,
  (forall w1 w2, R w1 w2 -> Rr (wset_s w1 (f (w_s w1))) (wset_s w2 (f (w_s w2)))) -> LK R Rr Rx (us f).
Proof. intros R Rr Rx f H w1 w2 E. cbn. split; [reflexivity | exact (H w1 w2 E)]. Qed.

Lemma LK_uc : forall (R Rr Rx : iw -> iw -> Prop) f,
  (forall w1 w2, R w1 w2 -> Rr (wset_c w1 (f (w_c w1))) (wset_c w2 (f (w_c w2)))) -> LK R Rr Rx (uc f).
Proof. intros R Rr Rx f H w1 w2 E. cbn. split; [reflexivity | exact (H w1 w2 E)]. Qed.

Lemma LK_ur : forall (R Rr Rx : iw -> iw -> Prop) f,
  (forall w1 w2, R w1 w2 -> Rr (wset_r w1 (f (w_r w1))) (wset_r w2 (f (w_r w2)))) -> LK R Rr Rx (ur f).
Proof. intros R Rr Rx f H w1 w2 E. cbn. split; [reflexivity | exact (H w1 w2 E)]. Qed.

(** A read of the whole state, whose continuation cannot tell the two states apart. *)
Lemma LK_gsk : forall {A B} (d : dmask) (Rr Rx : iw -> iw -> Prop) (f : inflate_state -> A) (k : A -> AM B),
  (forall s1 s2, dsD d s1 = dsD d s2 -> k (f s1) = k (f s2)) ->
  (forall x, LK (EQD d) Rr Rx (k x)) -> LK (EQD d) Rr Rx (abind (gs f) k).
Proof.
  intros A B d Rr Rx f k Hk H w1 w2 E. rewrite !abind_run. cbn [gs].
  pose proof E as (E1 & E2 & E3). rewrite (Hk (w_s w1) (w_s w2) E3).
  exact (H (f (w_s w2)) w1 w2 E).
Qed.

(** ** EQD facts *)

Lemma EQD_ur : forall d f w1 w2, EQD d w1 w2 -> EQD d (wset_r w1 (f (w_r w1))) (wset_r w2 (f (w_r w2))).
Proof. intros d f w1 w2 (E1 & E2 & E3). cbn. rewrite E1. split; [reflexivity | split; assumption]. Qed.

Lemma EQD_regs : forall d w1 w2, EQD d w1 w2 -> w_r w1 = w_r w2.
Proof. intros d w1 w2 (E1 & _). exact E1. Qed.

(** The input array, the output buffer and the totals are kept by dcl. *)
Lemma dcl_input : forall c1 c2, dcl c1 = dcl c2 -> ic_input c1 = ic_input c2.
Proof. intros c1 c2 H. apply (f_equal ic_input) in H. exact H. Qed.
Lemma dcl_outbuf : forall c1 c2, dcl c1 = dcl c2 -> ic_outbuf c1 = ic_outbuf c2.
Proof. intros c1 c2 H. apply (f_equal ic_outbuf) in H. exact H. Qed.

(** Register-only programs *)
Lemma LK_PULLBYTE : forall d, LK (EQD d) (EQD d) (EQD d) PULLBYTE.
Proof.
  intros d [s1 c1 r1] [s2 c2 r2] E. pose proof E as (E1 & E2 & E3). cbn [w_r w_c w_s] in E1, E2, E3.
  pose proof (dcl_input _ _ E2) as Ei. subst r2.
  unfold PULLBYTE. cbn [w_r w_c]. rewrite Ei. destruct (ir_have r1 =? 0); cbn.
  - exact E.
  - split; [reflexivity|]. split; [reflexivity|]. split; assumption.
Qed.

Lemma LK_NEEDBITS_k : forall d k n, LK (EQD d) (EQD d) (EQD d) (NEEDBITS_k k n).
Proof.
  intros d k. induction k as [|k IH]; intros n; cbn [NEEDBITS_k].
  - apply LK_ret. tauto.
  - apply LK_bind with (R1 := EQD d).
    + apply LK_gr; [intros w1 w2 E; rewrite (EQD_regs _ _ _ E); reflexivity | tauto].
    + intros bits. apply LK_if; [| apply LK_ret; tauto].
      apply LK_bind with (R1 := EQD d); [apply LK_PULLBYTE | intros []; apply IH].
Qed.

Lemma LK_NEEDBITS : forall d n, LK (EQD d) (EQD d) (EQD d) (NEEDBITS n).
Proof. intros d n. apply LK_NEEDBITS_k. Qed.

Lemma LK_urE : forall d Rx f, LK (EQD d) (EQD d) Rx (ur f).
Proof. intros d Rx f. apply LK_ur. intros w1 w2 E. exact (EQD_ur d f w1 w2 E). Qed.

Lemma LK_grE : forall {A} d Rx (f : iregs -> A), LK (EQD d) (EQD d) Rx (gr f).
Proof. intros A d Rx f. apply LK_gr; [intros w1 w2 E; rewrite (EQD_regs _ _ _ E); reflexivity | tauto]. Qed.

(** ** Reads of the state, checked by conversion *)

(** A whole-state read whose continuation reads only kept fields: [forall s, k s = k (dsD d s)] is closed by
    [reflexivity], which converts exactly when every field the continuation reads survives [dsD d]. *)
Lemma LK_gsk' : forall {A B} (d : dmask) (Rr Rx : iw -> iw -> Prop) (f : inflate_state -> A) (k : A -> AM B),
  (forall s, k (f s) = k (f (dsD d s))) ->
  (forall x, LK (EQD d) Rr Rx (k x)) -> LK (EQD d) Rr Rx (abind (gs f) k).
Proof.
  intros A B d Rr Rx f k Hk H. apply LK_gsk; [| exact H].
  intros s1 s2 E. rewrite (Hk s1), (Hk s2), E. reflexivity.
Qed.

Lemma LK_gsc : forall {A} d Rx (f : inflate_state -> A), (forall s, f s = f (dsD d s)) -> LK (EQD d) (EQD d) Rx (gs f).
Proof.
  intros A d Rx f Hf. apply LK_gs; [| tauto].
  intros w1 w2 (_ & _ & E3). rewrite (Hf (w_s w1)), (Hf (w_s w2)), E3. reflexivity.
Qed.

Lemma LK_gcc : forall {A} d Rx (f : icall -> A), (forall c, f c = f (dcl c)) -> LK (EQD d) (EQD d) Rx (gc f).
Proof.
  intros A d Rx f Hf. apply LK_gc; [| tauto].
  intros w1 w2 (_ & E2 & _). rewrite (Hf (w_c w1)), (Hf (w_c w2)), E2. reflexivity.
Qed.

(** ** Writes *)

(** A write [f] keeps EQD (from mask d to mask d') when its d'-erased output does not depend on the d-erased input:
    [dsD d' (f s) = dsD d' (f (dsD d s))], closed by [reflexivity] (conversion) for concrete masks. *)
Lemma LK_us' : forall d d' Rx f, (forall s, dsD d' (f s) = dsD d' (f (dsD d s))) -> LK (EQD d) (EQD d') Rx (us f).
Proof.
  intros d d' Rx f Hf. apply LK_us. intros w1 w2 (E1 & E2 & E3). cbn [wset_s w_r w_c w_s].
  split; [exact E1|]. split; [exact E2|].
  exact (eq_trans (Hf _) (eq_trans (f_equal (fun s => dsD d' (f s)) E3) (eq_sym (Hf _)))).
Qed.

Lemma LK_uc' : forall d Rx f, (forall c, dcl (f c) = dcl (f (dcl c))) -> LK (EQD d) (EQD d) Rx (uc f).
Proof.
  intros d Rx f Hf. apply LK_uc. intros w1 w2 (E1 & E2 & E3). cbn [wset_c w_r w_c w_s].
  split; [exact E1|].
  split; [exact (eq_trans (Hf _) (eq_trans (f_equal (fun c => dcl (f c)) E2) (eq_sym (Hf _)))) | exact E3].
Qed.

(** More erasure is weaker. *)
Lemma EQD_weak : forall d d' w1 w2, (forall s, dsD d' s = dsD d' (dsD d s)) -> EQD d w1 w2 -> EQD d' w1 w2.
Proof.
  intros d d' w1 w2 H (E1 & E2 & E3). split; [exact E1|]. split; [exact E2|].
  exact (eq_trans (H _) (eq_trans (f_equal (dsD d') E3) (eq_sym (H _)))).
Qed.

Ltac masks d := destruct d as [[] [] []].

(** ** The model's small steps *)

Lemma LK_set_mode : forall d Rx m, LK (EQD d) (EQD d) Rx (set_mode m).
Proof. intros d Rx m. apply LK_us'. masks d; intros s; reflexivity. Qed.

Lemma LK_set_msg : forall d Rx m, LK (EQD d) (EQD d) Rx (set_msg m).
Proof. intros d Rx m. apply LK_uc'. intros c. reflexivity. Qed.

Lemma LK_go_bad : forall d Rx m, LK (EQD d) (EQD d) Rx (go_bad m).
Proof. intros d Rx m. unfold go_bad. eapply LK_bind; [apply LK_set_msg | intros []; apply LK_set_mode]. Qed.

Lemma LK_set_back : forall d Rx v, LK (EQD d) (EQD d) Rx (set_back ivar_slow v).
Proof. intros d Rx v. unfold set_back, aux. cbn [iv_aux ivar_slow]. apply LK_us'. masks d; intros s; reflexivity. Qed.

Lemma LK_add_back : forall d Rx v, LK (EQD d) (EQD d) Rx (add_back ivar_slow v).
Proof. intros d Rx v. unfold add_back, aux. cbn [iv_aux ivar_slow]. apply LK_us'. masks d; intros s; reflexivity. Qed.

Lemma LK_DROPBITS : forall d Rx n, LK (EQD d) (EQD d) Rx (DROPBITS n).
Proof. intros. apply LK_urE. Qed.
Lemma LK_INITBITS : forall d Rx, LK (EQD d) (EQD d) Rx INITBITS.
Proof. intros. apply LK_urE. Qed.
Lemma LK_BYTEBITS : forall d Rx, LK (EQD d) (EQD d) Rx BYTEBITS.
Proof. intros. apply LK_urE. Qed.
Lemma LK_BITS : forall d Rx n, LK (EQD d) (EQD d) Rx (BITS n).
Proof. intros. apply LK_grE. Qed.
Lemma LK_HOLD : forall d Rx, LK (EQD d) (EQD d) Rx HOLD.
Proof. intros. apply LK_grE. Qed.

Lemma LK_DECODE_k : forall d k p index need, LK (EQD d) (EQD d) (EQD d) (DECODE_k k p index need).
Proof.
  intros d k. masks d; induction k as [|k IH]; intros p index need; cbn [DECODE_k].
  all: eapply LK_bind; [apply LK_HOLD | intros hold].
  all: try (apply LK_gsc; intros s; reflexivity).
  all: eapply LK_bind; [apply LK_grE | intros bits].
  all: eapply LK_bind; [apply LK_gsc; intros s; reflexivity | intros here].
  all: apply LK_if; [apply LK_ret; tauto|].
  all: eapply LK_bind; [apply LK_PULLBYTE | intros []; apply IH].
Qed.

Lemma LK_DECODE1 : forall d p n, LK (EQD d) (EQD d) (EQD d) (DECODE1 p n).
Proof. intros. apply LK_DECODE_k. Qed.
Lemma LK_DECODE2 : forall d p l, LK (EQD d) (EQD d) (EQD d) (DECODE2 p l).
Proof. intros. apply LK_DECODE_k. Qed.
