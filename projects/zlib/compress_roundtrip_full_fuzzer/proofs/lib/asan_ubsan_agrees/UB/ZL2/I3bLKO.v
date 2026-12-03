(*                           (round B of the 1.4 top, TrArms route P): rt14 REPLACE; LKO_DICT at the 1.4 DICT arm,
   as R2.Z5Dead3.LK_DICT.  Edit marked [14]. *)
(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I3bLKO — the dead-field lockstep keeps the offset a trip ends with at LEN or MATCH (pc-inflate,
                ;        I3b link 3). NEW.

    R2/UB.R2.Z5Dead3.LK_dispatch relates two slow trips from [DDm]-related states (equal outside their mode's dead fields)
    at [DDm]-related run states. At LEN the offset is dead, so [DDm] there says nothing about it. But a trip that
    ends (runs on) at LEN or MATCH from anywhere but LIT went through MATCH, whose offset is live, so the two trips
    end with the same offset. [DDo] is [DDm] plus that equality; [LKO_dispatch] is LK_dispatch with [DDo] between
    the run states, from any mode but LIT. The arms are Z5Dead3's, proved again by the same tactic with one more exit
    rule ([rx_oko]: an exit in mode LEN or MATCH at a mask that keeps the offset gives [DDo]; an exit in any other
    mode gives [DDo] at once). A LIT trip ends at LEN with the offset it started with, which is dead at LIT, so LIT
    is excluded. Leaves and returns stay at [DDm]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead3.
Local Open Scope Z_scope.

Definition DDo (w1 w2 : iw) : Prop :=
  DDm w1 w2 /\ ((is_mode (w_s w1) = LEN \/ is_mode (w_s w1) = MATCH) -> is_offset (w_s w1) = is_offset (w_s w2)).

Lemma EQDm_DDo : forall X d w1 w2, (forall s, dsD (dead X) s = dsD (dead X) (dsD d s)) ->
  ((X = LEN \/ X = MATCH) -> forall s, is_offset (dsD d s) = is_offset s) ->
  EQDm X d w1 w2 -> DDo w1 w2.
Proof.
  intros X d w1 w2 H Ho E. split; [exact (EQDm_DD X d w1 w2 H E)|].
  pose proof E as ((_ & _ & E3) & M). intros Hm. rewrite M in Hm.
  pose proof (f_equal is_offset E3) as O. rewrite !(Ho Hm) in O. exact O.
Qed.

Lemma DDo_DDm : forall w1 w2, DDo w1 w2 -> DDm w1 w2.
Proof. intros w1 w2 (E & _). exact E. Qed.

(** ** The tactic: Z5Dead2's [lk] with the [DDo] exit rule *)

Ltac rx_oko :=
  let w1 := fresh "w1" in let w2 := fresh "w2" in let E := fresh "E" in
  intros w1 w2 E;
  first [ exact E
        | (refine (EQDm_DDo _ _ w1 w2 _ _ E); [intros ?s; reflexivity | intros ?Hx ?s; reflexivity])
        | (refine (EQDm_DDo _ _ w1 w2 _ _ E); [intros ?s; reflexivity | intros [?Hx | ?Hx]; discriminate Hx])
        | (refine (EQDm_DD _ _ w1 w2 _ E); intros ?s; reflexivity)
        | (left; refine (EQDm_w _ _ _ w1 w2 _ E); intros ?s; reflexivity)
        | (right; refine (EQDm_w _ _ _ w1 w2 _ E); intros ?s; reflexivity) ].

Create HintDb lkcallso discriminated.

Ltac lko_call := eapply LK_mweak; [solve [eauto with lkcallso] | intros ?s; reflexivity].

Ltac lko_step :=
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
  | |- LK _ _ _ (aret _) => apply LK_ret; rx_oko
  | |- LK _ _ _ aleave => apply LK_leave; rx_oko
  | |- LK _ _ _ (areturn _) => apply LK_return; rx_oko
  | |- _ => first [ assumption | lko_call | apply LK_tail ]
  end.

Ltac lko := repeat lko_step.

(** ** The arms, callee first *)

Lemma LKO_DONE : LK (EQDm DONE mALL) DDo DDm arm_DONE.
Proof. unfold arm_DONE. lk_unf. lko. Qed.
Global Hint Resolve LKO_DONE : lkcallso.

Lemma LKO_LENGTH : LK (EQDm LENGTH mALL) DDo DDm arm_LENGTH.
Proof. unfold arm_LENGTH. lk_unf. lko. Qed.
Global Hint Resolve LKO_LENGTH : lkcallso.

Lemma LKO_CHECK : LK (EQDm CHECK mALL) DDo DDm arm_CHECK.
Proof. unfold arm_CHECK. lk_unf. lko. Qed.
Global Hint Resolve LKO_CHECK : lkcallso.

Lemma LKO_MATCH : LK (EQDm MATCH mLO) DDo DDm (arm_MATCH ivar_slow).
Proof. unfold arm_MATCH. lk_unf. lko. Qed.
Global Hint Resolve LKO_MATCH : lkcallso.

Lemma LKO_DISTEXT : LK (EQDm DISTEXT mNONE) DDo DDm (arm_DISTEXT ivar_slow).
Proof. unfold arm_DISTEXT. lk_unf. lko. Qed.
Global Hint Resolve LKO_DISTEXT : lkcallso.

Lemma LKO_DIST : LK (EQDm DIST mL) DDo DDm (arm_DIST ivar_slow).
Proof. unfold arm_DIST. lk_unf. lko. Qed.
Global Hint Resolve LKO_DIST : lkcallso.

Lemma LKO_LENEXT : LK (EQDm LENEXT mLE) DDo DDm (arm_LENEXT ivar_slow).
Proof. unfold arm_LENEXT. lk_unf. lko. Qed.
Global Hint Resolve LKO_LENEXT : lkcallso.

Lemma LKO_LEN : LK (EQDm LEN mALL) DDo DDm (arm_LEN ivar_slow).
Proof. unfold arm_LEN. lk_unf. lko. Qed.
Global Hint Resolve LKO_LEN : lkcallso.

Lemma LKO_LEN_ : LK (EQDm LEN_ mALL) DDo DDm (arm_LEN_ ivar_slow).
Proof. unfold arm_LEN_. lk_unf. lko. Qed.
Global Hint Resolve LKO_LEN_ : lkcallso.

Lemma LKO_COPY : LK (EQDm COPY mL) DDo DDm arm_COPY.
Proof. unfold arm_COPY. lk_unf. lko. Qed.
Global Hint Resolve LKO_COPY : lkcallso.

Lemma LKO_COPY_ : LK (EQDm COPY_ mL) DDo DDm arm_COPY_.
Proof. unfold arm_COPY_. lk_unf. lko. Qed.
Global Hint Resolve LKO_COPY_ : lkcallso.

Lemma LKO_STORED : forall fl, LK (EQDm STORED mALL) DDo DDm (arm_STORED ivar_slow fl).
Proof. intros fl. unfold arm_STORED. lk_unf. lko. Qed.
Global Hint Resolve LKO_STORED : lkcallso.

Lemma LKO_CODELENS : forall fl, LK (EQDm CODELENS mALL) DDo DDm (arm_CODELENS ivar_slow fl).
Proof. intros fl. unfold arm_CODELENS. lk_unf. lko. Qed.
Global Hint Resolve LKO_CODELENS : lkcallso.

Lemma LKO_LENLENS : forall fl, LK (EQDm LENLENS mALL) DDo DDm (arm_LENLENS ivar_slow fl).
Proof. intros fl. unfold arm_LENLENS. lk_unf. lko. Qed.
Global Hint Resolve LKO_LENLENS : lkcallso.

Lemma LKO_TABLE : forall fl, LK (EQDm TABLE mALL) DDo DDm (arm_TABLE ivar_slow fl).
Proof. intros fl. unfold arm_TABLE. lk_unf. lko. Qed.
Global Hint Resolve LKO_TABLE : lkcallso.

Lemma LKO_TYPEDO : forall fl, LK (EQDm TYPEDO mALL) DDo DDm (arm_TYPEDO ivar_slow fl).
Proof. intros fl. unfold arm_TYPEDO. lk_unf. lko. Qed.
Lemma LKO_TYPEDO_T : forall fl, LK (EQDm TYPE mALL) DDo DDm (arm_TYPEDO ivar_slow fl).
Proof. intros fl. unfold arm_TYPEDO. lk_unf. lko. Qed.
Global Hint Resolve LKO_TYPEDO LKO_TYPEDO_T : lkcallso.

Lemma LKO_TYPE : forall fl, LK (EQDm TYPE mALL) DDo DDm (arm_TYPE ivar_slow fl).
Proof. intros fl. unfold arm_TYPE. lk_unf. lko. Qed.
Global Hint Resolve LKO_TYPE : lkcallso.

Lemma LKO_BAD : LK (EQDm BAD mALL) DDo DDm arm_BAD.
Proof. unfold arm_BAD. lk_unf. lko. Qed.
Lemma LKO_MEM : LK (EQDm MEM mALL) DDo DDm arm_MEM.
Proof. unfold arm_MEM. lk_unf. lko. Qed.

Lemma LKO_HCRC : LK (EQDm HCRC mNONE) DDo DDm arm_HCRC.
Proof. unfold arm_HCRC. lk_unf. lko. Qed.
Global Hint Resolve LKO_HCRC : lkcallso.

Lemma LKO_COMMENT : LK (EQDm COMMENT mNONE) DDo DDm arm_COMMENT.
Proof. unfold arm_COMMENT. lk_unf. lko. Qed.
Global Hint Resolve LKO_COMMENT : lkcallso.

Lemma LKO_NAME : LK (EQDm NAME mNONE) DDo DDm arm_NAME.
Proof. unfold arm_NAME. lk_unf. lko. Qed.
Global Hint Resolve LKO_NAME : lkcallso.

Lemma LKO_EXTRA : LK (EQDm EXTRA mNONE) DDo DDm arm_EXTRA.
Proof. unfold arm_EXTRA. lk_unf. lko. Qed.
Global Hint Resolve LKO_EXTRA : lkcallso.

Lemma LKO_EXLEN : LK (EQDm EXLEN mNONE) DDo DDm arm_EXLEN.
Proof. unfold arm_EXLEN. lk_unf. lko. Qed.
Global Hint Resolve LKO_EXLEN : lkcallso.

Lemma LKO_OS : LK (EQDm OS mNONE) DDo DDm arm_OS.
Proof. unfold arm_OS. lk_unf. lko. Qed.
Global Hint Resolve LKO_OS : lkcallso.

Lemma LKO_TIME : LK (EQDm TIME mNONE) DDo DDm arm_TIME.
Proof. unfold arm_TIME. lk_unf. lko. Qed.
Global Hint Resolve LKO_TIME : lkcallso.

Lemma LKO_FLAGS : LK (EQDm FLAGS mNONE) DDo DDm arm_FLAGS.
Proof. unfold arm_FLAGS. lk_unf. lko. Qed.
Global Hint Resolve LKO_FLAGS : lkcallso.

Lemma LKO_HEAD : LK (EQDm HEAD mNONE) DDo DDm (arm_HEAD ivar_slow).
Proof. unfold arm_HEAD. lk_unf. lko. Qed.

(* [14] the 1.4 DICT need-dictionary return as one amodify (R2.Z5Dead3.dict_need), as in R2.Z5Dead3.LK_DICT *)
Lemma LKO_DICT : forall fl, LK (EQDm DICT mNONE) DDo DDm (arm_DICT ivar_slow fl).
Proof.
  intros fl. unfold arm_DICT. lk_unf.
  apply LK_gsk_m; [intros ?s; reflexivity | intros s0; cbv beta iota zeta].
  destruct (is_havedict s0 =? 0).
  - refine (LK_ext _ _ _ _ (abind (amodify dict_need) (fun _ => @areturn unit Z_NEED_DICT)) _ _).
    { intros [s c r]. reflexivity. }
    eapply LK_bind.
    + apply LK_amodify_m; [| intros w; reflexivity].
      intros [s1 c1 r1] [s2 c2 r2] (Er & Ec & Es). cbn [w_s w_c w_r] in Er, Ec, Es. subst r2.
      split; [reflexivity|]. split; [| exact Es].
      destruct c1, c2. cbv [dcl] in Ec. cbn in Ec |- *. injection Ec; intros; subst. reflexivity.
    + intros _. lko.
  - lko.
Qed.
Global Hint Resolve LKO_DICT : lkcallso.

Lemma LKO_DICTID : forall fl, LK (EQDm DICTID mNONE) DDo DDm (arm_DICTID ivar_slow fl).
Proof. intros fl. unfold arm_DICTID. lk_unf. lko. Qed.

Global Hint Resolve LKO_HEAD LKO_BAD LKO_MEM LKO_DICTID : lkcallso.

(** SYNC returns at once, so its run relation is never used. *)
Lemma LKO_SYNC : forall X, LK (EQDm X (dead X)) DDo DDm arm_SYNC.
Proof.
  intros X. unfold arm_SYNC. apply LK_return. intros w1 w2 E. exact (EQDm_DD X (dead X) w1 w2 (dsD_idem (dead X)) E).
Qed.

(** ** One trip *)

Lemma LKO_at : forall {A} X (m : AM A) w1 w2, LK (EQDm X (dead X)) DDo DDm m -> DDm w1 w2 ->
  is_mode (w_s w1) = X -> RR DDo DDm (m w1) (m w2).
Proof. intros A X m w1 w2 Hm E M. exact (Hm w1 w2 (DD_branch X w1 w2 E M)). Qed.

Theorem LKO_dispatch : forall fl w1 w2, DDm w1 w2 -> is_mode (w_s w1) <> LIT ->
  RR DDo DDm (dispatch ivar_slow fl w1) (dispatch ivar_slow fl w2).
Proof.
  intros fl w1 w2 E HL. unfold dispatch. rewrite !abind_run. cbn [gs]. cbv beta zeta.
  rewrite <- (EQD_mode _ _ _ E).
  repeat match goal with
  | |- RR _ _ ((if is_mode (w_s w1) =? LIT then _ else _) w1) _ =>
      let H := fresh "H" in destruct (is_mode (w_s w1) =? LIT) eqn:H; cbv beta iota;
      [ apply Z.eqb_eq in H; exfalso; exact (HL H) | ]
  | |- RR _ _ ((if is_mode (w_s w1) =? ?X then _ else _) w1) _ =>
      let H := fresh "H" in destruct (is_mode (w_s w1) =? X) eqn:H; cbv beta iota;
      [ apply Z.eqb_eq in H; apply (LKO_at X _ w1 w2); [lko_call | exact E | exact H] | ]
  end.
  exact (LKO_SYNC _ w1 w2 (DD_branch _ w1 w2 E eq_refl)).
Qed.

(** What it gives: from [DDm]-related states not at LIT, the two slow trips that run on end in the same mode, and at
    LEN or MATCH with the same offset. *)
Corollary dispatch_off_eq : forall fl w1 w2 u1 u2, DDm w1 w2 -> is_mode (w_s w1) <> LIT ->
  dispatch ivar_slow fl w1 = ARun tt u1 -> dispatch ivar_slow fl w2 = ARun tt u2 ->
  is_mode (w_s u1) = is_mode (w_s u2)
  /\ ((is_mode (w_s u1) = LEN \/ is_mode (w_s u1) = MATCH) -> is_offset (w_s u1) = is_offset (w_s u2)).
Proof.
  intros fl w1 w2 u1 u2 E HL E1 E2. pose proof (LKO_dispatch fl w1 w2 E HL) as R. rewrite E1, E2 in R.
  destruct R as (_ & (D & O)). split; [exact (EQD_mode _ _ _ D) | exact O].
Qed.
