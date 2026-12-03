(* w5b-carry P4 (          ): W5B/Z/RefInflateNL.v from cmpb:Z/RefInflateNL.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Definition NLm (m : Z) : Prop := m <> LENLENS /\ m <> CODELENS.
Definition NLs (s : inflate_state) : Prop := NLm (is_mode s).
Definition NLr {A} (res : ares A) : Prop := match res with ARun _ w' => NLs (w_s w') | ALeave _ => True | ARet _ _ => True end.

Section Rules.
  Context {A B : Type}.
  Lemma NLr_bind : forall (m : AM A) (f : A -> AM B) w,
    NLr (m w) -> (forall a w', NLs (w_s w') -> NLr (f a w')) -> NLr (abind m f w).
  Proof. intros m f w Hm Hf. unfold abind. unfold NLr in Hm. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w' Hm) | exact I | exact I]. Qed.
  Lemma NLr_bind_any : forall (m : AM A) (f : A -> AM B) w,
    (forall a w', NLr (f a w')) -> NLr (abind m f w).
  Proof. intros m f w Hf. unfold abind. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w') | exact I | exact I]. Qed.
  Lemma NLr_bind_run : forall (m : AM A) (f : A -> AM B) w a w',
    m w = ARun a w' -> NLr (f a w') -> NLr (abind m f w).
  Proof. intros m f w a w' E H. unfold abind. rewrite E. exact H. Qed.
End Rules.

Ltac nl_lit := unfold NLm, HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_, COPY,
                      TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC; lia.

Ltac nl_state :=
  first [ assumption
        | unfold NLs; cbn -[NLm Z.add Z.sub Z.mul Z.land Z.lor Z.shiftr Z.shiftl Z.modulo Z.div Z.eqb Z.ltb Z.leb wrap32 wrap16 wrap8 wrap64];
          first [ match goal with H : NLs ?s |- NLm (is_mode ?s) => exact H end
                | match goal with E : is_mode ?s = _ |- NLm (is_mode ?s) => rewrite E; nl_lit end
                | nl_lit
                | match goal with |- NLm (if ?c then _ else _) => destruct c; nl_lit end ] ].

Lemma dodist_mode : forall k x s h f f' m msg, dodist k x s h f = FBreak f' m msg -> m = BAD.
Proof.
  induction k as [|k IH]; intros x s h f f' m msg E; cbn [dodist] in E; [discriminate|].
  cbv zeta in E.
  repeat match type of E with
         | (if ?c then _ else _) = _ => destruct c
         | FBreak _ _ _ = FBreak _ _ _ => congruence
         | FCont _ = FBreak _ _ _ => discriminate
         | dodist _ _ _ _ _ = _ => exact (IH _ _ _ _ _ _ _ E)
         end.
Qed.
Lemma dolen_mode : forall k x s h f f' m msg, dolen k x s h f = FBreak f' m msg -> m = BAD \/ m = TYPE.
Proof.
  induction k as [|k IH]; intros x s h f f' m msg E; cbn [dolen] in E; [discriminate|].
  cbv zeta in E.
  repeat match type of E with
         | (if ?c then _ else _) = _ => destruct c
         | FBreak _ _ _ = FBreak _ _ _ => first [left; congruence | right; congruence]
         | FCont _ = FBreak _ _ _ => discriminate
         | dodist _ _ _ _ _ = _ => left; exact (dodist_mode _ _ _ _ _ _ _ _ E)
         | dolen _ _ _ _ _ = _ => exact (IH _ _ _ _ _ _ _ E)
         end.
Qed.
Lemma fast_trip_mode : forall x s f f' m msg, fast_trip x s f = FBreak f' m msg -> m = BAD \/ m = TYPE.
Proof. intros x s f f' m msg E. unfold fast_trip in E. cbv zeta in E. exact (dolen_mode _ _ _ _ _ _ _ _ E). Qed.

Lemma inflate_fast_mode : forall w,
  is_mode (w_s (inflate_fast w)) = is_mode (w_s w) \/ is_mode (w_s (inflate_fast w)) = BAD \/ is_mode (w_s (inflate_fast w)) = TYPE.
Proof.
  intros [s c r]. unfold inflate_fast. cbn [w_s w_c w_r]. cbv zeta.
  lazymatch goal with |- context [iterZ ?n ?st ?d ?a] =>
    assert (Q : match snd (iterZ n st d a) with Some (m, _) => m = BAD \/ m = TYPE | None => True end);
    [ apply (iterZ_ind2 (fun _ => True) (fun b => match snd b with Some (m, _) => m = BAD \/ m = TYPE | None => True end));
      [ intros f _; destruct (fast_trip _ s f) as [f1|f1 md mg] eqn:E; [destruct (_ && _); exact I | cbn [snd]; exact (fast_trip_mode _ _ _ _ _ _ E)]
      | intros; exact I | exact I ]
    | generalize Q; generalize (iterZ n st d a); intros [f mm] HQ ] end.
  cbn [snd] in HQ. destruct mm as [[md [mg|]]|]; cbn [w_s]; [right; exact HQ | right; exact HQ | left; reflexivity].
Qed.

Lemma fast_nl : forall w, NLs (w_s w) -> NLr (amodify (fun w0 => LOAD (inflate_fast (RESTORE w0))) w).
Proof.
  intros w H. unfold NLr, amodify, LOAD. cbn [w_s wset_r].
  assert (ER : is_mode (w_s (RESTORE w)) = is_mode (w_s w)) by (destruct w as [s c r]; reflexivity).
  destruct (inflate_fast_mode (RESTORE w)) as [E|[E|E]]; unfold NLs; rewrite E; [rewrite ER; exact H | nl_lit | nl_lit].
Qed.
Lemma restore_nl : forall w, NLs (w_s w) -> NLr (amodify RESTORE w).
Proof. intros [s c r] H. unfold NLr, amodify, RESTORE. cbn [w_s w_c w_r]. exact H. Qed.

Ltac nl_known := fail.

Ltac nl_step :=
  cbv beta zeta;
  lazymatch goal with
  | |- forall a w, NLs (w_s w) -> _ => intros ? ? ?
  | |- forall a w, NLr _ => intros ? ?
  | |- NLr (ARun _ _) => unfold NLr; nl_state
  | |- NLr (ALeave _) => exact I
  | |- NLr (ARet _ _) => exact I
  | |- NLr (abind (gs _) _ _) => eapply NLr_bind_run; [reflexivity|]
  | |- NLr (abind (gr _) _ _) => eapply NLr_bind_run; [reflexivity|]
  | |- NLr (abind (gc _) _ _) => eapply NLr_bind_run; [reflexivity|]
  | |- NLr (abind aget _ _) => eapply NLr_bind_run; [reflexivity|]
  | |- NLr (abind (BITS _) _ _) => eapply NLr_bind_run; [reflexivity|]
  | |- NLr (abind HOLD _ _) => eapply NLr_bind_run; [reflexivity|]
  | |- NLr (abind _ _ _) =>
      first [ apply NLr_bind; [ solve [ repeat nl_step ] | repeat match goal with HN : NLs _ |- _ => clear HN end ]
            | apply NLr_bind_any; repeat match goal with HN : NLs _ |- _ => clear HN end ]
  | |- NLr ((if is_mode ?s =? ?M then _ else _) _) =>
      let E := fresh "EM" in destruct (Z.eqb_spec (is_mode s) M) as [E|E]
  | |- NLr (if is_mode ?s =? ?M then _ else _) =>
      let E := fresh "EM" in destruct (Z.eqb_spec (is_mode s) M) as [E|E]
  | |- NLr ((if ?b then _ else _) _) => destruct b
  | |- NLr (if ?b then _ else _) => destruct b
  | |- NLr ((match ?x with _ => _ end) _) => destruct x
  | |- NLr (match ?x with _ => _ end) => destruct x
  | |- NLr (amodify RESTORE _) => apply restore_nl; nl_state
  | |- NLr (amodify _ _) => apply fast_nl; nl_state
  | |- NLr _ =>
      first [ nl_known
            | match goal with K : forall w0, NLs (w_s w0) -> NLr _ |- _ => apply K; nl_state end
            | match goal with K : forall x w0, NLs (w_s w0) -> NLr _ |- _ => apply K; nl_state end
            | match goal with K : forall x y w0, NLs (w_s w0) -> NLr _ |- _ => apply K; nl_state end
            | match goal with K : forall x y z w0, NLs (w_s w0) -> NLr _ |- _ => apply K; nl_state end
            | match goal with K : forall w0, NLr _ |- _ => apply K end
            | match goal with K : forall x w0, NLr _ |- _ => apply K end
            | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                            set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                            PULLBYTE crc_input NEEDBITS DECODE1 DECODE2])
            | unfold NLr; nl_state ]
  end.
Ltac nl := repeat nl_step.

Lemma NEEDBITS_k_nl : forall k n w, NLs (w_s w) -> NLr (NEEDBITS_k k n w).
Proof. induction k as [|k IH]; intros n w HN; cbn [NEEDBITS_k]; nl. Qed.
Lemma NEEDBITS_nl : forall n w, NLs (w_s w) -> NLr (NEEDBITS n w).
Proof. intros. unfold NEEDBITS. apply NEEDBITS_k_nl. assumption. Qed.
Lemma DECODE_k_nl : forall k p index need w, NLs (w_s w) -> NLr (DECODE_k k p index need w).
Proof. induction k as [|k IH]; intros p index need w HN; cbn [DECODE_k]; nl. Qed.
Lemma DECODE1_nl : forall p n w, NLs (w_s w) -> NLr (DECODE1 p n w).
Proof. intros. unfold DECODE1. apply DECODE_k_nl. assumption. Qed.
Lemma DECODE2_nl : forall p l w, NLs (w_s w) -> NLr (DECODE2 p l w).
Proof. intros. unfold DECODE2. apply DECODE_k_nl. assumption. Qed.
Lemma lens_repeat_nl : forall copy len w, NLs (w_s w) -> NLr (lens_repeat copy len w).
Proof.
  intros copy len [s c r] HN. unfold lens_repeat, us, NLr. cbn [w_s wset_s].
  lazymatch goal with |- context [loopZ ?n ?b ?i] => destruct (loopZ n b i) as [[l h] cc] end. exact HN.
Qed.
Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  end.

Section ArmsNL.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma arm_DONE_nl : forall w, NLs (w_s w) -> NLr (arm_DONE w).
  Proof. intros w HN. unfold arm_DONE. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  end.
  Lemma arm_LENGTH_nl : forall w, NLs (w_s w) -> NLr (arm_LENGTH w).
  Proof. intros w HN. unfold arm_LENGTH. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  end.
  Lemma arm_CHECK_nl : forall w, NLs (w_s w) -> NLr (arm_CHECK w).
  Proof. intros w HN. unfold arm_CHECK. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  end.
  Lemma arm_LIT_nl : forall w, NLs (w_s w) -> NLr (arm_LIT w).
  Proof. intros w HN. unfold arm_LIT. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  end.
  Lemma arm_MATCH_nl : forall w, NLs (w_s w) -> NLr (arm_MATCH iv w).
  Proof. intros w HN. unfold arm_MATCH. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  end.
  Lemma arm_DISTEXT_nl : forall w, NLs (w_s w) -> NLr (arm_DISTEXT iv w).
  Proof. intros w HN. unfold arm_DISTEXT. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  end.
  Lemma arm_DIST_nl : forall w, NLs (w_s w) -> NLr (arm_DIST iv w).
  Proof. intros w HN. unfold arm_DIST. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  end.
  Lemma arm_LENEXT_nl : forall w, NLs (w_s w) -> NLr (arm_LENEXT iv w).
  Proof. intros w HN. unfold arm_LENEXT. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  end.
  Lemma arm_LEN_nl : forall w, NLs (w_s w) -> NLr (arm_LEN iv w).
  Proof. intros w HN. unfold arm_LEN. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  end.
  Lemma arm_LEN__nl : forall w, NLr (arm_LEN_ iv w).
  Proof. intros w. unfold arm_LEN_. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  end.
  Lemma arm_CODELENS_nl : forall w, NLr (arm_CODELENS iv flush w).
  Proof. intros w. unfold arm_CODELENS. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  end.
  Lemma arm_LENLENS_nl : forall w, NLr (arm_LENLENS iv flush w).
  Proof. intros w. unfold arm_LENLENS. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  end.
  Lemma arm_TABLE_nl : forall w, NLs (w_s w) -> NLr (arm_TABLE iv flush w).
  Proof. intros w HN. unfold arm_TABLE. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  end.
  Lemma arm_COPY_nl : forall w, NLs (w_s w) -> NLr (arm_COPY w).
  Proof. intros w HN. unfold arm_COPY. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  end.
  Lemma arm_COPY__nl : forall w, NLr (arm_COPY_ w).
  Proof. intros w. unfold arm_COPY_. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  end.
  Lemma arm_STORED_nl : forall w, NLs (w_s w) -> NLr (arm_STORED iv flush w).
  Proof. intros w HN. unfold arm_STORED. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  end.
  Lemma arm_TYPEDO_nl : forall w, NLs (w_s w) -> NLr (arm_TYPEDO iv flush w).
  Proof. intros w HN. unfold arm_TYPEDO. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  end.
  Lemma arm_TYPE_nl : forall w, NLs (w_s w) -> NLr (arm_TYPE iv flush w).
  Proof. intros w HN. unfold arm_TYPE. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  | |- NLr (arm_TYPE _ _ _) => apply arm_TYPE_nl; nl_state
  end.
  Lemma arm_DICT_nl : forall w, NLs (w_s w) -> NLr (arm_DICT iv flush w).
  Proof. intros w HN. unfold arm_DICT. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  | |- NLr (arm_TYPE _ _ _) => apply arm_TYPE_nl; nl_state
  | |- NLr (arm_DICT _ _ _) => apply arm_DICT_nl; nl_state
  end.
  Lemma arm_DICTID_nl : forall w, NLs (w_s w) -> NLr (arm_DICTID iv flush w).
  Proof. intros w HN. unfold arm_DICTID. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  | |- NLr (arm_TYPE _ _ _) => apply arm_TYPE_nl; nl_state
  | |- NLr (arm_DICT _ _ _) => apply arm_DICT_nl; nl_state
  | |- NLr (arm_DICTID _ _ _) => apply arm_DICTID_nl; nl_state
  end.
  Lemma arm_HCRC_nl : forall w, NLs (w_s w) -> NLr (arm_HCRC w).
  Proof. intros w HN. unfold arm_HCRC. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  | |- NLr (arm_TYPE _ _ _) => apply arm_TYPE_nl; nl_state
  | |- NLr (arm_DICT _ _ _) => apply arm_DICT_nl; nl_state
  | |- NLr (arm_DICTID _ _ _) => apply arm_DICTID_nl; nl_state
  | |- NLr (arm_HCRC _) => apply arm_HCRC_nl; nl_state
  end.
  Lemma name_like_nl : forall f w, NLs (w_s w) -> NLr (name_like f w).
  Proof. intros f w HN. unfold name_like. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  | |- NLr (arm_TYPE _ _ _) => apply arm_TYPE_nl; nl_state
  | |- NLr (arm_DICT _ _ _) => apply arm_DICT_nl; nl_state
  | |- NLr (arm_DICTID _ _ _) => apply arm_DICTID_nl; nl_state
  | |- NLr (arm_HCRC _) => apply arm_HCRC_nl; nl_state
  | |- NLr (name_like _ _) => apply name_like_nl; nl_state
  end.
  Lemma arm_COMMENT_nl : forall w, NLs (w_s w) -> NLr (arm_COMMENT w).
  Proof. intros w HN. unfold arm_COMMENT. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  | |- NLr (arm_TYPE _ _ _) => apply arm_TYPE_nl; nl_state
  | |- NLr (arm_DICT _ _ _) => apply arm_DICT_nl; nl_state
  | |- NLr (arm_DICTID _ _ _) => apply arm_DICTID_nl; nl_state
  | |- NLr (arm_HCRC _) => apply arm_HCRC_nl; nl_state
  | |- NLr (name_like _ _) => apply name_like_nl; nl_state
  | |- NLr (arm_COMMENT _) => apply arm_COMMENT_nl; nl_state
  end.
  Lemma arm_NAME_nl : forall w, NLs (w_s w) -> NLr (arm_NAME w).
  Proof. intros w HN. unfold arm_NAME. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  | |- NLr (arm_TYPE _ _ _) => apply arm_TYPE_nl; nl_state
  | |- NLr (arm_DICT _ _ _) => apply arm_DICT_nl; nl_state
  | |- NLr (arm_DICTID _ _ _) => apply arm_DICTID_nl; nl_state
  | |- NLr (arm_HCRC _) => apply arm_HCRC_nl; nl_state
  | |- NLr (name_like _ _) => apply name_like_nl; nl_state
  | |- NLr (arm_COMMENT _) => apply arm_COMMENT_nl; nl_state
  | |- NLr (arm_NAME _) => apply arm_NAME_nl; nl_state
  end.
  Lemma arm_EXTRA_nl : forall w, NLs (w_s w) -> NLr (arm_EXTRA w).
  Proof. intros w HN. unfold arm_EXTRA. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  | |- NLr (arm_TYPE _ _ _) => apply arm_TYPE_nl; nl_state
  | |- NLr (arm_DICT _ _ _) => apply arm_DICT_nl; nl_state
  | |- NLr (arm_DICTID _ _ _) => apply arm_DICTID_nl; nl_state
  | |- NLr (arm_HCRC _) => apply arm_HCRC_nl; nl_state
  | |- NLr (name_like _ _) => apply name_like_nl; nl_state
  | |- NLr (arm_COMMENT _) => apply arm_COMMENT_nl; nl_state
  | |- NLr (arm_NAME _) => apply arm_NAME_nl; nl_state
  | |- NLr (arm_EXTRA _) => apply arm_EXTRA_nl; nl_state
  end.
  Lemma arm_EXLEN_nl : forall w, NLs (w_s w) -> NLr (arm_EXLEN w).
  Proof. intros w HN. unfold arm_EXLEN. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  | |- NLr (arm_TYPE _ _ _) => apply arm_TYPE_nl; nl_state
  | |- NLr (arm_DICT _ _ _) => apply arm_DICT_nl; nl_state
  | |- NLr (arm_DICTID _ _ _) => apply arm_DICTID_nl; nl_state
  | |- NLr (arm_HCRC _) => apply arm_HCRC_nl; nl_state
  | |- NLr (name_like _ _) => apply name_like_nl; nl_state
  | |- NLr (arm_COMMENT _) => apply arm_COMMENT_nl; nl_state
  | |- NLr (arm_NAME _) => apply arm_NAME_nl; nl_state
  | |- NLr (arm_EXTRA _) => apply arm_EXTRA_nl; nl_state
  | |- NLr (arm_EXLEN _) => apply arm_EXLEN_nl; nl_state
  end.
  Lemma arm_OS_nl : forall w, NLs (w_s w) -> NLr (arm_OS w).
  Proof. intros w HN. unfold arm_OS. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  | |- NLr (arm_TYPE _ _ _) => apply arm_TYPE_nl; nl_state
  | |- NLr (arm_DICT _ _ _) => apply arm_DICT_nl; nl_state
  | |- NLr (arm_DICTID _ _ _) => apply arm_DICTID_nl; nl_state
  | |- NLr (arm_HCRC _) => apply arm_HCRC_nl; nl_state
  | |- NLr (name_like _ _) => apply name_like_nl; nl_state
  | |- NLr (arm_COMMENT _) => apply arm_COMMENT_nl; nl_state
  | |- NLr (arm_NAME _) => apply arm_NAME_nl; nl_state
  | |- NLr (arm_EXTRA _) => apply arm_EXTRA_nl; nl_state
  | |- NLr (arm_EXLEN _) => apply arm_EXLEN_nl; nl_state
  | |- NLr (arm_OS _) => apply arm_OS_nl; nl_state
  end.
  Lemma arm_TIME_nl : forall w, NLs (w_s w) -> NLr (arm_TIME w).
  Proof. intros w HN. unfold arm_TIME. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  | |- NLr (arm_TYPE _ _ _) => apply arm_TYPE_nl; nl_state
  | |- NLr (arm_DICT _ _ _) => apply arm_DICT_nl; nl_state
  | |- NLr (arm_DICTID _ _ _) => apply arm_DICTID_nl; nl_state
  | |- NLr (arm_HCRC _) => apply arm_HCRC_nl; nl_state
  | |- NLr (name_like _ _) => apply name_like_nl; nl_state
  | |- NLr (arm_COMMENT _) => apply arm_COMMENT_nl; nl_state
  | |- NLr (arm_NAME _) => apply arm_NAME_nl; nl_state
  | |- NLr (arm_EXTRA _) => apply arm_EXTRA_nl; nl_state
  | |- NLr (arm_EXLEN _) => apply arm_EXLEN_nl; nl_state
  | |- NLr (arm_OS _) => apply arm_OS_nl; nl_state
  | |- NLr (arm_TIME _) => apply arm_TIME_nl; nl_state
  end.
  Lemma arm_FLAGS_nl : forall w, NLs (w_s w) -> NLr (arm_FLAGS w).
  Proof. intros w HN. unfold arm_FLAGS. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  | |- NLr (arm_TYPE _ _ _) => apply arm_TYPE_nl; nl_state
  | |- NLr (arm_DICT _ _ _) => apply arm_DICT_nl; nl_state
  | |- NLr (arm_DICTID _ _ _) => apply arm_DICTID_nl; nl_state
  | |- NLr (arm_HCRC _) => apply arm_HCRC_nl; nl_state
  | |- NLr (name_like _ _) => apply name_like_nl; nl_state
  | |- NLr (arm_COMMENT _) => apply arm_COMMENT_nl; nl_state
  | |- NLr (arm_NAME _) => apply arm_NAME_nl; nl_state
  | |- NLr (arm_EXTRA _) => apply arm_EXTRA_nl; nl_state
  | |- NLr (arm_EXLEN _) => apply arm_EXLEN_nl; nl_state
  | |- NLr (arm_OS _) => apply arm_OS_nl; nl_state
  | |- NLr (arm_TIME _) => apply arm_TIME_nl; nl_state
  | |- NLr (arm_FLAGS _) => apply arm_FLAGS_nl; nl_state
  end.
  Lemma arm_HEAD_nl : forall w, NLs (w_s w) -> NLr (arm_HEAD iv w).
  Proof. intros w HN. unfold arm_HEAD. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  | |- NLr (arm_TYPE _ _ _) => apply arm_TYPE_nl; nl_state
  | |- NLr (arm_DICT _ _ _) => apply arm_DICT_nl; nl_state
  | |- NLr (arm_DICTID _ _ _) => apply arm_DICTID_nl; nl_state
  | |- NLr (arm_HCRC _) => apply arm_HCRC_nl; nl_state
  | |- NLr (name_like _ _) => apply name_like_nl; nl_state
  | |- NLr (arm_COMMENT _) => apply arm_COMMENT_nl; nl_state
  | |- NLr (arm_NAME _) => apply arm_NAME_nl; nl_state
  | |- NLr (arm_EXTRA _) => apply arm_EXTRA_nl; nl_state
  | |- NLr (arm_EXLEN _) => apply arm_EXLEN_nl; nl_state
  | |- NLr (arm_OS _) => apply arm_OS_nl; nl_state
  | |- NLr (arm_TIME _) => apply arm_TIME_nl; nl_state
  | |- NLr (arm_FLAGS _) => apply arm_FLAGS_nl; nl_state
  | |- NLr (arm_HEAD _ _) => apply arm_HEAD_nl; nl_state
  end.
  Lemma arm_BAD_nl : forall w, NLr (arm_BAD w).
  Proof. intros w. unfold arm_BAD. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  | |- NLr (arm_TYPE _ _ _) => apply arm_TYPE_nl; nl_state
  | |- NLr (arm_DICT _ _ _) => apply arm_DICT_nl; nl_state
  | |- NLr (arm_DICTID _ _ _) => apply arm_DICTID_nl; nl_state
  | |- NLr (arm_HCRC _) => apply arm_HCRC_nl; nl_state
  | |- NLr (name_like _ _) => apply name_like_nl; nl_state
  | |- NLr (arm_COMMENT _) => apply arm_COMMENT_nl; nl_state
  | |- NLr (arm_NAME _) => apply arm_NAME_nl; nl_state
  | |- NLr (arm_EXTRA _) => apply arm_EXTRA_nl; nl_state
  | |- NLr (arm_EXLEN _) => apply arm_EXLEN_nl; nl_state
  | |- NLr (arm_OS _) => apply arm_OS_nl; nl_state
  | |- NLr (arm_TIME _) => apply arm_TIME_nl; nl_state
  | |- NLr (arm_FLAGS _) => apply arm_FLAGS_nl; nl_state
  | |- NLr (arm_HEAD _ _) => apply arm_HEAD_nl; nl_state
  | |- NLr (arm_BAD _) => apply arm_BAD_nl
  end.
  Lemma arm_MEM_nl : forall w, NLr (arm_MEM w).
  Proof. intros w. unfold arm_MEM. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  | |- NLr (arm_TYPE _ _ _) => apply arm_TYPE_nl; nl_state
  | |- NLr (arm_DICT _ _ _) => apply arm_DICT_nl; nl_state
  | |- NLr (arm_DICTID _ _ _) => apply arm_DICTID_nl; nl_state
  | |- NLr (arm_HCRC _) => apply arm_HCRC_nl; nl_state
  | |- NLr (name_like _ _) => apply name_like_nl; nl_state
  | |- NLr (arm_COMMENT _) => apply arm_COMMENT_nl; nl_state
  | |- NLr (arm_NAME _) => apply arm_NAME_nl; nl_state
  | |- NLr (arm_EXTRA _) => apply arm_EXTRA_nl; nl_state
  | |- NLr (arm_EXLEN _) => apply arm_EXLEN_nl; nl_state
  | |- NLr (arm_OS _) => apply arm_OS_nl; nl_state
  | |- NLr (arm_TIME _) => apply arm_TIME_nl; nl_state
  | |- NLr (arm_FLAGS _) => apply arm_FLAGS_nl; nl_state
  | |- NLr (arm_HEAD _ _) => apply arm_HEAD_nl; nl_state
  | |- NLr (arm_BAD _) => apply arm_BAD_nl
  | |- NLr (arm_MEM _) => apply arm_MEM_nl
  end.
  Lemma arm_SYNC_nl : forall w, NLr (arm_SYNC w).
  Proof. intros w. unfold arm_SYNC. nl. Qed.
  Ltac nl_known ::=
  lazymatch goal with
  | |- NLr (NEEDBITS _ _) => apply NEEDBITS_nl; nl_state
  | |- NLr (NEEDBITS_k _ _ _) => apply NEEDBITS_k_nl; nl_state
  | |- NLr (DECODE1 _ _ _) => apply DECODE1_nl; nl_state
  | |- NLr (DECODE2 _ _ _) => apply DECODE2_nl; nl_state
  | |- NLr (lens_repeat _ _ _) => apply lens_repeat_nl; nl_state
  | |- NLr (arm_DONE _) => apply arm_DONE_nl; nl_state
  | |- NLr (arm_LENGTH _) => apply arm_LENGTH_nl; nl_state
  | |- NLr (arm_CHECK _) => apply arm_CHECK_nl; nl_state
  | |- NLr (arm_LIT _) => apply arm_LIT_nl; nl_state
  | |- NLr (arm_MATCH _ _) => apply arm_MATCH_nl; nl_state
  | |- NLr (arm_DISTEXT _ _) => apply arm_DISTEXT_nl; nl_state
  | |- NLr (arm_DIST _ _) => apply arm_DIST_nl; nl_state
  | |- NLr (arm_LENEXT _ _) => apply arm_LENEXT_nl; nl_state
  | |- NLr (arm_LEN _ _) => apply arm_LEN_nl; nl_state
  | |- NLr (arm_LEN_ _ _) => apply arm_LEN__nl
  | |- NLr (arm_CODELENS _ _ _) => apply arm_CODELENS_nl
  | |- NLr (arm_LENLENS _ _ _) => apply arm_LENLENS_nl
  | |- NLr (arm_TABLE _ _ _) => apply arm_TABLE_nl; nl_state
  | |- NLr (arm_COPY _) => apply arm_COPY_nl; nl_state
  | |- NLr (arm_COPY_ _) => apply arm_COPY__nl
  | |- NLr (arm_STORED _ _ _) => apply arm_STORED_nl; nl_state
  | |- NLr (arm_TYPEDO _ _ _) => apply arm_TYPEDO_nl; nl_state
  | |- NLr (arm_TYPE _ _ _) => apply arm_TYPE_nl; nl_state
  | |- NLr (arm_DICT _ _ _) => apply arm_DICT_nl; nl_state
  | |- NLr (arm_DICTID _ _ _) => apply arm_DICTID_nl; nl_state
  | |- NLr (arm_HCRC _) => apply arm_HCRC_nl; nl_state
  | |- NLr (name_like _ _) => apply name_like_nl; nl_state
  | |- NLr (arm_COMMENT _) => apply arm_COMMENT_nl; nl_state
  | |- NLr (arm_NAME _) => apply arm_NAME_nl; nl_state
  | |- NLr (arm_EXTRA _) => apply arm_EXTRA_nl; nl_state
  | |- NLr (arm_EXLEN _) => apply arm_EXLEN_nl; nl_state
  | |- NLr (arm_OS _) => apply arm_OS_nl; nl_state
  | |- NLr (arm_TIME _) => apply arm_TIME_nl; nl_state
  | |- NLr (arm_FLAGS _) => apply arm_FLAGS_nl; nl_state
  | |- NLr (arm_HEAD _ _) => apply arm_HEAD_nl; nl_state
  | |- NLr (arm_BAD _) => apply arm_BAD_nl
  | |- NLr (arm_MEM _) => apply arm_MEM_nl
  | |- NLr (arm_SYNC _) => apply arm_SYNC_nl
  end.

  Theorem dispatch_nl : forall w, NLr (dispatch iv flush w).
  Proof. intros w. unfold dispatch. nl. Qed.
End ArmsNL.

Corollary dispatch_run_nl : forall flush w a w', dispatch ivar_ref flush w = ARun a w' -> NLs (w_s w').
Proof. intros flush w a w' E. pose proof (dispatch_nl ivar_ref flush w) as H. rewrite E in H. exact H. Qed.
