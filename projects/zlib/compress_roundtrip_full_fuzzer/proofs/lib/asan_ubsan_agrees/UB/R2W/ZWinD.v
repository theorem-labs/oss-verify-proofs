(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2W.ZWinD — the distance bound of Z1 at every window (pc-inflate,           ; I4a). NEW.

    At window 15, Z1 read "the distance fits the window" off the format: every distance is at most 32768, and the
    window is 32768. Below 15 only the stream can give it (J1: every distance is at most 2^w). The fact lives on the
    partner run [u] (the big call over the rest of the stream):
    - [RestOK D m u]: running the rest [m] of a trip on [u] never ends in BAD, and ends in LEN or MATCH only with an
      offset at most [D] (a trip that ends in LEN or MATCH from anywhere but LIT went through MATCH, and MATCH keeps
      the offset it used);
    - [FutOK D w]: every state the dispatch loop reaches from [w] is at most [D] back when at MATCH, and every trip
      from it but LIT's is [RestOK].
    [match_rest_offset]: RestOK of MATCH's rest gives the offset bound at MATCH's entry. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZMatchM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistRM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistUM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistW.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition RestOK (D : Z) (m : AM unit) (u : iw) : Prop :=
  forall u', (m u = ARun tt u' \/ m u = ALeave u') ->
    is_mode (w_s u') <> BAD
    /\ ((is_mode (w_s u') = LEN \/ is_mode (w_s u') = MATCH) -> is_offset (w_s u') <= D).

Definition FutOK (D fl : Z) (w : iw) : Prop :=
  forall v, Steps ivar_slow fl w v ->
    (is_mode (w_s v) = MATCH -> is_offset (w_s v) <= D)
    /\ (is_mode (w_s v) <> LIT -> RestOK D (dispatch ivar_slow fl) v).

(** The partner's MATCH fact the per-mode table needs. *)
Definition MOK (D : Z) (u : iw) : Prop := is_mode (w_s u) = MATCH -> is_offset (w_s u) <= D.

Lemma FutOK_MOK : forall D fl w v, FutOK D fl w -> Steps ivar_slow fl w v -> MOK D v.
Proof. intros D fl w v H S. exact (proj1 (H v S)). Qed.

Lemma RestOK_bind :forall {A} D (m : AM A) (k : A -> AM unit) u x u1,
  RestOK D (abind m k) u -> m u = ARun x u1 -> RestOK D (k x) u1.
Proof.
  intros A D m k u x u1 H E u' Hu'. apply H. unfold abind. rewrite E. exact Hu'.
Qed.

Lemma RestOK_gs : forall D (k : inflate_state -> AM unit) u,
  RestOK D (abind (gs (fun s => s)) k) u -> RestOK D (k (w_s u)) u.
Proof. intros D k u H u' Hu'. apply H. exact Hu'. Qed.

Lemma FutOK_step :forall D fl w w1, FutOK D fl w -> dispatch ivar_slow fl w = ARun tt w1 -> FutOK D fl w1.
Proof.
  intros D fl w w1 H E v S. apply H. exact (St_step ivar_slow fl w w1 v E S).
Qed.

Lemma FutOK_steps : forall D fl w v, FutOK D fl w -> Steps ivar_slow fl w v -> FutOK D fl v.
Proof.
  intros D fl w v H S v' S'. apply H. exact (Steps_trans ivar_slow fl w v v' S S').
Qed.

(** MATCH's rest keeps the offset and ends in MATCH, LEN or BAD, never with a return code. *)
Lemma match_shape : forall w,
  match (set_mode MATCH ;; arm_MATCH ivar_slow) w with
  | ARun _ w' | ALeave w' =>
      is_offset (w_s w') = is_offset (w_s w)
      /\ (is_mode (w_s w') = MATCH \/ is_mode (w_s w') = LEN \/ is_mode (w_s w') = BAD)
  | ARet _ _ => False
  end.
Proof.
  intros [s c r]. unfold set_mode, arm_MATCH, go_bad, set_msg, abind, us, ur, uc, gs, gr, aret, aleave.
  cbn [w_s w_c w_r wset_s wset_c wset_r].
  destruct (ir_left r =? 0); [cbn; split; [reflexivity | left; reflexivity]|].
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b
         | |- context [match ?p with (_, _) => _ end] => destruct p
         end;
  cbn; repeat match goal with
              | |- context [match ?p with (_, _) => _ end] => destruct p
              | |- context [if ?b then _ else _] => destruct b
              end;
  cbn; split; first [reflexivity | tauto].
Qed.

Lemma match_rest_offset : forall D u, RestOK D (set_mode MATCH ;; arm_MATCH ivar_slow) u -> is_offset (w_s u) <= D.
Proof.
  intros D u H. pose proof (match_shape u) as S.
  destruct ((set_mode MATCH ;; arm_MATCH ivar_slow) u) as [x w'|w'|rc w'] eqn:E; [| |contradiction].
  - destruct x. destruct S as (Eo & Hm). destruct (H w' (or_introl E)) as (NB & Lo).
    rewrite <- Eo. apply Lo. destruct Hm as [Hm|[Hm|Hm]]; [right; exact Hm | left; exact Hm | contradiction].
  - destruct S as (Eo & Hm). destruct (H w' (or_intror E)) as (NB & Lo).
    rewrite <- Eo. apply Lo. destruct Hm as [Hm|[Hm|Hm]]; [right; exact Hm | left; exact Hm | contradiction].
Qed.

(** A trip from MATCH keeps the offset and ends in MATCH, LEN or BAD. *)
Lemma match_trip_offset : forall fl w w', is_mode (w_s w) = MATCH ->
  (dispatch ivar_slow fl w = ARun tt w' \/ dispatch ivar_slow fl w = ALeave w') ->
  is_offset (w_s w') = is_offset (w_s w)
  /\ (is_mode (w_s w') = MATCH \/ is_mode (w_s w') = LEN \/ is_mode (w_s w') = BAD).
Proof.
  intros fl w w' Hm E.
  assert (Ew : (set_mode MATCH ;; arm_MATCH ivar_slow) w = arm_MATCH ivar_slow w).
  { unfold set_mode, us, abind. cbv beta iota.
    replace (wset_s w (iset_mode (w_s w) MATCH)) with w; [reflexivity|].
    destruct w as [s c r]. destruct s. cbn in Hm |- *. subst. reflexivity. }
  rewrite (dispatch_sel fl w), Hm in E. change (sel fl MATCH) with (arm_MATCH ivar_slow) in E.
  pose proof (match_shape w) as S. rewrite Ew in S.
  destruct (arm_MATCH ivar_slow w) as [x y|y|rc y]; [| |contradiction];
    destruct E as [E|E]; try discriminate E; inversion E; subst; exact S.
Qed.

Lemma match_trip_noret : forall fl w rc w', is_mode (w_s w) = MATCH -> dispatch ivar_slow fl w = ARet rc w' -> False.
Proof.
  intros fl w rc w' Hm E.
  assert (Ew : (set_mode MATCH ;; arm_MATCH ivar_slow) w = arm_MATCH ivar_slow w).
  { unfold set_mode, us, abind. cbv beta iota.
    replace (wset_s w (iset_mode (w_s w) MATCH)) with w; [reflexivity|].
    destruct w as [s c r]. destruct s. cbn in Hm |- *. subst. reflexivity. }
  rewrite (dispatch_sel fl w), Hm in E. change (sel fl MATCH) with (arm_MATCH ivar_slow) in E.
  pose proof (match_shape w) as S. rewrite Ew, E in S. exact S.
Qed.

Lemma pow_pos_le : forall w, 0 <= w <= 15 -> 0 < 2 ^ w <= 32768.
Proof.
  intros w Hw. split; [apply Z.pow_pos_nonneg; lia|]. change 32768 with (2 ^ 15). apply Z.pow_le_mono_r; lia.
Qed.

(** A trip from LIT leaves only at its start, so in LIT. *)
Lemma lit_leave : forall fl w w', is_mode (w_s w) = LIT -> dispatch ivar_slow fl w = ALeave w' ->
  is_mode (w_s w') = LIT.
Proof.
  intros fl w w' Hm E. rewrite (dispatch_sel fl w), Hm in E. change (sel fl LIT) with arm_LIT in E.
  unfold arm_LIT, abind, gr, gs, uc, ur, aleave, set_mode, us in E.
  destruct (ir_left (w_r w) =? 0); cbn in E; [inversion E; subst; exact Hm | discriminate E].
Qed.

(** 2^w as shl32's answer, w up to 15. *)
Lemma shl32_1_pow : forall w, 0 <= w <= 15 -> shl32 1 w = 2 ^ w.
Proof.
  intros w Hw. unfold shl32, wrap32. rewrite Z.shiftl_1_l.
  change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small.
  split; [apply Z.pow_nonneg; lia|]. apply Z.pow_lt_mono_r; lia.
Qed.

(** ** LockR with the partner's RestOK carried along: [LockRD D Q fl m] is LockR at Q plus RestOK of [m] on u. The
    combinators thread RestOK through binds by [RestOK_bind], so an arm proof only uses it where MATCH is entered. *)
Definition LockRD (D : Z) (Q : Z -> Z -> iw -> iw -> Prop) (fl : Z) (m : AM unit) : Prop :=
  LockR (fun a b y u => Q a b y u /\ RestOK D m u) fl m.

Lemma LockR_weaken : forall (Q1 Q2 : Z -> Z -> iw -> iw -> Prop) fl m,
  (forall a b y u, Q1 a b y u -> Q2 a b y u) -> LockR Q2 fl m -> LockR Q1 fl m.
Proof. intros Q1 Q2 fl m W H a b y u R Q. exact (H a b y u R (W a b y u Q)). Qed.

Lemma LockRD_of_LockR : forall D Q fl m, LockR Q fl m -> LockRD D Q fl m.
Proof. intros D Q fl m H. unfold LockRD. apply (LockR_weaken _ Q); [intros a b y u (Q0 & _); exact Q0 | exact H]. Qed.

Lemma LockR_of_LockRD : forall D (Q : Z -> Z -> iw -> iw -> Prop) fl m,
  (forall a b y u, Q a b y u -> RestOK D m u) -> LockRD D Q fl m -> LockR Q fl m.
Proof.
  intros D Q fl m Hr H. unfold LockRD in H. apply (LockR_weaken _ _ _ _ (fun a b y u Q0 => conj Q0 (Hr a b y u Q0)) H).
Qed.

Lemma LockRD_bind : forall {A} D Q (Q' : A -> Z -> Z -> iw -> iw -> Prop) fl (m : AM A) (f : A -> AM unit),
  LockH T3 m ->
  (forall a b y u x y' u', Q a b y u -> RelH a b y u -> m y = ARun x y' -> m u = ARun x u' -> RelH a b y' u' ->
     Q' x a b y' u') ->
  (forall x, LockRD D (Q' x) fl (f x)) -> LockRD D Q fl (abind m f).
Proof.
  intros A D Q Q' fl m f H1 H2 H3. unfold LockRD in *.
  apply (LockR_bind _ (fun x a b y u => Q' x a b y u /\ RestOK D (f x) u)); [exact H1 | | exact H3].
  intros a b y u x y' u' (Q0 & Ro) R Ey Eu R'. split; [exact (H2 a b y u x y' u' Q0 R Ey Eu R')|].
  exact (RestOK_bind _ _ _ _ _ _ Ro Eu).
Qed.

Lemma LockRD_gs_dep : forall D Q fl (k : inflate_state -> AM unit), (forall s T, k (patch s T) = k s) ->
  (forall s, LockRD D (fun a b y u => Q a b y u /\ w_s u = s) fl (k s)) -> LockRD D Q fl (abind (gs (fun s => s)) k).
Proof.
  intros D Q fl k Hk H. unfold LockRD in *. apply LockR_gs_dep; [exact Hk|]. intros s.
  refine (LockR_weaken _ _ _ _ _ (H s)). intros a b y u ((Q0 & Ro) & Hus). split; [split; [exact Q0 | exact Hus]|].
  pose proof (RestOK_gs _ _ _ Ro) as R1. rewrite Hus in R1. exact R1.
Qed.

Lemma LockRD_pre : forall D Q fl m (P : Prop), (forall a b y u, RelH a b y u -> Q a b y u -> P) ->
  (P -> LockRD D Q fl m) -> LockRD D Q fl m.
Proof.
  intros D Q fl m P H1 H2 a b y u R (Qy & Ro). exact (H2 (H1 a b y u R Qy) a b y u R (conj Qy Ro)).
Qed.

Lemma LockRD_if : forall D Q fl (c : bool) m1 m2, LockRD D Q fl m1 -> LockRD D Q fl m2 ->
  LockRD D Q fl (if c then m1 else m2).
Proof. intros D Q fl c m1 m2 H1 H2. destruct c; assumption. Qed.

End RtBudS.
