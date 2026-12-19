(* SPDX-License-Identifier: MIT *)
(* A raw byte, when present, dominates every fallback. Presence is an actual
   raw-memory fact, never inferred just from a successful fallback read. *)
Set Implicit Arguments.
Section Overlay.
Context {Address Value : Type}.
Definition overlay_byte (raw fallback : Address -> option Value) (a : Address) : option Value :=
  match raw a with Some b => Some b | None => fallback a end.
Definition raw_present (raw : Address -> option Value) (a : Address) : Prop :=
  exists b, raw a = Some b.
Lemma overlay_of_some raw fallback a b :
  raw a = Some b -> overlay_byte raw fallback a = Some b.
Proof. intros H. unfold overlay_byte. rewrite H. reflexivity. Qed.
Lemma overlay_eq_raw raw fallback a :
  raw_present raw a -> overlay_byte raw fallback a = raw a.
Proof. intros [b Hb]. unfold overlay_byte. rewrite Hb. reflexivity. Qed.
Lemma raw_value_of_overlay raw fallback a b :
  raw_present raw a -> overlay_byte raw fallback a = Some b -> raw a = Some b.
Proof. intros Hp Hb. rewrite overlay_eq_raw in Hb by exact Hp. exact Hb. Qed.
Lemma overlay_fallback_irrelevant raw first second a :
  raw_present raw a -> overlay_byte raw first a = overlay_byte raw second a.
Proof. intros Hp. rewrite !overlay_eq_raw by exact Hp. reflexivity. Qed.
Lemma raw_present_frame first second a :
  raw_present first a -> second a = first a -> raw_present second a.
Proof. intros [b Hb] Heq. exists b. rewrite Heq. exact Hb. Qed.
(* Extending the fallback on its missing addresses preserves every equality
   of two overlay observations, even when neither raw byte is present. *)
Theorem overlay_eq_fallback_extension before after first second a :
  (forall b, first a = Some b -> second a = Some b) ->
  overlay_byte before first a = overlay_byte after first a ->
  overlay_byte before second a = overlay_byte after second a.
Proof.
intros Hext Heq. unfold overlay_byte in *.
destruct (before a) eqn:Hbefore, (after a) eqn:Hafter;
  try exact Heq; try reflexivity.
- symmetry. apply Hext. symmetry. exact Heq.
- apply Hext. exact Heq.
Qed.
End Overlay.
