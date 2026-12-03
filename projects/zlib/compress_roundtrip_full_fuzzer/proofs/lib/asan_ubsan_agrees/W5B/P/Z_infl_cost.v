(* w5b-carry P4 (          ): W5B/P/Z_infl_cost.v reused from c14 W5A/P/Z_infl_cost.v (no ASan image named), md5                                  *)
(* w5a-carry (            ): P/Z_infl_cost.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition acost (m : Z) : Z := if m =? TABLE then 3 else if m =? LENLENS then 3 else if m =? CODELENS then 2 else 0.

Lemma acost_range : forall m, 0 <= acost m <= 3.
Proof. intros m. unfold acost. destruct (m =? TABLE); [lia|]. destruct (m =? LENLENS); [lia|]. destruct (m =? CODELENS); lia. Qed.

Fixpoint lcost (flush : Z) (k : nat) (w : iw) : Z :=
  match k with
  | O => 0
  | S k' => acost (is_mode (w_s w))
            + match dispatch ivar_ref flush w with
              | ARun _ w' => lcost flush k' w'
              | ALeave _ => 0
              | ARet _ _ => 0
              end
  end.

Lemma lcost_nonneg : forall flush k w, 0 <= lcost flush k w.
Proof.
  intros flush k. induction k as [|k IH]; intros w; cbn [lcost]; [lia|].
  pose proof (acost_range (is_mode (w_s w))). destruct (dispatch ivar_ref flush w); [pose proof (IH w0); lia| lia| lia].
Qed.

Lemma lcost_S : forall flush k w, lcost flush (S k) w = acost (is_mode (w_s w)) + match dispatch ivar_ref flush w with ARun _ w' => lcost flush k w' | ALeave _ => 0 | ARet _ _ => 0 end.
Proof. reflexivity. Qed.

Definition LCOST_MAX : Z := 63.
Definition lcost_bound_stmt : Prop :=
  forall flush k w, WINV w -> ATY (w_s w) -> ir_have (w_r w) <= 1 -> ir_left (w_r w) <= 1 -> lcost flush k w <= LCOST_MAX.

