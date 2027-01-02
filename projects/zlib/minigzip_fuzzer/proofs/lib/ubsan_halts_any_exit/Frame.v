(** * Frame — the common CONTRACT SHAPE for binary-level function summaries.

    Lib (image-INDEPENDENT).  A summary of a machine-code function that
    scribbles over some memory (its own stack frame, an output buffer)
    states its memory effect as [frame_mod mem mem' regions]:

      - every byte OUTSIDE the listed regions is unchanged, and
      - no byte anywhere becomes undefined ([StoreOk.mem_grows]: what
        was writable stays writable, cf. [StoreOk.store_ok_mono]).

    What the function wrote INSIDE the regions is either irrelevant to
    the caller (scratch frame) or stated separately as an [rdn] fact.

    A region is [(base, len)] with [base : word], [len : Z]; membership is
    decided on unsigned values without wrap-around (callers keep regions
    below [2^64]). *)

(* Modified by Theorem Labs, 2026-12. Use spatial locality for word ranges. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.Contracts.Framework Require WordFrame.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec StoreOk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition in_rng (a base : word) (len : Z) : Prop :=
  (bv_unsigned base <= bv_unsigned a < bv_unsigned base + len)%Z.

Definition in_rngb (a base : word) (len : Z) : bool :=
  (Z.leb (bv_unsigned base) (bv_unsigned a) && Z.ltb (bv_unsigned a) (bv_unsigned base + len))%bool.

Lemma in_rngb_spec : forall a base len, in_rngb a base len = true <-> in_rng a base len.
Proof.
  intros. unfold in_rngb, in_rng. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. tauto.
Qed.

Fixpoint outside (a : word) (rs : list (word * Z)) : Prop :=
  match rs with
  | [] => True
  | (b, n) :: rs' => ~ in_rng a b n /\ outside a rs'
  end.

Lemma outside_app : forall a rs1 rs2, outside a (rs1 ++ rs2) <-> outside a rs1 /\ outside a rs2.
Proof.
  intros a rs1 rs2. induction rs1 as [|[b n] rs1 IH]; cbn; tauto.
Qed.

Definition frame_mod (mem mem' : word -> option byte) (rs : list (word * Z)) : Prop :=
  (forall a, outside a rs -> mem' a = mem a) /\ mem_grows mem mem'.

Lemma frame_mod_refl : forall mem rs, frame_mod mem mem rs.
Proof. intros m rs. exact (WordFrame.same (fun x => outside x rs) m). Qed.

Lemma frame_mod_weaken : forall mem mem' rs rs',
  (forall a, outside a rs' -> outside a rs) -> frame_mod mem mem' rs -> frame_mod mem mem' rs'.
Proof. intros m n rs ss. exact (WordFrame.restrict (fun x => outside x rs) (fun x => outside x ss) m n). Qed.

Lemma frame_mod_trans : forall m1 m2 m3 rs1 rs2,
  frame_mod m1 m2 rs1 -> frame_mod m2 m3 rs2 -> frame_mod m1 m3 (rs1 ++ rs2).
Proof. intros m n p rs ss.
  exact (WordFrame.compose (fun x => outside x rs) (fun x => outside x ss)
    (fun x => outside x (rs ++ ss)) m n p (fun x => proj1 (outside_app x rs ss))). Qed.

(** Same region list on both legs. *)
Lemma frame_mod_trans_same : forall m1 m2 m3 rs,
  frame_mod m1 m2 rs -> frame_mod m2 m3 rs -> frame_mod m1 m3 rs.
Proof. intros m n p rs.
  exact (WordFrame.compose (fun x => outside x rs) (fun x => outside x rs)
    (fun x => outside x rs) m n p (fun x H => conj H H)). Qed.

(** Writing [bs] at [base] is a modification framed by [(base, length bs)]. *)
Lemma wbytes_outside : forall bs m (base a : word),
  ~ in_rng a base (Z.of_nat (length bs)) ->
  (bv_unsigned base + Z.of_nat (length bs) <= 2 ^ 64)%Z ->
  wbytes m base bs a = m a.
Proof.
  intros bs m base a Hn Hb. unfold in_rng in Hn.
  destruct (Z.lt_ge_cases (bv_unsigned a) (bv_unsigned base)) as [Hlt|Hge].
  - apply wbytes_below; assumption.
  - apply wbytes_above. lia.
Qed.

Lemma frame_mod_wbytes : forall m base bs,
  (bv_unsigned base + Z.of_nat (length bs) <= 2 ^ 64)%Z ->
  frame_mod m (wbytes m base bs) [(base, Z.of_nat (length bs))].
Proof.
  intros m base bs Hb. split.
  - intros a [Ha _]. apply wbytes_outside; assumption.
  - apply wbytes_grows.
Qed.

(** Consequences a caller wants. *)
Lemma frame_mod_store_ok : forall segs mem mem' rs a n,
  frame_mod mem mem' rs -> store_ok segs mem a n = true -> store_ok segs mem' a n = true.
Proof. intros segs mem mem' rs a n [_ Hg] H. eapply store_ok_mono; eassumption. Qed.

Lemma frame_mod_byte : forall mem mem' rs a,
  frame_mod mem mem' rs -> outside a rs -> mem' a = mem a.
Proof. intros mem mem' rs a [He _] Ha. apply He, Ha. Qed.

(** [rdn] over a range entirely outside the regions is preserved. *)
Lemma frame_mod_rdn : forall segs mem mem' rs n (a : word),
  frame_mod mem mem' rs ->
  (forall i, (0 <= i < Z.of_nat n)%Z -> outside (Z_to_bv 64 (bv_unsigned a + i)) rs) ->
  (bv_unsigned a + Z.of_nat n <= 2 ^ 64)%Z ->
  rdn segs mem' a n = rdn segs mem a n.
Proof. intros segs m m' rs n a.
  refine (WordFrame.read (rdn segs) (fun _ _ _ => eq_refl) _ u_add1
    (fun x => outside x rs) m m' n a).
  intros u v x k E IH. cbn [rdn]. rewrite E, IH. reflexivity. Qed.
