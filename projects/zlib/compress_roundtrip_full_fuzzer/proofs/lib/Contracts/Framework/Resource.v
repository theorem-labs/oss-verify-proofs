(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
Open Scope Z_scope.

(* Two disjoint payloads can depend on the same instrumentation byte.
   Only the payloads are exclusive. Writes must respect both supports. *)
Record resource := { payload : assertion; watch : assertion }.

Definition both (P Q : assertion) : assertion.
Proof.
  refine {| support := fun x => support P x \/ support Q x;
            holds := fun m => holds P m /\ holds Q m |}.
  intros m n E [A B]. split.
  - exact (local P m n (fun x h => E x (or_introl h)) A).
  - exact (local Q m n (fun x h => E x (or_intror h)) B).
Defined.

Definition footprint P := both (payload P) (watch P).
Definition own (P : assertion) := Build_resource P emp.
Definition sep P Q := Build_resource (star (payload P) (payload Q)) (both (watch P) (watch Q)).

Lemma combine P Q m :
  holds (footprint (sep P Q)) m <->
  apart (support (payload P)) (support (payload Q)) /\
  holds (footprint P) m /\ holds (footprint Q) m.
Proof.
  split.
  - intros [[D [A B]] [C E]]. exact (conj D (conj (conj A C) (conj B E))).
  - intros [D [[A C] [B E]]]. exact (conj (conj D (conj A B)) (conj C E)).
Qed.

Lemma preserve P W m n :
  apart W (support (footprint P)) -> modifies W m n ->
  holds (footprint P) m -> holds (footprint P) n.
Proof. apply frame. Qed.

Definition span (p : Z) (bs : list Z) : region :=
  fun x => p <= bv_unsigned x < p + Z.of_nat (length bs).

(* Unwritten bytes are read from the loaded image. *)
Definition data (rom : heap) (p : Z) (bs : list Z) : assertion.
Proof.
  refine {| support := span p bs;
            holds := fun m =>
              (0 <= p /\ p + Z.of_nat (length (map (Z_to_bv 8) bs)) <= 2^64 /\
              forall i, (i < length (map (Z_to_bv 8) bs))%nat ->
                let a := Z_to_bv 64 (p + Z.of_nat i) in
                match m a with Some b => Some b | None => rom a end =
                  nth_error (map (Z_to_bv 8) bs) i) /\
              Forall (fun z => 0 <= z < 256) bs |}.
  intros m n E [[A [B M]] Range]. split; [|exact Range].
  split; [exact A|]. split; [exact B|].
  intros i H. specialize (M i H). cbn zeta in *.
  rewrite E; [exact M|]. unfold span. rewrite length_map in B, H.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. rewrite Z.mod_small; [lia|change (0 <= p + Z.of_nat i < 2^64); lia].
Defined.

Record interpretation := {
  image : heap;
  access : Z -> list Z -> assertion
}.

Definition points_to I p bs := Build_resource (data (image I) p bs) (access I p bs).
Definition direct rom := Build_interpretation rom (fun _ _ => emp).

Lemma bytes I p bs m :
  holds (footprint (points_to I p bs)) m ->
  Forall (fun z => 0 <= z < 256) bs.
Proof. intros [[_ H] _]. exact H. Qed.

Lemma exclusive I J p q xs ys m x :
  span p xs x -> span q ys x ->
  ~ holds (footprint (sep (points_to I p xs) (points_to J q ys))) m.
Proof. intros A B [[D _] _]. exact (D x A B). Qed.
