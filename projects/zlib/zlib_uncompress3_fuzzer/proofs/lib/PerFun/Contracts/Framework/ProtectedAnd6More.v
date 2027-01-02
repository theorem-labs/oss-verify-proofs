(* SPDX-License-Identifier: MIT *)
(* 7 modules, each named after the file that it was; other files name them ProtectedAnd6More.<module>: Spatial,
   Resource, Reader, WordFrame, Scalar, Protected, Regions. *)
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType.
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia.

Module Spatial.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.

Definition heap := word -> option byte.
Definition region := word -> Prop.
Definition apart (A B : region) := forall x, A x -> B x -> False.
Definition agrees (A : region) (m n : heap) := forall x, A x -> n x = m x.

(* An assertion declares exactly which part of memory a client may use
   to establish it. The locality proof prevents dependencies outside it. *)
Record assertion := {
  support : region;
  holds : heap -> Prop;
  local : forall m n, agrees support m n -> holds m -> holds n
}.

Definition emp : assertion :=
  {| support := fun _ => False; holds := fun _ => True;
     local := fun _ _ _ _ => I |}.

Definition star (P Q : assertion) : assertion.
Proof.
  refine {| support := fun x => support P x \/ support Q x;
            holds := fun m => apart (support P) (support Q) /\ holds P m /\ holds Q m |}.
  intros m n H (D & A & B). split; [exact D|]. split.
  - exact (local P m n (fun x h => H x (or_introl h)) A).
  - exact (local Q m n (fun x h => H x (or_intror h)) B).
Defined.

Definition snapshot (A : region) (m : heap) : assertion.
Proof.
  refine {| support := A; holds := agrees A m |}.
  intros n p E H x X. exact (eq_trans (E x X) (H x X)).
Defined.

Definition modifies (W : region) (m n : heap) :=
  forall x, ~ W x -> n x = m x.

Lemma frame W P m n :
  apart W (support P) -> modifies W m n -> holds P m -> holds P n.
Proof.
  intros D M. apply local. intros x H. apply M. exact (fun w => D x w H).
Qed.

(* The return relation includes finite execution and the ABI guarantees.
   A successful call returns ownership of its input and the caller's frame. *)
Record machine (Q R : Type) := {
  state : Type;
  before : state -> heap;
  scratch : state -> region;
  ready : state -> Q -> Prop;
  borrow : state -> Q -> assertion;
  returns : state -> R -> heap -> Prop
}.
Arguments state {_ _} _.
Arguments before {_ _} _ _.
Arguments scratch {_ _} _ _.
Arguments ready {_ _} _ _ _.
Arguments borrow {_ _} _ _ _.
Arguments returns {_ _} _ _ _ _.

Section Contract.
Context {Q R : Type} (M : machine Q R) (f : Q -> R).

Definition implements :=
  forall s q F,
    ready M s q ->
    apart (scratch M s) (support (star (borrow M s q) F)) ->
    holds (star (borrow M s q) F) (before M s) ->
    exists n, returns M s (f q) n /\ holds (star (borrow M s q) F) n.

Lemma introduce :
  (forall s q, ready M s q -> holds (borrow M s q) (before M s) ->
    exists n, returns M s (f q) n /\ modifies (scratch M s) (before M s) n) ->
  implements.
Proof.
  intros step s q F H D A.
  destruct (step s q H (proj1 (proj2 A))) as (n & E & W).
  exists n. split; [exact E|exact (frame _ _ _ _ D W A)].
Qed.

Lemma invoke :
  implements -> forall s q, ready M s q ->
  apart (scratch M s) (support (borrow M s q)) ->
  holds (borrow M s q) (before M s) ->
  exists n, returns M s (f q) n /\ holds (borrow M s q) n.
Proof.
  intros C s q H D A.
  destruct (C s q emp H) as (n & E & _ & B & _).
  - intros x W [X|X]; [exact (D x W X)|contradiction].
  - split; [intros x _ X; contradiction|exact (conj A I)].
  - exists n. auto.
Qed.
End Contract.
End Spatial.

Module Resource.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.
Import Spatial.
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
End Resource.

Module Reader.
Import Spatial Resource.

Section Reader.
Context {S Q R : Type}.
Variable memory : S -> heap.
Variable writes : S -> region.
Variable setup : S -> Q -> Prop.
Variable input : S -> Q -> resource.
Variable result : S -> R -> heap -> Prop.

Definition machine : Spatial.machine Q R :=
  {| state := S; before := memory; scratch := writes; ready := setup;
     borrow := fun s q => footprint (input s q);
     returns := fun s r n => result s r n /\ modifies (writes s) (memory s) n |}.

Variable model : Q -> R.

Lemma lift :
  (forall s q, setup s q -> holds (footprint (input s q)) (memory s) ->
    exists n, result s (model q) n /\ modifies (writes s) (memory s) n) ->
  implements machine model.
Proof.
  intros run. apply introduce. intros s q H B.
  destruct (run s q H B) as (n & E & W). exists n. exact (conj (conj E W) W).
Qed.

(* The frame can use the same read-only metadata as the argument. *)
Lemma call (proof : implements machine model) s q F :
  setup s q ->
  apart (writes s) (support (footprint (input s q))) ->
  apart (writes s) (support (footprint F)) ->
  holds (footprint (sep (input s q) F)) (memory s) ->
  exists n, result s (model q) n /\ modifies (writes s) (memory s) n /\ holds (footprint (sep (input s q) F)) n.
Proof.
  intros H D Dis Live. apply combine in Live. destruct Live as (Sep & Arg & Frame).
  destruct (invoke machine model proof s q H D Arg) as (n & [Run W] & Arg').
  exists n. split; [exact Run|]. split; [exact W|]. apply combine.
  exact (conj Sep (conj Arg' (preserve _ _ _ _ Dis W Frame))).
Qed.

Lemma run (proof : implements machine model) s q :
  setup s q ->
  apart (writes s) (support (footprint (input s q))) ->
  holds (footprint (input s q)) (memory s) ->
  exists n, result s (model q) n /\ modifies (writes s) (memory s) n /\
    holds (footprint (input s q)) n.
Proof.
  intros H D B.
  destruct (call proof s q (own emp) H D) as (n & Run & W & Both).
  - intros x _ [X|X]; contradiction.
  - apply combine. split; [intros x _ X; contradiction|exact (conj B (conj I I))].
  - apply combine in Both. exists n. exact (conj Run (conj W (proj1 (proj2 Both)))).
Qed.
End Reader.
End Reader.

Module WordFrame.
Import Stdlib.Lists.List Stdlib.ZArith.ZArith Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.
Import Spatial.
Local Open Scope Z_scope.

(* Some machine models specify an effect by listing the words left
   unchanged. A successful allocation may add new heap cells. *)
Definition effect (A : region) (m n : heap) :=
  agrees A m n /\ forall x, m x <> None -> n x <> None.

Definition keep (A : region) (m n : heap) :=
  forall P, (forall x, support P x -> A x) -> holds P m -> holds P n.

Lemma lift {A m n} : effect A m n -> keep A m n.
Proof. intros [E _] P D. apply local. intros x H. exact (E _ (D _ H)). Qed.

Lemma lower {A m n} : keep A m n -> agrees A m n.
Proof.
  intro H. exact (H (snapshot A m) (fun _ h => h) (fun _ _ => eq_refl)).
Qed.

Lemma same A m : effect A m m.
Proof. split; [intros x _; reflexivity|auto]. Qed.

Lemma restrict (A B : region) m n :
  (forall x, B x -> A x) -> effect A m n -> effect B m n.
Proof.
  intros D E. split; [|exact (proj2 E)]. apply lower.
  intros P S. apply (lift E P (fun x H => D x (S x H))).
Qed.

Lemma compose (A B C : region) m n p :
  (forall x, C x -> A x /\ B x) ->
  effect A m n -> effect B n p -> effect C m p.
Proof.
  intros D E F. split.
  - apply lower. intros P S H.
    exact (lift F P (fun x h => proj2 (D x (S x h)))
      (lift E P (fun x h => proj1 (D x (S x h))) H)).
  - intros x H. exact (proj2 F x (proj2 E x H)).
Qed.

Section Loads.
Variable load : heap -> word -> nat -> option (list byte).
Hypothesis empty : forall m n a, load n a O = load m a O.
Hypothesis step : forall (m n : heap) a k,
  n a = m a -> load n (a + 1)%bv k = load m (a + 1)%bv k ->
  load n a (S k) = load m a (S k).
Hypothesis next : forall a : word, bv_unsigned a + 1 < 2^64 ->
  bv_unsigned (a + 1)%bv = bv_unsigned a + 1.

Definition span (a : word) (len : nat) : region := fun x =>
  exists i, 0 <= i < Z.of_nat len /\ x = Z_to_bv 64 (bv_unsigned a + i).

Definition reading (a : word) len (v : option (list byte)) (bound : bv_unsigned a + Z.of_nat len <= 2^64) : assertion.
Proof.
  refine {| support := span a len; holds := fun m => load m a len = v |}.
  intros m n E H. rewrite <- H. clear H v. revert a bound E.
  induction len as [|k IH]; intros a B E; [apply empty|].
  apply step.
  - apply E. exists 0. split; [lia|]. rewrite Z.add_0_r, Z_to_bv_bv_unsigned. reflexivity.
  - destruct k as [|k]; [apply empty|].
    pose proof (next a ltac:(lia)) as N.
    apply IH; [rewrite N; lia|].
    intros x (i & I & Eq). apply E. exists (1 + i). split; [lia|].
    rewrite Eq, N, Z.add_assoc. reflexivity.
Defined.

Lemma read A m n len (a : word) :
  effect A m n ->
  (forall i, 0 <= i < Z.of_nat len -> A (Z_to_bv 64 (bv_unsigned a + i))) ->
  bv_unsigned a + Z.of_nat len <= 2^64 ->
  load n a len = load m a len.
Proof.
  intros E D B. refine (lift E (reading a len (load m a len) B) _ eq_refl).
  intros x (i & I & ->). exact (D i I).
Qed.
End Loads.
End WordFrame.

Module Scalar.
Import Spatial.

(* Scalar calls borrow no buffers. Their client can retain any resources
   disjoint from the ABI scratch space. *)
Section Scalar.
Context {S Q R : Type}.
Variable memory : S -> heap.
Variable writes : S -> region.
Variable valid : S -> Prop.
Variable result : S -> R -> heap -> Prop.
Variable args : S -> Q -> Prop.

Definition abi : machine Q R :=
  {| state := S; before := memory; scratch := writes;
     ready := fun s q => valid s /\ args s q;
     borrow := fun _ _ => emp; returns := result |}.

Variable f : Q -> R.
Definition native := forall s q, valid s -> args s q -> exists n, result s (f q) n.

Theorem lift :
  (forall s r n, valid s -> result s r n -> modifies (writes s) (memory s) n) ->
  native -> implements abi f.
Proof.
  intros Frame Run. apply introduce. intros s q [V A] _.
  destruct (Run s q V A) as (n & E).
  exists n. exact (conj E (Frame s _ _ V E)).
Qed.

Theorem lower : implements abi f -> native.
Proof.
  intros Proof s q V A.
  destruct (invoke abi f Proof s q (conj V A) (fun _ _ X => X) I) as (n & E & _).
  now exists n.
Qed.
End Scalar.

Section Client.
Context {Q R : Type} (M : machine Q R) (f : Q -> R).
Theorem call (proof : implements M f) s q F :
  borrow M s q = emp ->
  ready M s q -> apart (scratch M s) (support F) ->
  holds F (before M s) ->
  exists n, returns M s (f q) n /\ holds F n.
Proof.
  intros E Pre Sep H. pose proof (proof s q F Pre) as Run.
  rewrite E in Run. destruct Run as (n & Steps & _ & _ & Post).
  - intros x X [Y|Y]; [contradiction|exact (Sep x X Y)].
  - exact (conj (fun _ X _ => X) (conj I H)).
  - exists n. exact (conj Steps Post).
Qed.
End Client.
End Scalar.

Module Protected.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import Spatial.
Local Open Scope Z_scope.

(* The caller chooses addresses in the complement of the write footprint.
   No decision procedure for the footprint is needed. *)
Definition keeps (A : Z -> Prop) (m n : heap) :=
  forall x : word, A (bv_unsigned x) -> n x = m x.

Definition rule (A : Z -> Prop) (m n : heap) :=
  forall P, (forall x, support P x -> A (bv_unsigned x)) -> holds P m -> holds P n.

Lemma lift {A m n} : keeps A m n -> rule A m n.
Proof. intros E P S. apply local. intros x H. exact (E x (S _ H)). Qed.

Lemma lower {A m n} : rule A m n -> keeps A m n.
Proof.
  intro H. exact (H (snapshot (fun x => A (bv_unsigned x)) m) (fun _ h => h) (fun _ _ => eq_refl)).
Qed.

Lemma chain A m n p : keeps A m n -> keeps A n p -> keeps A m p.
Proof. intros H G. apply lower. intros P S. intro K. exact (lift G _ S (lift H _ S K)). Qed.

Lemma restrict (A B : Z -> Prop) m n :
  (forall x, B x -> A x) -> keeps A m n -> keeps B m n.
Proof. intros H K. apply lower. intros P S. apply (lift K P (fun x U => H _ (S x U))). Qed.

(* A byte may come from the loaded image when there is no heap overlay. *)
Definition contents (rom : heap) (a : Z) (bs : list byte) : assertion.
Proof.
  refine {| support := fun x => a <= bv_unsigned x < a + Z.of_nat (length bs);
            holds := fun m => 0 <= a /\ a + Z.of_nat (length bs) <= 2^64 /\
              forall i, (i < length bs)%nat ->
                let w := Z_to_bv 64 (a + Z.of_nat i) in
                match m w with Some b => Some b | None => rom w end = nth_error bs i |}.
  intros m n E (Lo & Hi & Read). split; [exact Lo|]. split; [exact Hi|].
  intros i H. cbn zeta. rewrite E; [exact (Read i H)|].
  rewrite Z_to_bv_unsigned. unfold bv_wrap. rewrite Z.mod_small; [lia|].
  change (0 <= a + Z.of_nat i < 2^64). lia.
Defined.

Lemma transport rom A m n a bs :
  holds (contents rom a bs) m -> keeps A m n ->
  (forall x, a <= x < a + Z.of_nat (length bs) -> A x) ->
  holds (contents rom a bs) n.
Proof. intros H K D. exact (lift K (contents rom a bs) (fun x => D (bv_unsigned x)) H). Qed.

Lemma store A m n a bs :
  keeps A m n ->
  (forall x, a <= x < a + Z.of_nat (length bs) -> ~ A x) ->
  (forall x, write_to_mem n (Z_to_bv 64 a) bs x =
    if (Z.leb a (bv_unsigned x) && Z.ltb (bv_unsigned x) (a + Z.of_nat (length bs)))%bool
    then nth_error bs (Z.to_nat (bv_unsigned x - a)) else n x) ->
  keeps A m (write_to_mem n (Z_to_bv 64 a) bs).
Proof.
  intros K D E. eapply chain; [exact K|]. intros x Out. rewrite E.
  destruct (Z.leb_spec0 a (bv_unsigned x)); [|reflexivity].
  destruct (Z.ltb_spec0 (bv_unsigned x) (a + Z.of_nat (length bs))); [|reflexivity].
  exact (False_rect _ (D (bv_unsigned x) ltac:(lia) Out)).
Qed.

Section Stack.
Variables (rom : heap) (writable : heap -> word -> Prop).

Definition read (m : heap) x :=
  match m x with Some b => Some b | None => rom x end.

Definition stack (m : heap) lo hi :=
  0 <= lo /\ hi <= 2^64 /\
  forall a, lo <= a < hi ->
    writable m (Z_to_bv 64 a) /\ exists b, read m (Z_to_bv 64 a) = Some b.

Lemma split_stack m lo mid hi :
  stack m lo hi -> lo <= mid <= hi -> stack m lo mid /\ stack m mid hi.
Proof.
  intros (L & H & U) R. split; (split; [lia|]; split; [lia|]); intros a Ha; apply U; lia.
Qed.

Lemma join_stack m lo mid hi :
  stack m lo mid -> stack m mid hi -> lo <= mid <= hi -> stack m lo hi.
Proof.
  intros (L & _ & U) (_ & H & V) R. split; [exact L|]. split; [exact H|].
  intros a Ha. destruct (Z.ltb_spec a mid); [apply U | apply V]; lia.
Qed.

Lemma bytes m lo hi :
  stack m lo hi -> lo <= hi ->
  exists bs, length bs = Z.to_nat (hi - lo) /\ holds (contents rom lo bs) m.
Proof.
  intros (L & H & U) R. set (n := Z.to_nat (hi - lo)).
  pose (value := fun i => match read m (Z_to_bv 64 (lo + Z.of_nat i)) with
    | None => Z_to_bv 8 0 | Some b => b end).
  exists (map value (seq 0 n)). rewrite length_map, length_seq. split; [reflexivity|].
  split; [exact L|]. rewrite length_map, length_seq. split; [lia|]. intros i I.
  destruct (proj2 (U (lo + Z.of_nat i) ltac:(lia))) as [b E].
  rewrite nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt i n) I). cbn [option_map Nat.add].
  unfold value, read in *. cbv zeta. rewrite E. reflexivity.
Qed.

Lemma carry A m n lo hi :
  stack m lo hi -> keeps A m n ->
  (forall x, writable m x -> writable n x) ->
  (forall a, lo <= a < hi -> A a \/ exists b, n (Z_to_bv 64 a) = Some b) ->
  stack n lo hi.
Proof.
  intros (L & H & U) K Grow Covered. split; [exact L|]. split; [exact H|].
  intros a Range. destruct (U a Range) as [W [b E]]. split; [exact (Grow _ W)|].
  destruct (Covered a Range) as [Out|[v V]].
  - exists b. unfold read. rewrite (lower (lift K)); [exact E|].
    rewrite Z_to_bv_unsigned. unfold bv_wrap. rewrite Z.mod_small; [exact Out|].
    change (0 <= a < 2^64). lia.
  - exists v. unfold read. now rewrite V.
Qed.

Lemma write m lo hi a bs :
  stack m lo hi -> 0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  (forall x, writable m x -> writable (write_to_mem m (Z_to_bv 64 a) bs) x) ->
  (forall x, write_to_mem m (Z_to_bv 64 a) bs x =
    if (Z.leb a (bv_unsigned x) && Z.ltb (bv_unsigned x) (a + Z.of_nat (length bs)))%bool
    then nth_error bs (Z.to_nat (bv_unsigned x - a)) else m x) ->
  stack (write_to_mem m (Z_to_bv 64 a) bs) lo hi.
Proof.
  intros S Lo Hi Grow E.
  refine (carry (fun x => ~ (a <= x < a + Z.of_nat (length bs))) _ _ _ _ S _ Grow _).
  - eapply store; [intros x _; reflexivity|intros x In Out; exact (Out In)|exact E].
  - intros x H. destruct (Z.leb_spec0 a x); [|left; lia].
    destruct (Z.ltb_spec0 x (a + Z.of_nat (length bs))); [|left; lia].
    right. rewrite E, Z_to_bv_unsigned. unfold bv_wrap.
    rewrite Z.mod_small by (change (0 <= x < 2^64); lia).
    rewrite (proj2 (Z.leb_le a x) ltac:(lia)), (proj2 (Z.ltb_lt x (a + Z.of_nat (length bs))) ltac:(lia)).
    cbn [andb]. destruct (nth_error bs (Z.to_nat (x-a))) eqn:N.
    + eexists. reflexivity.
    + apply nth_error_None in N. lia.
Qed.
End Stack.
End Protected.

Module Regions.
Import Stdlib.ZArith.ZArith.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.
Import Spatial.
Local Open Scope Z_scope.

(* The two-interval interface takes upper bounds. The list interface
   takes lengths and supplies its own predicate for the complement. *)
Definition outside lo hi a := ~ (lo <= a < hi).

Definition two (m n : heap) a b c d :=
  forall x : word, ~ (a <= bv_unsigned x < b) -> ~ (c <= bv_unsigned x < d) ->
    n x = m x.

Definition complement a b c d x := outside a b x /\ outside c d x.

Lemma lift m n a b c d : two m n a b c d ->
  Protected.rule (complement a b c d) m n.
Proof.
  intro H. apply Protected.lift. intros x [X Y]. exact (H x X Y).
Qed.

Lemma lower m n a b c d : Protected.rule (complement a b c d) m n ->
  two m n a b c d.
Proof. intros H x X Y. exact (Protected.lower H x (conj X Y)). Qed.

Section Access.
Variable write : heap -> Z -> Z -> Prop.

Definition retained m n (kept : Prop) :=
  kept /\ forall a len, write m a len -> write n a len.

Definition pair m n a b c d := retained m n (two m n a b c d).
Definition many m n A := retained m n (Protected.keeps A m n).

Lemma same m a b c d : two m m a b c d.
Proof. intros x _ _. reflexivity. Qed.

Lemma trans_pair m n p a b c d :
  pair m n a b c d -> pair n p a b c d -> pair m p a b c d.
Proof.
  intros [K W] [K' W']. split.
  - apply lower. intros F S H. exact (lift n p a b c d K' F S (lift m n a b c d K F S H)).
  - intros u len P. exact (W' u len (W u len P)).
Qed.

Lemma trans_many m n p A : many m n A -> many n p A -> many m p A.
Proof.
  intros [K W] [K' W']. split.
  - exact (Protected.chain A m n p K K').
  - intros u len P. exact (W' u len (W u len P)).
Qed.
End Access.
End Regions.
