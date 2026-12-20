(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Sorting.Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Release Require Spec.

Lemma equal p q : bptr_eqb p q = true <-> p = q.
Proof.
  destruct p as [[p o] n], q as [[q r] m].
  unfold bptr_eqb, Malloc.aptr_eqb. cbn [fst snd].
  rewrite !Bool.andb_true_iff, N.eqb_eq, !Z.eqb_eq. intuition congruence.
Qed.

Lemma remove_miss p bs : ~ In p (map blk_id bs) -> lb_remove p bs = bs.
Proof.
  induction bs as [|b bs IH]; intro Outside; [reflexivity|].
  unfold lb_remove. rewrite filter_cons.
  destruct (bptr_eqb (blk_id b) p) eqn:E.
  - exfalso. apply Outside. left. now apply equal.
  - cbn [negb]. destruct (decide _) as [Y|N]; [f_equal; apply IH; intros H; apply Outside; right; exact H|exfalso; apply N; reflexivity].
Qed.

Lemma remove_one b bs :
  List.NoDup (map blk_id bs) -> In b bs ->
  Spec.removes b bs (lb_remove (blk_id b) bs).
Proof.
  unfold Spec.removes. induction bs as [|x bs IH]; intros ND Member; [contradiction|].
  inversion ND as [|? ? Fresh Rest]; subst.
  unfold lb_remove. rewrite filter_cons.
  destruct Member as [<-|Member].
  - rewrite (proj2 (equal _ _) eq_refl). cbn [negb].
    destruct (decide _) as [Y|N]; [exfalso; exact Y|].
    change (Permutation (x :: lb_remove (blk_id x) bs) (x :: bs)).
    now rewrite (remove_miss _ _ Fresh).
  - assert (E : bptr_eqb (blk_id x) (blk_id b) = false).
    { destruct (bptr_eqb _ _) eqn:E; [|reflexivity]. apply equal in E.
      exfalso. apply Fresh. rewrite E. now apply in_map. }
    rewrite E. cbn [negb]. destruct (decide _) as [Y|N]; [|exfalso; apply N; reflexivity].
    eapply Permutation_trans; [apply perm_swap|]. apply perm_skip. now apply IH.
Qed.

Record site := here {
  process : PState; blocks : list block; r : registers;
  low : Z; aux : Z; errno : word; ptr : bptr; address : Z; size : Z
}.
Definition result := (unit * PState * machine_state)%type.
Definition target t := (ptr t,address t,size t).
Definition retained t := lb_remove (ptr t) (blocks t).

Section Release.
Context {rc : runConstT}.
Variable segs : list Segment.
Variable client : list block -> Z -> Z -> Prop.
Variable initial : site -> machine_state.
Variable valid : site -> Prop.
Variable post : site -> result -> Prop.
Definition changes t := Preserve.footprint (client (retained t) (bv_unsigned (x2 (r t)))) (fun _ => False).
Hypothesis keep : forall t out, post t out -> modifies (changes t) (mem (r t)) (ms_mem (snd out)).

Definition image : Spec.layout.
Proof.
  refine {| Spec.block := block; Spec.site := site; Spec.result := result;
    Spec.memory := fun t => mem (r t); Spec.changes := changes;
    Spec.valid := valid;
    Spec.run := fun t Q => implM segs (raw_free (ptr t)) (process t)
      (fun u st ms => Q (u,st,ms)) (initial t);
    Spec.returns := post; Spec.after := fun out => ms_mem (snd out);
    Spec.target := target; Spec.live := blocks; Spec.remaining := retained; Spec.keep := keep |}.
  intros t Q Q' Run K. eapply implM_mono; [exact Run|].
  intros u st ms H. exact (K (u,st,ms) H).
Defined.
End Release.

Ltac signature_at native t :=
  let s := constr:(r t) in
  at_arguments native (process t,blocks t,mem s,
    x1 s,x2 s,x3 s,x4 s,x5 s,x6 s,x7 s,x8 s,x9 s,x10 s,
    x12 s,x13 s,x14 s,x15 s,x16 s,x17 s,x18 s,x19 s,x20 s,x21 s,x22 s,x23 s,x24 s,x25 s,
    x26 s,x27 s,x28 s,x29 s,x30 s,x31 s,fr s,fc s,low t,aux t,errno t,ptr t,address t,size t).
Ltac read_start ty :=
  split_statement ty ltac:(fun _ last => lazymatch last with | ?exec ?post ?ms => exact ms end).
Ltac read_post ty out :=
  split_statement ty ltac:(fun _ last =>
    lazymatch last with
    | ?exec ?post ?ms => exact (post (fst (fst out)) (snd (fst out)) (snd out))
    end).
Ltac frame :=
  intros t [[u st] ms] H; hnf in H; cbn [fst snd] in H;
  Operation.expose_memory H ms; apply Preserve.preserve;
  intros a B C D; exact (proj1 (H a B C D)).
Ltac invoke contract st bs lo ab e p a n :=
  pack_premises ltac:(fun facts =>
    with_registers ltac:(fun rs tag k =>
      exact (Spec.lower _ contract (here st bs rs lo ab e p a n) facts))).
