(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require AdlerModel ZChkAdl.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Adler Require Import Spec.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Adler Require Import Value.
Local Open Scope Z_scope.

Inductive registers :=
  Regs (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
       (F : bvmap 5 word) (fc : bv 32).

Section Calls.
Context {SP : Type}.

Record call := {
  regs : registers; stack : SP; low : Z; ram : heap;
  initial : Z; ptr : Z; data : list byte
}.

Record layout := {
  height : SP -> Z;
  bottom : Z -> Z -> Z;
  resources : heap -> Z -> Z -> Z -> list byte -> Prop;
  execute : call -> machine_state -> Prop;
  post : call -> Z -> machine_state -> Prop
}.

Variable L : layout.

Definition query s := Build_input (initial s) (ptr s) (ZChkAdl.bZ (data s)).
Definition answer s := AdlerModel.adler32_z_spec (initial s) (ptr s) (data s).
Definition top s := height L (stack s).
Definition floor s := bottom L (low s) (top s).
Definition writes (s : call) : region := fun x => floor s <= bv_unsigned x < top s.

Definition pre s :=
  0 <= initial s < 2^64 /\ 0 < ptr s /\ low s <= floor s /\
  (ptr s + Z.of_nat (length (data s)) <= low s \/ top s <= ptr s) /\
  resources L (ram s) (low s) (top s) (ptr s) (data s).

Definition image : machine input Z :=
  {| state := call; before := ram; scratch := writes;
     ready := fun s q => pre s /\ q = query s;
     borrow := fun s => buffer (ram s);
     returns := fun s v n => exists last, execute L s last /\
       post L s v last /\ ms_mem last = n |}.

Definition native := forall s, pre s ->
  exists last, execute L s last /\ post L s (answer s) last.

Lemma value s : pre s -> answer s = checksum (query s).
Proof. intros [[H _] [P _]]. exact (checksum_value _ _ _ H P). Qed.

Lemma lift :
  (forall s v last, post L s v last -> modifies (writes s) (ram s) (ms_mem last)) ->
  native -> contract image.
Proof.
  intros Frame Run. apply introduce. intros s q [H ->] _.
  destruct (Run s H) as (last & E & R). exists (ms_mem last).
  split; [exists last; rewrite <- (value s H); auto|exact (Frame _ _ _ R)].
Qed.

Lemma lower : contract image -> native.
Proof.
  intros C s H. destruct (invoke image checksum C s (query s) (conj H eq_refl))
    as (n & (last & E & R & _) & _).
  - apply separate_stack. unfold query, ZChkAdl.bZ. cbn [contents pointer].
    rewrite length_map. destruct H as (_ & _ & B & D & _). intros _. lia.
  - intros x _. reflexivity.
  - exists last. now rewrite (value s H).
Qed.
End Calls.
