(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Length.
Local Open Scope Z_scope.

Record registers := pack {
  memory : heap; floating : bvmap 5 word; flags : bv 32;
  x1 : word; x2 : word; x3 : word; x4 : word; x5 : word; x6 : word;
  x7 : word; x8 : word; x9 : word; x11 : word; x12 : word; x13 : word;
  x14 : word; x15 : word; x16 : word; x17 : word; x18 : word; x19 : word;
  x20 : word; x21 : word; x22 : word; x23 : word; x24 : word; x25 : word;
  x26 : word; x27 : word; x28 : word; x29 : word; x30 : word; x31 : word
}.

Record image := load {
  pc : word;
  return_pc : word -> word;
  rom : heap;
  inv : heap -> Prop;
  regs : word -> word -> word -> word -> word -> word -> word -> word ->
         word -> word -> word -> word -> word -> word -> word -> word ->
         word -> word -> word -> word -> word -> word -> word -> word ->
         word -> word -> word -> word -> word -> word -> word -> bvmap 5 word;
  make : bvmap 5 word -> bvmap 5 word -> word -> bv 32 -> option word -> heap -> heap -> machine_state;
  execute : (machine_state -> Prop) -> machine_state -> Prop;
  weaken : forall P Q s, execute P s -> (forall ms, P ms -> Q ms) -> execute Q s
}.

Section Bound.
Variable I : image.

Definition state_of s addr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  make I (regs I (x1 s) (x2 s) (x3 s) (x4 s) t0 t1 t2 (x8 s) (x9 s)
    a0 a1 a2 a3 a4 a5 a6 a7 (x18 s) (x19 s) (x20 s) (x21 s) (x22 s) (x23 s)
    (x24 s) (x25 s) (x26 s) (x27 s) t3 t4 t5 t6)
    (floating s) addr (flags s) None (memory s) (rom I).

Definition initial s n := state_of s (pc I) (x5 s) (x6 s) (x7 s) (Z_to_bv 64 n)
  (x11 s) (x12 s) (x13 s) (x14 s) (x15 s) (x16 s) (x17 s) (x28 s) (x29 s) (x30 s) (x31 s).

Definition returned s (Q : word -> Prop) ms :=
  exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms = state_of s (return_pc I (x1 s)) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 /\
    Q a0.

Definition run s n r := execute I (returned s (fun a => a = Z_to_bv 64 r)) (initial s n).
Definition contract := Length.contract memory valid (inv I) run.
Definition link := Length.link memory valid (inv I) run size.
Definition call := Length.call memory valid (inv I) run size.

Theorem project (H : contract) s n (Q : word -> Prop) :
  valid n -> inv I (memory s) ->
  Q (Z_to_bv 64 (size n)) ->
  execute I (returned s Q) (initial s n).
Proof.
  intros V M Good.
  refine (weaken I _ _ _ (proj1 (call H s n emp V M Logic.I)) _).
  intros ms (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & E & ->).
  exists t0, t1, t2, (Z_to_bv 64 (size n)), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6.
  exact (conj E Good).
Qed.
End Bound.

(* Unpack once before running the image's instruction tactics. Some
   libraries normalize a 64-bit wrap to a mask and others to a modulus. *)
Ltac prove image_binding run_steps :=
  let s := fresh "s" in let n := fresh "n" in
  let Hn := fresh "Hn" in let MI := fresh "MI" in
  apply link; intros s n Hn MI;
  destruct s as [m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6];
  unfold run, initial, state_of, image_binding in *;
  cbn [pc rom regs make inv execute memory flags floating
       x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18
       x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31] in MI |- *;
  unfold valid in Hn; run_steps;
  unfold returned, state_of; do 15 eexists; split; [reflexivity|];
  f_equal;
  try (change 18446744073709551615 with (Z.ones 64); rewrite !Z.land_ones by lia);
  try rewrite (Z.mod_small n 18446744073709551616) by lia;
  exact (encoded n Hn).
