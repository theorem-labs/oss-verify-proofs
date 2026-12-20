(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: share the frame proof for a null input. *)
(* Modified by Theorem Labs, 2026-12: expose the empty footprint of null calls. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Frame.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Adler Require Import Spec.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Adler Require Import Event.
Import ListNotations.
Local Open Scope Z_scope.
Local Abbreviation wz := (Z_to_bv 64).

Record request := {
  r : registers; sp : word; lo : Z; m : heap; a : Z; len : Z
}.

Definition query s := Build_input (a s) 0 [].
Definition start (segs : list Segment) (pc : Z) (s : request) :=
  let 'Regs ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc := r s in
  MS (mkR ra (sp s) gp tp t0 t1 t2 s0 s1
       (wz (a s)) (wz 0) (wz (len s))
       a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    F (wz pc) fc None (m s) (seg_rom segs).

Record layout := {
  area : Z -> Z -> region;
  admissible : heap -> Z -> Z -> Z -> Prop;
  execute : request -> machine_state -> Prop;
  post : request -> Z -> machine_state -> Prop
}.

Section Link.
Variable L : layout.
Definition writes s := area L (lo s) (bv_unsigned (sp s)).
Definition pre s := 0 <= a s < 2^64 /\
  admissible L (m s) (lo s) (bv_unsigned (sp s)) (len s).

Definition image : machine input Z :=
  {| state := request; before := m; scratch := writes;
     ready := fun s q => pre s /\ q = query s;
     borrow := fun _ _ => emp;
     returns := fun s v n => exists last, execute L s last /\
       post L s v last /\ ms_mem last = n |}.

Definition native := forall s, pre s -> exists last, execute L s last /\
  post L s (checksum (query s)) last.

Lemma lift :
  (forall s v last, post L s v last -> modifies (writes s) (m s) (ms_mem last)) ->
  native -> contract image.
Proof.
  intros Frame Run. apply introduce. intros s q [H ->] _.
  destruct (Run s H) as (last & E & R). exists (ms_mem last).
  split; [exists last; auto|exact (Frame _ _ _ R)].
Qed.

Lemma lower : contract image -> forall s, pre s ->
  exists last, execute L s last /\ post L s (checksum (query s)) last.
Proof.
  intros C s H. destruct (invoke image checksum C s (query s) (conj H eq_refl) (fun _ _ X => X) I)
    as (n & (last & E & R & _) & _).
  exists last. auto.
Qed.
End Link.

Ltac frame_short :=
  intros s v last H;
  destruct s as [[] stack low ram seed data]; hnf in H;
  repeat match type of H with
  | ex _ => destruct H as [? H]; hnf in H
  end;
  destruct H as [-> [M _]]; intros addr away;
  first [exact (M addr I) | exact (M addr (conj away I))].

Ltac ordinary segs pc trace invariant P :=
  refine ({| area := fun _ _ _ => False;
             admissible := fun mem _ _ n =>
               invariant segs mem /\ 0 <= n < 2^32 /\ n <> 1;
             execute := fun s => trace segs (start segs pc s);
             post := fun s v =>
               let 'Regs ra gp tp _ _ _ s0 s1 _ _ _ _ _ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ F fc := r s in
               P ra (sp s) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc v (m s) |}).

Ltac prove_ordinary null :=
  apply lift; [frame_short|];
  intros [[ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc] stack low ram seed n] [A [Inv [N Ne]]];
  exact (null ra stack gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc ram seed n A N Ne Inv).

Ltac lower_null L verified :=
  intros ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc ram a n A N Ne Inv;
  let args := constr:(Build_request
    (Regs ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc)
    sp 0 ram a n) in
  exact (lower L verified args (conj A (conj Inv (conj N Ne)))).
