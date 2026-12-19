(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: share the single-byte and null-call frame proofs. *)
(* Modified by Theorem Labs, 2026-12: borrow the byte and its range proof on the single-byte path. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Frame.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.Contracts.Adler Require Import Spec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.Contracts.Adler Require Import Event.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.Contracts.Framework Require Resource.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.Contracts.Checksum Require Access.
Import ListNotations.
Local Open Scope Z_scope.
Local Abbreviation wz := (Z_to_bv 64).

Inductive payload :=
| One (address octet : Z)
| Reset (len : Z).

Definition count arg := match arg with One _ _ => 1 | Reset n => n end.
Definition address arg := match arg with One p _ => p | Reset _ => 0 end.
Definition message arg := match arg with One _ c => [c] | Reset _ => [] end.

Record request := {
  r : registers; sp : word; lo : Z; m : heap; a : Z; arg : payload
}.

Definition query s := Build_input (a s) (address (arg s)) (message (arg s)).
Definition start (segs : list Segment) (pc : Z) (s : request) :=
  let 'Regs ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc := r s in
  MS (mkR ra (sp s) gp tp t0 t1 t2 s0 s1
       (wz (a s)) (wz (address (arg s))) (wz (count (arg s)))
       a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    F (wz pc) fc None (m s) (seg_rom segs).

Record layout := {
  image_rom : heap;
  area : Z -> Z -> region;
  admissible : heap -> Z -> Z -> payload -> Prop;
  execute : request -> machine_state -> Prop;
  post : request -> Z -> machine_state -> Prop
}.

Section Link.
Variable L : layout.
Definition writes s := area L (lo s) (bv_unsigned (sp s)).
Definition setup s := 0 <= a s < 2^64 /\
  admissible L (m s) (lo s) (bv_unsigned (sp s)) (arg s).

Definition reader : Access.layout :=
  {| Access.context := request; Access.memory := m; Access.writes := writes;
     Access.setup := fun s q => setup s /\ q = query s;
     Access.interpret := fun _ => Resource.direct (image_rom L);
     Access.result := fun s v n => exists last, execute L s last /\
       post L s v last /\ ms_mem last = n |}.
Definition image := Access.abi reader.
Definition pre s := setup s /\
  holds (Resource.footprint (Access.block reader s (query s))) (m s).

Definition native := forall s, pre s -> exists last, execute L s last /\
  post L s (checksum (query s)) last.

Lemma lift :
  (forall s v last, post L s v last -> modifies (writes s) (m s) (ms_mem last)) ->
  native -> contract image.
Proof.
  intros Frame Run. apply (Access.lift reader checksum). intros s q [H ->] B.
  destruct (Run s (conj H B)) as (last & E & R). exists (ms_mem last).
  split; [exists last; auto|exact (Frame _ _ _ R)].
Qed.

Lemma lower : contract image -> forall s, pre s ->
  apart (writes s) (span (query s)) ->
  exists last, execute L s last /\ post L s (checksum (query s)) last.
Proof.
  intros C s [H B] D. destruct (Access.run reader checksum C s (query s) (conj H eq_refl))
    as (n & (last & E & R & _) & _).
  - intros x A [X|X]; [exact (D x A X)|contradiction].
  - exact B.
  - exists last. auto.
Qed.
End Link.

Lemma one_range c : 0 <= c < 256 -> Forall (fun z => 0 <= z < 256) [c].
Proof. intro H. constructor; [exact H|constructor]. Qed.

Lemma empty_input rom ram :
  holds (Resource.footprint (Resource.points_to (Resource.direct rom) 0 [])) ram.
Proof.
  split; [split; [|constructor]|exact I].
  split; [lia|]. split; [cbn; lia|]. intros i I. inversion I.
Qed.

Lemma singleton s p c : arg s = One p c -> 0 < p ->
    checksum (query s) = OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts_any_exit.Z.DeflateLz.adler32_len1 (a s) c.
Proof.
  intros E P. unfold query, checksum. rewrite E. cbn [pointer address].
  rewrite (proj2 (Z.eqb_neq p 0) ltac:(lia)). reflexivity.
Qed.

Ltac frame_short :=
  intros s v last H;
  destruct s as [[] stack low ram seed data]; hnf in H;
  repeat match type of H with
  | ex _ => destruct H as [? H]; hnf in H
  end;
  destruct H as [-> [M _]]; intros addr away;
  first [exact (M addr I) | exact (M addr (conj away I))].

Ltac ordinary segs pc trace bytes_ok invariant P :=
  refine ({| image_rom := seg_rom segs; area := fun _ _ _ => False;
             admissible := fun mem _ _ payload =>
               invariant segs mem /\
               match payload with
               | One p c => 0 < p < 2^63
               | Reset n => 0 <= n < 2^32 /\ n <> 1
               end;
             execute := fun s => trace segs (start segs pc s);
             post := fun s v =>
               let 'Regs ra gp tp _ _ _ s0 s1 _ _ _ _ _ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ F fc := r s in
               P ra (sp s) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc v (m s) |}).

Ltac prove_ordinary one null :=
  apply lift; [frame_short|];
  intros [[ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc] stack low ram seed [p c|n]] [[A [Inv H]] Live];
  [ pose proof H as B; destruct Live as [[By Range] _]; pose proof (Forall_inv Range) as C;
    match goal with |- context [query ?s] => rewrite (singleton s p c eq_refl (proj1 B)) end;
    exact (one ra stack gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc ram seed p c A B C By Inv)
  | destruct H as [N Ne];
    exact (null ra stack gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc ram seed n A N Ne Inv) ].


Ltac lower_one L verified :=
  intros ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc ram a p c A B C By Inv;
  let args := constr:(Build_request
    (Regs ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc)
    sp 0 ram a (One p c)) in
  pose proof (lower L verified args (conj (conj A (conj Inv B)) (conj (conj By (one_range c C)) I))
    (fun _ H => False_rect _ H)) as K;
  rewrite (singleton args p c eq_refl (proj1 B)) in K; exact K.

Ltac lower_null L verified :=
  intros ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc ram a n A N Ne Inv;
  let args := constr:(Build_request
    (Regs ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc)
    sp 0 ram a (Reset n)) in
  exact (lower L verified args (conj (conj A (conj Inv (conj N Ne))) (empty_input _ _)) (fun _ H => False_rect _ H)).
