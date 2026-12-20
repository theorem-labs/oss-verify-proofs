(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: interpret the I_asan_memset interface with the copy runtime and buffer frame. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Arr Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Memory Require Import Fill Instrumented.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Memory Require Spec.
Import ListNotations.
Open Scope Z_scope.

Definition size (s : args) := Z.to_nat (bv_unsigned (a2 s)).
Definition request (s : args) := fill (Z_to_bv 8 (bv_unsigned (a1 s) mod 256)) (size s).

Section Image.
Variable L : runtime.
Let ss := segments L.

Definition pre (s : args) :=
  let m := mem s in let r := access s in let top := bv_unsigned (sp s) in
  let d := bv_unsigned (a0 s) in let n := bv_unsigned (a2 s) in
  mem_inv ss m /\ stk ss m (lo s) top /\ lo s <= top - depth L /\ KHIGH <= lo s /\
  globals L m /\ rw_cells ss m d [CB (Z.to_nat n) (junk s)] /\
  (d + n <= lo s \/ top <= d) /\ app_blk d (d+n) /\ unpoisoned m d (d+n) /\
  n <= 2^40 /\ band d n (dl s) (dh s) /\ wr_at ss m (shad (dl s)) (shad (dh s) - shad (dl s)) /\
  readable L r /\ rng r (lo s) (top - lo s) /\ rng r d n /\
  rng r (shad (dl s)) (shad (dh s) - shad (dl s)).

Definition post s bs := finish L s (fun m' =>
  rw_cells ss m' (bv_unsigned (a0 s)) [CB (size s) bs]).
Definition ret s bs out :=
  exists ms, steps L ss (access s) (start L s) ms /\ post s bs ms /\ ms_mem ms = out.
Definition instrumented := Fill.Build_layout ss args mem a0 size (stack L)
  (fun s q => request s = q /\ pre s) ret.
Definition native := forall s, pre s ->
  exists ms, steps L ss (access s) (start L s) ms /\ post s (output (request s)) ms.

Lemma lift : native -> Fill.contract instrumented.
Proof.
  intros H. apply Fill.provide. intros s q [_ [<- Ready]] _.
  destruct (H s Ready) as (ms & Run & P).
  exists (ms_mem ms). split.
  - exists ms. exact (conj Run (conj P eq_refl)).
  - destruct P as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
                   out & -> & W & _ & _ & _ & [[_ B] _]).
    split.
    + apply read_array.
      change (bytes_at ss out (bv_unsigned (a0 s)) (output (request s) ++ [])) in B.
      now rewrite app_nil_r in B.
    + intros x X. apply W. split.
      * intros A. apply X. right. exact A.
      * split; [|exact I]. intros A. apply X. left.
        change (Spec.span (a0 s) (Z.of_nat (size s)) x).
        unfold size. rewrite Z2Nat.id; [exact A|apply bv_unsigned_in_range].
Qed.

Lemma lower : Fill.contract instrumented -> native.
Proof.
  intros C s Ready.
  destruct (Fill.invoke instrumented C s (request s)) as (n & (ms & Run & P & _) & _).
  - split; [reflexivity|exact (conj eq_refl Ready)].
  - change (Z.of_nat (size s) < 2^64). unfold size.
    rewrite Z2Nat.id; apply bv_unsigned_in_range.
  - exists ms. exact (conj Run P).
Qed.
End Image.

Ltac connect proof :=
  apply lift;
  intros [R ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3'
          s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6' F c m l old l1 h1 l2 h2]
         (MI & ST & LO & KH & (G1 & G2 & G3 & G4 & G5 & G6) & Write &
          D & BD & UD & Max & B & WD & RI & RT & RD & Y);
  exact (proof R ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3'
          s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6' F c m l old l2 h2
          MI ST LO KH G1 G2 G3 G4 G5 G6 Write D BD UD Max B WD RI RT RD Y).

Ltac expose :=
  cbv beta iota zeta delta [pre post request size output value count];
  Instrumented.expose.
