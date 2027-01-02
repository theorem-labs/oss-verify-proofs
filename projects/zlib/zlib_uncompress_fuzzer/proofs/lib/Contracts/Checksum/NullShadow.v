(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Framework Require Scalar.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Checksum Require Import Shadow ScalarShadow Null.

Definition at_pc L pc := Build_layout (steps L) (segments L) pc (depth L)
  (got L) (shadow_base L) (image_range L).

Definition arguments L a s (_ : unit) :=
  a1 s = Z_to_bv 64 0 /\
  match a with
  | Adler32 => a2 s = Z_to_bv 64 0 /\ got L (ram s) /\ shadow_base L (ram s) /\ image_range L (access s)
  | Crc32 => True
  end.
Definition image L a := A.image L (arguments L a).

Ltac connect proof :=
  apply Scalar.lift; [apply A.frame|];
  intros [rng ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo raw]
    [] (MI & ST & L & K & S) [P Rest];
  let run := constr:(proof rng ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo MI ST L K) in
  first [destruct Rest as (Len & G & SH & RI); destruct (run G SH P Len RI S) as (ret & Steps & Post)
        |destruct (run P S) as (ret & Steps & Post)];
  do 2 eexists; split; [eassumption|split; [eassumption|reflexivity]].

Ltac unpack proof :=
  intros rng ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo MI ST L K;
  intros;
  destruct (Scalar.lower _ _ _ _ _ _ proof
    (Build_call rng ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo 0%Z)
    tt) as (n & ms & Steps & Post & _);
  [split; [exact MI|]; split; [exact ST|]; split; [exact L|]; split; assumption
  |repeat first [assumption|exact I|split]
  |eexists; split; eassumption].
