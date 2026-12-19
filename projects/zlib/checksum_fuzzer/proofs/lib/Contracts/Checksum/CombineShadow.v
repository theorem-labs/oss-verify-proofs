(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import MState Mem Cells Step Frame Arr Bytes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Framework Require Import Spatial Scalar.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Checksum Require Import Shadow ScalarShadow CombineABI.
Open Scope Z_scope.

Definition args op s := arguments op (a0 s) (a1 s) (a2 s).

Ltac connect_leaf proof :=
  apply Scalar.lift; [intros s r n _ [-> _] x _; reflexivity|];
  intros [rng0 ra0 sp0 gp0 tp0 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo raw] [x y z] Valid (U & V & W & X & Y & Rest);
  exists m; split; [reflexivity|];
  let run := constr:(proof rng0 ra0 sp0 gp0 tp0 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m x y z) in
  first [exact (run (proj1 Valid) U V W X Y Rest (proj2 Valid))
        |exact (run U V W X Y (proj1 Rest) (proj2 Rest))].

Ltac connect_stack proof :=
  apply Scalar.lift; [apply A.frame|];
  intros [rng0 ra0 sp0 gp0 tp0 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo raw] [x y z] (MI & ST & B & K & S) (G & SH & CK & Args & RI & RS);
  let run := constr:(proof rng0 ra0 sp0 gp0 tp0 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo) in
  first [destruct Args as (U & V & W & X & Y & Z);
         destruct (run x y z MI ST B K G SH CK U V W X Y Z RI RS S) as (ret & Steps & Post)
        |destruct Args as (U & Z);
         destruct (run z MI ST B K G SH CK U Z RI RS S) as (ret & Steps & Post)];
  do 2 eexists; split; [eassumption|split; [eassumption|reflexivity]].

Ltac recover verified op s q :=
  intros;
  destruct (Scalar.lower _ _ _ _ _ _ (verified op) s q) as (n & Run);
  [repeat first [assumption|exact I|split]
  |repeat first [assumption|split]
  |first [exact (proj2 Run) | destruct Run as (ms & E & Post & _); exists ms; exact (conj E Post)]].

Ltac unpack_adler verified :=
  intros rng0 ra0 sp0 gp0 tp0 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m x y z;
  recover verified Adler (Build_call rng0 ra0 sp0 gp0 tp0 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m 0 0) (Build_request x y z).

Ltac unpack_crc verified :=
  intros rng0 ra0 sp0 gp0 tp0 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo x y z;
  recover verified Crc (Build_call rng0 ra0 sp0 gp0 tp0 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo 0) (Build_request x y z).

Ltac unpack_generate verified :=
  intros rng0 ra0 sp0 gp0 tp0 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo z;
  recover verified Generate (Build_call rng0 ra0 sp0 gp0 tp0 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo 0) (Build_request 0 0 z).

Ltac unpack_apply_op verified :=
  intros rng0 ra0 sp0 gp0 tp0 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m x y z;
  recover verified ApplyOp (Build_call rng0 ra0 sp0 gp0 tp0 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m 0 0) (Build_request x y z).
