(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require Import Null Shadow.

Definition image L (a : algorithm) := abi_for (L a Wide) Wide.

Ltac connect proof :=
  apply lift_for;
  intros [rng ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo v] [seed ptr bs]
    (MI & ST & L & K & G & SH & V & B & P & A & D & R & _ & E & RI & S) [[Data Range] Access];
  pose proof (conj Data (conj Range Access)) as BUF;
  change (v = Z.of_nat (length bs)) in E; subst v;
  let run := constr:(proof rng ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo seed ptr bs MI ST L K G) in
  first [exact (run SH V B P A D R BUF RI S)
        |exact (run (proj1 SH) (proj2 SH) V B P A D R BUF (proj1 RI) (proj2 RI) S)].


Ltac unpack proof :=
  intros rng ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo seed ptr bs;
  intros MI ST L K G; intros;
  refine (lower_for _ Wide _ proof
    (Build_call rng ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo (Z.of_nat (length bs)))
    (Build_input seed ptr bs) _ _);
  [repeat first [assumption|reflexivity|exact I|split]
  |match goal with
   | H : ?P _ _ ptr bs |- _ => destruct H as (X & N & M); exact (conj (conj X N) M)
   end].
