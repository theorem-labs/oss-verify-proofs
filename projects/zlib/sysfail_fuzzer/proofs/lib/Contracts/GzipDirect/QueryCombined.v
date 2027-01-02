(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DirectBindingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipDirect Require Spec Combined.

Section Link.
Context {rc : runConstT} (resv : list (Z * Z)) (depth : Z).
Lemma verified p g d st : (0 < depth)%Z ->
  (GzqS.gzdirect_looks g = true -> DirectBindingAU.look_at resv depth p g d st) ->
  GzipDirect.Spec.contract (GzipDirect.Combined.selected resv depth (fun _ _ => True) p g d st).
Proof.
  intros Positive Read. apply GzipDirect.Combined.verify.
  intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m LB LBL FK _.
  exact (DirectBindingAU.selected_at resv depth p g d st Positive Read
    L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m LB LBL FK).
Qed.
End Link.
