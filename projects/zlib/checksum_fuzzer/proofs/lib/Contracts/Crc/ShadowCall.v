(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Checksum Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Crc Require Import Spec.

Ltac lift_crc proof :=
  apply lift; intros [rng ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo v] [seed ptr bs];
  intros (MI & ST & L & K & G & [SH CK] & V & B & P & A & D & R & H & E & [RI RS] & S) [[Data Range] Access];
  pose proof (conj Data (conj Range Access)) as BUF;
  exact (proof rng ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo seed ptr v bs
           MI ST L K G SH CK V B P A D R H E BUF RI RS S).

Ltac recover L proof :=
  intros rng ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         t3 t4 t5 t6 fr fc m lo seed ptr v bs
         MI ST L0 K G SH CK V B P A D R H E BUF RI RS S;
  refine (lower L digest proof
    (Build_call rng ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 fr fc m lo v) (Build_input seed ptr bs) _ _);
  [repeat first [assumption | split] | destruct BUF as (Initial & Range & Grant); exact (conj (conj Initial Range) Grant)].
