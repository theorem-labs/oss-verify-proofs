(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Uncompress Require Import Link.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Uncompress Require Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcStmtDP.

Section Link.
Context {rc : runConstT}.

Definition linked (by_value : ZcStmtDP.uncompress_stmtP)
    (by_pointer : ZcStmtDP.uncompress2_stmtP) :=
  bind (Plain.realize) (Plain.effect_verified by_value by_pointer).

Variable proof : binding (Plain.effects) (Plain.image).

Theorem uncompress2 : ZcStmtDP.uncompress2_stmtP.
Proof.
  intros d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo ab dst dlc src slc dlen inb junk errv. intros.
  refine (Plain.lower (callbacks proof) (Plain.mk_call witness
    d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo ab dst dlc src (Some slc) dlen inb junk errv) _).
  cbn [Plain.native_pre Plain.native_pre_at]. discharge.
Qed.

Theorem uncompress : ZcStmtDP.uncompress_stmtP.
Proof.
  intros d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo ab dst dlc src dlen inb junk errv. intros.
  refine (Plain.lower (callbacks proof) (Plain.mk_call witness
    d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo ab dst dlc src None dlen inb junk errv) _).
  cbn [Plain.native_pre Plain.native_pre_at]. discharge.
Qed.
End Link.
