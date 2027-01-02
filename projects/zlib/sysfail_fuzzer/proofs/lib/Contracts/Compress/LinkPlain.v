(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Import Entry Link.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcStmtDP.

Section Link.
Context {rc : runConstT}.

Definition linked (default_impl : ZcStmtDP.compress_stmtP)
    (explicit_impl : ZcStmtDP.compress2_stmtP) :=
  bind (Plain.realize) (Plain.effect_verified default_impl explicit_impl).

Variable proof : binding (Plain.effects) (Plain.image).

Theorem compress2 : ZcStmtDP.compress2_stmtP.
Proof.
  intros d st LB m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo ab dst dlc src dlen level inb junk errv. intros.
  refine (Plain.lower (callbacks proof) (Plain.mk_call ExplicitLevel witness
    d st LB m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo ab dst dlc src dlen level inb junk errv) _).
  cbn [Plain.native_pre Plain.native_pre_at]. discharge.
Qed.

Theorem compress : ZcStmtDP.compress_stmtP.
Proof.
  intros d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo ab dst dlc src dlen inb junk errv. intros.
  refine (Plain.lower (callbacks proof) (Plain.mk_call (DefaultLevel a4) witness
    d st LB m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo ab dst dlc src dlen (-1)%Z inb junk errv) _).
  cbn [Plain.native_pre Plain.native_pre_at]. discharge.
Qed.
End Link.
