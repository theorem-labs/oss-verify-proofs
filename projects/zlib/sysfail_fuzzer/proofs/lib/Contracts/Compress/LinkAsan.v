(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Import Entry Link.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcStmtSAE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcC2WrapE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Premises Width.

Section Link.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable resv : list (Z * Z).

Definition linked (default_impl : ZcStmtSAE.compress_stmtSAE AI resv)
    (explicit_impl : ZcStmtSAE.compress2_stmtSAE AI resv) :=
  bind (Asan.realize AI resv) (Asan.effect_verified AI resv default_impl explicit_impl).

Definition inner (run : ZcC2WrapE.compress2z_stmtA AI resv) :
    binding (Asan.effects_at AI resv Width.SizeT) (Asan.image_at AI resv Width.SizeT).
Proof.
  refine (bind (Asan.realize_at AI resv Width.SizeT) (Asan.from_machine AI resv Width.SizeT _)).
  intros s Pre. destruct s as [key mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv].
  cbn [Asan.native_pre_at] in Pre.
  destruct Pre as (A & B & C & D & E & F & Choice).
  destruct key; [contradiction|].
  exact (run L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv A B C D E F).
Defined.

Theorem size_t (link : binding (Asan.effects_at AI resv Width.SizeT)
                               (Asan.image_at AI resv Width.SizeT)) :
    ZcC2WrapE.compress2z_stmtA AI resv.
Proof.
  intros L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv.
  Premises.pack_premises_with_true ltac:(fun facts =>
    exact (Asan.lower_at AI resv Width.SizeT (callbacks link)
      (Asan.mk_call ExplicitLevel witness witness (fun _ => False) 0%nat
        L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv) facts)).
Qed.

Variable proof : binding (Asan.effects AI resv) (Asan.image AI resv).

Theorem compress2 : ZcStmtSAE.compress2_stmtSAE AI resv.
Proof.
  intros L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv. intros.
  refine (Asan.lower AI resv (callbacks proof) (Asan.mk_call ExplicitLevel witness witness (fun _ => False) 0%nat
    L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv) _).
  cbn [Asan.native_pre Asan.native_pre_at]. discharge.
Qed.

Theorem compress : ZcStmtSAE.compress_stmtSAE AI resv.
Proof.
  intros L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen inb junk errv. intros.
  refine (Asan.lower AI resv (callbacks proof) (Asan.mk_call (DefaultLevel a4) witness witness (fun _ => False) 0%nat
    L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen (-1)%Z inb junk errv) _).
  cbn [Asan.native_pre Asan.native_pre_at]. discharge.
Qed.
End Link.
