(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Import Entry Link.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientStmtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientWrapAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Premises Width.

Section Link.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable resv : list (Z * Z).

Definition linked (default_impl : CompressClientStmtAU.compress_stmtSAE AI resv)
    (explicit_impl : CompressClientStmtAU.compress2_stmtSAE AI resv) :=
  bind (Combined.realize AI resv) (Combined.effect_verified AI resv default_impl explicit_impl).

Definition inner (run : CompressClientWrapAU.compress2z_stmtA AI resv) :
    binding (Combined.effects_at AI resv Width.SizeT) (Combined.image_at AI resv Width.SizeT).
Proof.
  refine (bind (Combined.realize_at AI resv Width.SizeT) (Combined.from_machine AI resv Width.SizeT _)).
  intros s Pre. destruct s as [key mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv].
  cbn [Combined.native_pre_at] in Pre.
  destruct Pre as (A & B & C & D & E & F & Choice).
  destruct key; [contradiction|].
  exact (run L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv A B C D E F).
Defined.

Theorem size_t (link : binding (Combined.effects_at AI resv Width.SizeT)
                               (Combined.image_at AI resv Width.SizeT)) :
    CompressClientWrapAU.compress2z_stmtA AI resv.
Proof.
  intros L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv.
  Premises.pack_premises_with_true ltac:(fun facts =>
    exact (Combined.lower_at AI resv Width.SizeT (callbacks link)
      (Combined.mk_call ExplicitLevel witness witness (fun _ => False) 0%nat
        L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv) facts)).
Qed.

Variable proof : binding (Combined.effects AI resv) (Combined.image AI resv).

Theorem compress2 : CompressClientStmtAU.compress2_stmtSAE AI resv.
Proof.
  intros L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv. intros.
  refine (Combined.lower AI resv (callbacks proof) (Combined.mk_call ExplicitLevel witness witness (fun _ => False) 0%nat
    L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv) _).
  cbn [Combined.native_pre Combined.native_pre_at]. discharge.
Qed.

Theorem compress : CompressClientStmtAU.compress_stmtSAE AI resv.
Proof.
  intros L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen inb junk errv. intros.
  refine (Combined.lower AI resv (callbacks proof) (Combined.mk_call (DefaultLevel a4) witness witness (fun _ => False) 0%nat
    L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen (-1)%Z inb junk errv) _).
  cbn [Combined.native_pre Combined.native_pre_at]. discharge.
Qed.
End Link.
