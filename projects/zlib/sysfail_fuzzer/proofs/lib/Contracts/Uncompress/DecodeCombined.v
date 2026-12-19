(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Uncompress Require Import Link.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Uncompress Require Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressClientSigAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressClientWrapAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Width.

Section Link.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable resv : list (Z * Z).
Variable inflate : (word -> option byte) -> Prop.

Definition linked (by_value : UncompressClientSigAU.uncompress_stmtSAE AI resv inflate)
    (by_pointer : UncompressClientSigAU.uncompress2_stmtSAE AI resv inflate) :=
  bind (Combined.realize AI resv inflate) (Combined.effect_verified AI resv inflate by_value by_pointer).

Definition inner (run : UncompressClientWrapAU.uncompress2z_stmtA AI resv inflate) :
    binding (Combined.effects_at AI resv inflate Width.SizeT)
            (Combined.image_at AI resv inflate Width.SizeT).
Proof.
  refine (bind (Combined.realize_at AI resv inflate Width.SizeT)
               (Combined.from_machine AI resv inflate Width.SizeT _)).
  intros s Pre. destruct s as [mo ph al bu L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk errv].
  cbn [Combined.native_pre_at Width.select] in Pre.
  destruct Pre as (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H15 & H16 & H17 & H19 & H20 & H21 & H22 & H23 & H27 & H28 & H29 & H31 & H32 & H33 & H35 & H36 & H37 & H39 & H40 & H41 & Extra).
  destruct slc as [slc|]; [|contradiction].
  destruct Extra as (H12 & H13 & H14 & H18 & H24 & H25 & H26 & H30 & H34 & H38).
  exact (run L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk errv H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H40 H41).
Defined.

Theorem size_t (link : binding (Combined.effects_at AI resv inflate Width.SizeT)
                               (Combined.image_at AI resv inflate Width.SizeT)) :
    UncompressClientWrapAU.uncompress2z_stmtA AI resv inflate.
Proof.
  intros L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk errv. intros.
  refine (Combined.lower_at AI resv inflate Width.SizeT (callbacks link)
    (Combined.mk_call witness witness (fun _ => False) 0%nat
      L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src (Some slc) dlen inb junk errv) _).
  cbn [Combined.native_pre_at Width.select]. discharge.
Qed.

Variable proof : binding (Combined.effects AI resv inflate) (Combined.image AI resv inflate).

Theorem uncompress2 : UncompressClientSigAU.uncompress2_stmtSAE AI resv inflate.
Proof.
  intros L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk errv. intros.
  refine (Combined.lower AI resv inflate (callbacks proof) (Combined.mk_call witness witness (fun _ => False) 0%nat
    L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src (Some slc) dlen inb junk errv) _).
  cbn [Combined.native_pre Combined.native_pre_at]. discharge.
Qed.

Theorem uncompress : UncompressClientSigAU.uncompress_stmtSAE AI resv inflate.
Proof.
  intros L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src dlen inb junk errv. intros.
  refine (Combined.lower AI resv inflate (callbacks proof) (Combined.mk_call witness witness (fun _ => False) 0%nat
    L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo dst dlc src None dlen inb junk errv) _).
  cbn [Combined.native_pre Combined.native_pre_at]. discharge.
Qed.
End Link.
