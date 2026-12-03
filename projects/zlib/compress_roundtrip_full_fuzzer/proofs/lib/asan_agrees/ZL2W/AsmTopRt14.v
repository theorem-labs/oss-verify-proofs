(** * ZL2W.AsmTopRt14 —                    (          s1): the        zlib 1.4 round-trip driver top, the 1.4 twin of
    ZL2W.AsmTopRt131 (laid in live as KI). Same glue over the 1.4 tree: unit-d's c2fam at 1.4 (RtCalleeClosed with
    premises C2EQ, UW, CU, CSTK, CSTKU: no u2win_eq0 / cu_eq0 at 1.4),        's        (RtCuSpecEq's two equalities,
    RtStkInst's 1.4 stacks),               's 1.4 RtMSpec (        ), C2Eq at 1.4 (unit-d).

    The 1.3.1 text follows, with its asm_eqs / asm_c2 cut to the two 1.4 equalities. *)
(** * (1.3.1 header) ZL2W.AsmTopRt131 —                    (          s2): the        1.3.1 round-trip driver top, ASSEMBLED from
    the pending packages (         's stages JX+KA, JY3, KB3, KC; unit-d c2fam r2;                       ,          ,
              ;                ), over a real-copy twin of live k1r.  NEW, NEVER LAID: glue only; every step is a
    package's own lemma.

    [zlib2_rt_top_131]: unit-d's main_rt_closed at the instance,               's cu_spec / u2win_spec (the Spec
    model's uncompress2) and RtStkInst's stacks:
    - m3_inst_stmt from           's RtM3InstD.m3_inst_stmt_d (RtM3InstStk's join with DEFLATE / DEFLATEF /
      INFLATE closed from the live arms);
    - its three remaining call contracts BOUND / COMPRESS2 / UNCOMPRESS2 from unit-d's RtCalleeClosed, with
      C2Eq.c2_eq4_rt (              ), RtCuSpecEq's four equalities over RtU2BytesF.u2_bytes (              , at
             's Z2IH6S.fresh_state), and RtStkInst's compress2 / uncompress2 stacks;
    - the three stack fits from RtStkInst.
    Whatever this file cannot discharge from a package stays a Section Hypothesis, named, so the planted       lists
    it. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Malloc Monad Stdio Prog.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Rnd.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Drv_rt_closed.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM3InstStk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCalleeClosed OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpecEq OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Bytes
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.C2Eq OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2IH6S.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM3InstD OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2BytesF.
Open Scope Z_scope.

(* kitfix4 alias stage: Module DC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Drv_rt_closed expanded *)
(* kitfix4 alias stage: Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module M3S := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM3InstStk expanded *)
(* kitfix4 alias stage: Module SKI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst expanded *)
(* kitfix4 alias stage: Module CC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCalleeClosed expanded *)
(* kitfix4 alias stage: Module CS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec expanded *)
(* kitfix4 alias stage: Module CSE := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpecEq expanded *)
(* kitfix4 alias stage: Module U2B := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Bytes expanded *)
(* kitfix4 alias stage: Module C2E := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.C2Eq expanded *)
(* kitfix4 alias stage: Module IH6S := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2IH6S expanded *)
(* kitfix4 alias stage: Module M3D := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM3InstD expanded *)
(* kitfix4 alias stage: Module U2F := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2BytesF expanded *)

(** the four uncompress2 equalities at the instance (                RtCuSpecEq over RtU2BytesF.u2_bytes) *)
Definition asm_eqs := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpecEq.cu_u2win_spec_eqs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2BytesF.u2_bytes.

(* [14] two equalities at 1.4 (UW, CU) *)
Ltac asm_c2 := first [ exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.C2Eq.c2_eq4_rt | exact (proj1 asm_eqs) | exact (proj2 asm_eqs)
                     | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.inst_CSTK | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.inst_CSTKU ].

Section Top.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Theorem zlib2_rt_top_14 : forall fuel : nat, rmain_stmt (run_g (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.rt_prog_s OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec.u2win_spec fuel)).
Proof.
  intros fuel.
  eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Drv_rt_closed.main_rt_closed OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec.u2win_spec fuel OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.cstk_inst OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.hstk_inst OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.fcstk_inst).
  - eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM3InstD.m3_inst_stmt_d OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec.u2win_spec).
    + eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCalleeClosed.rt_bound_closed; asm_c2.
    + eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCalleeClosed.rt_compress2_closed; asm_c2.
    + eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCalleeClosed.rt_uncompress2_closed; asm_c2.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.cstk_inst_fit.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.hstk_inst_fit.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.fcstk_inst_fit.
Qed.
End Top.
