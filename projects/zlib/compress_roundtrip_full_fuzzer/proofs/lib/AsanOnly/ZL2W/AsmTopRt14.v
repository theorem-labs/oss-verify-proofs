(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Drv_rt_closed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM3InstStk Core.ZL2W.RtStkInst
  Core.ZL2W.RtCalleeClosed Core.ZL2W.RtCuSpec Core.ZL2W.RtCuSpecEq Core.ZL2W.RtU2Bytes Core.ZL2.C2Eq Asan.ZL2.Z2IH6S.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM3InstD Asan.ZL2W.RtU2BytesF.
Open Scope Z_scope.


(** the four uncompress2 equalities at the instance (                RtCuSpecEq over RtU2BytesF.u2_bytes) *)
Definition asm_eqs := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpecEq.cu_u2win_spec_eqs
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2W.RtU2BytesF.u2_bytes.

(* [14] two equalities at 1.4 (UW, CU) *)
Ltac asm_c2 := first [ exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.C2Eq.c2_eq4_rt | exact
  (proj1 asm_eqs) | exact (proj2 asm_eqs)
                     | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtStkInst.inst_CSTK |
                       exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtStkInst.inst_CSTKU ].

Section Top.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Theorem zlib2_rt_top_14 : forall fuel : nat, rmain_stmt (run_g
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.rt_prog_s
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec fuel)).
Proof.
  intros fuel.
  eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Drv_rt_closed.main_rt_closed
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec fuel
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtStkInst.cstk_inst
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtStkInst.hstk_inst
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtStkInst.fcstk_inst).
  - eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM3InstD.m3_inst_stmt_d
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec).
    + eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCalleeClosed.rt_bound_closed; asm_c2.
    + eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCalleeClosed.rt_compress2_closed;
      asm_c2.
    + eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCalleeClosed.rt_uncompress2_closed;
      asm_c2.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtStkInst.cstk_inst_fit.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtStkInst.hstk_inst_fit.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtStkInst.fcstk_inst_fit.
Qed.
End Top.
