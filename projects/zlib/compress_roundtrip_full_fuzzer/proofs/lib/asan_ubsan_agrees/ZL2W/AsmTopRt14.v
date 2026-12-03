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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Malloc Monad Stdio Prog.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Rnd.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Drv_rt_closed.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3InstStk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtStkInst
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCalleeClosed OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpecEq OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2Bytes
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.C2Eq OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.Z2IH6S.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3InstD OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2BytesF.
Open Scope Z_scope.

Module DC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Drv_rt_closed.
Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module M3S := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3InstStk.
Module SKI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtStkInst.
Module CC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCalleeClosed.
Module CS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.
Module CSE := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpecEq.
Module U2B := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2Bytes.
Module C2E := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.C2Eq.
Module IH6S := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.Z2IH6S.
Module M3D := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3InstD.
Module U2F := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2BytesF.

(** the four uncompress2 equalities at the instance (                RtCuSpecEq over RtU2BytesF.u2_bytes) *)
Definition asm_eqs := CSE.cu_u2win_spec_eqs U2F.u2_bytes.

(* [14] two equalities at 1.4 (UW, CU) *)
Ltac asm_c2 := first [ exact C2E.c2_eq4_rt | exact (proj1 asm_eqs) | exact (proj2 asm_eqs)
                     | exact SKI.inst_CSTK | exact SKI.inst_CSTKU ].

Section Top.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Theorem zlib2_rt_top_14 : forall fuel : nat, rmain_stmt (run_g (RMS.rt_prog_s CS.cu_spec CS.u2win_spec fuel)).
Proof.
  intros fuel.
  eapply (DC.main_rt_closed CS.cu_spec CS.u2win_spec fuel SKI.cstk_inst SKI.hstk_inst SKI.fcstk_inst).
  - eapply (M3D.m3_inst_stmt_d CS.cu_spec CS.u2win_spec).
    + eapply CC.rt_bound_closed; asm_c2.
    + eapply CC.rt_compress2_closed; asm_c2.
    + eapply CC.rt_uncompress2_closed; asm_c2.
  - exact SKI.cstk_inst_fit.
  - exact SKI.hstk_inst_fit.
  - exact SKI.fcstk_inst_fit.
Qed.
End Top.
