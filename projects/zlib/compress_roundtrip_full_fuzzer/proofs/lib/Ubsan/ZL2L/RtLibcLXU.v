(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* p2u-reloc (       ): ZL2L/RtLibcLX.v                                  -> ZL2L/RtLibcLXU.v; code numerals relocated to RtImageU (comments keep the plain values) *)
(** * ZL2L.RtLibcLXU — the harness's four C library callees memcmp / memset / memchr / memcpy at the round trip's
      instance environment RtEnvLXU ([rt_env] / [rt_frame] / [rt_client],           's r2 b9d73140), as the shared
      contract texts state them (            ,           ;           s1: "the libc four (RtLibcCU) into live at
      RtEnvLXU").  NEW.

    - memcmp: RtM2UDefs' [rt_memcmp_spec] (the harness's memcmp(..) != 0, bcmp at        );
    - memset: RtM2UZDefs' [rt_memset_spec] (run_init's memset at        , the zlib callee [ZMemset]);
    - memchr / memcpy: RtM2UFileDefs' [rt_memchr_cspec] / [rt_memcpy_cspec] (M2-file;         /        ).
    Each is ZL2L/RtLibcCU r2's generic theorem (proved over an abstract env / frame / client from [env_laws]) at
    ZL2L/RtEnvLawsU' [rt_env_lawsS], which is [env_laws] at RtEnvLXU r2 itself.  RtM2UDefs' / RtM2UZDefs' texts are
    RtLibcCU's word for word up to the entry and the stack budget's name, and RtM2UFileDefs' two are RtLibcCU's copies
    (                 ), so every proof is one application.  The stack budgets stay universally quantified: none of
    the four walks writes below sp. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.Exec ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtM2UZDefs Ubsan.ZL2W.RtM2UFileDefs Ubsan.ZL2W.RtEnvLXU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.ZL2L.RtEnvLawsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2L.RtLibcCU.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** memcmp at RtEnvLXU, any stack budget *)
Theorem rt_memcmp_okX : forall cstk : rt_callee -> Z, rt_memcmp_spec raddr rt_env rt_frame cstk.
Proof.
  intros cstk. exact (RtLibcCU.rt_memcmp_ok_laws raddr rt_env rt_frame rt_client cstk rt_env_lawsS).
Qed.

(** memset at RtEnvLXU, any stack budget ([rt_zcallee_pc ZMemset] is RtLibcCU's [RT_MEMSET]) *)
Theorem rt_memset_okX : forall zstk : rt_zcallee -> Z, rt_memset_spec rt_env rt_frame rt_client zstk.
Proof.
  intros zstk. exact (RtLibcCU.rt_memset_ok_laws raddr rt_env rt_frame rt_client (zstk ZMemset) rt_env_lawsS).
Qed.

(** memchr at RtEnvLXU, any stack budget *)
Theorem rt_memchr_okX : forall stk : Z, RtM2UFileDefs.rt_memchr_cspec raddr rt_env rt_frame stk.
Proof.
  intros stk. exact (RtLibcCU.rt_memchr_ok_laws raddr rt_env rt_frame rt_client stk rt_env_lawsS).
Qed.

(** memcpy at RtEnvLXU, any stack budget *)
Theorem rt_memcpy_okX : forall stk : Z, RtM2UFileDefs.rt_memcpy_cspec raddr rt_env rt_frame stk.
Proof.
  intros stk. exact (RtLibcCU.rt_memcpy_ok_laws raddr rt_env rt_frame rt_client stk rt_env_lawsS).
Qed.

End WithCeiling.
