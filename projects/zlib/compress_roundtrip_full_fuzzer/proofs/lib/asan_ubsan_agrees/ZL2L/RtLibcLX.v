(** * ZL2L.RtLibcLX — the harness's four C library callees memcmp / memset / memchr / memcpy at the round trip's
      instance environment RtEnvLX ([rt_env] / [rt_frame] / [rt_client],           's r2 b9d73140), as the shared
      contract texts state them (            ,           ;           s1: "the libc four (RtLibcC) into live at
      RtEnvLX").  NEW.

    - memcmp: RtM2Defs' [rt_memcmp_spec] (the harness's memcmp(..) != 0, bcmp at        );
    - memset: RtM2ZDefs' [rt_memset_spec] (run_init's memset at        , the zlib callee [ZMemset]);
    - memchr / memcpy: RtM2FileDefs' [rt_memchr_cspec] / [rt_memcpy_cspec] (M2-file;         /        ).
    Each is ZL2L/RtLibcC r2's generic theorem (proved over an abstract env / frame / client from [env_laws]) at
    ZL2L/RtEnvLaws' [rt_env_lawsS], which is [env_laws] at RtEnvLX r2 itself.  RtM2Defs' / RtM2ZDefs' texts are
    RtLibcC's word for word up to the entry and the stack budget's name, and RtM2FileDefs' two are RtLibcC's copies
    (                 ), so every proof is one application.  The stack budgets stay universally quantified: none of
    the four walks writes below sp. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts asan_ubsan_agrees.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.ZL2W.RtImage asan_ubsan_agrees.ZL2W.RtM2Defs asan_ubsan_agrees.ZL2W.RtM2ZDefs asan_ubsan_agrees.ZL2W.RtM2FileDefs asan_ubsan_agrees.ZL2W.RtEnvLX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2L Require Import RtEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2L Require RtLibcC.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** memcmp at RtEnvLX, any stack budget *)
Theorem rt_memcmp_okX : forall cstk : rt_callee -> Z, rt_memcmp_spec raddr rt_env rt_frame cstk.
Proof.
  intros cstk. exact (RtLibcC.rt_memcmp_ok_laws raddr rt_env rt_frame rt_client cstk rt_env_lawsS).
Qed.

(** memset at RtEnvLX, any stack budget ([rt_zcallee_pc ZMemset] is RtLibcC's [RT_MEMSET]) *)
Theorem rt_memset_okX : forall zstk : rt_zcallee -> Z, rt_memset_spec rt_env rt_frame rt_client zstk.
Proof.
  intros zstk. exact (RtLibcC.rt_memset_ok_laws raddr rt_env rt_frame rt_client (zstk ZMemset) rt_env_lawsS).
Qed.

(** memchr at RtEnvLX, any stack budget *)
Theorem rt_memchr_okX : forall stk : Z, RtM2FileDefs.rt_memchr_cspec raddr rt_env rt_frame stk.
Proof.
  intros stk. exact (RtLibcC.rt_memchr_ok_laws raddr rt_env rt_frame rt_client stk rt_env_lawsS).
Qed.

(** memcpy at RtEnvLX, any stack budget *)
Theorem rt_memcpy_okX : forall stk : Z, RtM2FileDefs.rt_memcpy_cspec raddr rt_env rt_frame stk.
Proof.
  intros stk. exact (RtLibcC.rt_memcpy_ok_laws raddr rt_env rt_frame rt_client stk rt_env_lawsS).
Qed.

End WithCeiling.
