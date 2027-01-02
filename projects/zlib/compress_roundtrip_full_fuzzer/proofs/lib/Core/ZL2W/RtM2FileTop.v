(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2FileTop — M2-file at           's cut (g-residue,           ): [RtM3.m2_file_stmt] (RtM3 r1
      248f4435), from [RtM2File.m2_file_front], over RtMProg r2 (dd535e11, the C's file-loop counters mod 2^64).

    The Section hypotheses are RtM2File's, word for word: the callee contracts (RtM2Defs' malloc / free,
                's RtLibcC r2 memchr / memcpy, RtM2FileDefs' open / read / close, RtM2MemDefs' run_init /
    stream_done, run_end at RT_ES until RtM2MemDefs s8,           's file-mode deflate_step f20f29cb at M2-file's
    comparison invariant), the run core's laws (RCX / RCE / ROE; RCC, proved at the instance as
    RtM2RunCall.rcore_c_call) and the world's (env_laws and the client / frame / owned-block laws).

    r2 (          , the re-cut over           's M2 contracts r6): run_init at [rt_run_init_spec .. obb] and run_end
    at [rt_run_end_spec] (RtM3's own), deflate_step at RtM2DStepFileDefs r6 with ebuf the comparison's block, fcmp
    from RtM2FileDefs r3; RtM3's m2_file_stmt now carries [iflush_ok pl].
    r3 (          ): over           's      (RtM3           no obb, m2_file_stmt without N + 1 < 2^32) and the
    widened rt_malloc_spec (RtM2Defs         ,           (a)). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.StrFun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2FileDefs
  Core.ZL2W.RtM2DStepFileDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM3 Core.ZL2W.RtM2File.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImage.rt_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section Top.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable fcstk : Z.
Variable rcore : mrun z -> St -> mem -> Z -> Z -> Prop.
Variable rown : mrun z -> list (ptr * Z).
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.
Hypothesis L_fdrop : forall c s s' m m' sp X, frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  frame c s s' m m' sp [].
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_cown : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  env c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> client c s fp A n.
Hypothesis RCX : rcore_xport z addr rcore rown.
Hypothesis RCC : forall c r s s' m m' sp X R PL,
  rcore r s m R PL -> frame c s s' m m' sp X -> client c s sp R RT_ES ->
  disjoint_from X R RT_ES -> keeps psegs (fp_of addr (rown r)) m m' ->
  rcore r s' m' R PL.
Hypothesis RCE : rcore_es z rcore.
Hypothesis ROE : rown_es z rown.
Hypothesis MALLOC : rt_malloc_spec e addr env frame cstk.
Hypothesis FREE : rt_free_spec e addr env frame cstk.
Hypothesis MEMCHR : rt_memchr_cspec addr env frame fcstk.
Hypothesis MEMCPY : rt_memcpy_cspec addr env frame fcstk.
Hypothesis OPEN : rt_open_spec e addr env frame (fun _ => fcstk).
Hypothesis READ : rt_read_spec e addr env frame (fun _ => fcstk).
Hypothesis CLOSE : rt_close_spec e addr env frame (fun _ => fcstk).
Hypothesis FSTAT : rt_fstat_spec e addr env frame client (fun _ => fcstk).
Hypothesis MEMCMP : rt_memcmp_spec addr env frame cstk.
Variable EA : Z.
Hypothesis GETCWD : rt_getcwd_spec e addr env frame client (fun _ => fcstk) EA.
Hypothesis ERRNO : rt_errno_spec addr env frame (fun _ => fcstk) EA.
Hypothesis RUNINIT : rt_run_init_spec e z addr env frame client hstk rcore rown.
Hypothesis SDONE : rt_stream_done_spec e z addr env frame hstk rcore rown.
(* r-R (          ,           ;           s1): L_owr left this Section (false at the round-trip instance; unused by
   m2_file since RtM2File's (R)) *)
Hypothesis RUNEND : rt_run_end_spec e z env frame client hstk rcore rown.
Hypothesis DSTEPF : forall (fd : Z) (eb : ptr),
  rt_deflate_step_file_spec e z addr env frame client hstk rcore rown (RtM2FileDefs.fcmp z addr fd eb)
    [(eb, RT_PIECE_MAX)].

(** M2-file:           's cut, word for word. *)
Theorem m2_file : RtM3.m2_file_stmt e z env frame client cstk hstk fcstk.
Proof.
  unfold RtM3.m2_file_stmt. intros.
  eapply (RtM2File.m2_file_front e z addr env frame client cstk hstk fcstk rcore rown); eassumption.
Qed.

End Top.
