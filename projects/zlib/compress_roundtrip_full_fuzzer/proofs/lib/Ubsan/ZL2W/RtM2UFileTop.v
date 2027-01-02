(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2UFileTop — M2-file on the UBSan image at RtM3U's cut (       ,           ; the UBSan twin of
      g-residue's RtM2FileTop r2 e9d9bb65): [RtM3U.m2u_file_stmt], from [RtM2UFile.m2u_file_front], whose statement is
      that cut's body word for word.

    The Section hypotheses are RtM2UFile's, word for word: the callee contracts (RtM2UDefs' malloc / free,
    RtM2UFileDefs' memchr / memcpy / open / read / close at the UBSan entries, RtM2UMemDefs' run_init / stream_done /
    run_end, the UBSan file-mode deflate_step RtM2UDStepFileDefs at M2-file's comparison invariant), the run core's
    laws (RCX / RCE / ROE, RCC) and the world's (env_laws and the client / frame / owned-block laws). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtM2UMemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.ZL2W.RtM2UFileDefs
  Ubsan.ZL2W.RtM2UDStepFileDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtM3U Ubsan.ZL2W.RtM2UFile.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section TopU.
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
(*          (          ,              A2): the v6 file pass's fstat / bcmp / getcwd / errno contracts (as the plain
   twin RtM2FileTop v6), and UBSan's errno pointer checks (EA_OK: RtM2UFile's F5r / F5m) *)
Hypothesis FSTAT : rt_fstat_spec e addr env frame client (fun _ => fcstk).
Hypothesis MEMCMP : rt_memcmp_spec addr env frame cstk.
Variable EA : Z.
Hypothesis GETCWD : rt_getcwd_spec e addr env frame client (fun _ => fcstk) EA.
Hypothesis ERRNO : rt_errno_spec addr env frame (fun _ => fcstk) EA.
Hypothesis EA_OK : 0 < EA /\ EA mod 4 = 0.
Hypothesis RUNINIT : rt_run_init_spec e z addr env frame client hstk rcore rown.
Hypothesis SDONE : rt_stream_done_spec e z addr env frame hstk rcore rown.
(* r-R (          ,           ;           s1): L_owr left this Section (false at the round-trip instance; unused by
   m2_file since RtM2File's (R)) *)
Hypothesis RUNEND : rt_run_end_spec e z env frame client hstk rcore rown.
Hypothesis DSTEPF : forall (fd : Z) (eb : ptr),
  rt_deflate_step_file_spec e z addr env frame client hstk rcore rown (RtM2UFileDefs.fcmp z addr fd eb)
    [(eb, RT_PIECE_MAX)].

(** M2-file on the UBSan image: RtM3U's cut, word for word. *)
Theorem m2u_file : RtM3U.m2u_file_stmt e z env frame client cstk hstk fcstk.
Proof.
  unfold RtM3U.m2u_file_stmt. intros.
  eapply (RtM2UFile.m2u_file_front e z addr env frame client cstk hstk fcstk rcore rown); eassumption.
Qed.

End TopU.
