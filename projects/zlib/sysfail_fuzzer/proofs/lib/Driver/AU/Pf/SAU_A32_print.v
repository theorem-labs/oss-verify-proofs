(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A32_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import LiteralDataAU.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module PL := Printf_model.
Definition stat_wordsSA (s : sysS) :=
  let k := fun i => wz (TrampSysStmt.sx32z (sysm_calls s i)) in
  [wz (sysm_file_present s); wz (sysm_file_size s); wz (sysm_file_digest s); wz (sysm_nfds s);
   k 0; k 1; k 2; k 3; k 4; k 5].
Definition stat_argsSA (s : sysS) :=
  let k := fun i => PL.PA_u (sysm_calls s i) in
  [PL.PA_i (sysm_file_present s); PL.PA_lu (sysm_file_size s); PL.PA_lu (sysm_file_digest s); PL.PA_i (sysm_nfds s);
   k 0; k 1; k 2; k 3; k 4; k 5].
Definition stat_textSA (s : sysS) :=
  S_A32_proof.stat_lineS (sysm_file_present s) (sysm_file_size s) (sysm_file_digest s) (sysm_nfds s)
    (sysm_calls s 0) (sysm_calls s 1) (sysm_calls s 2) (sysm_calls s 3) (sysm_calls s 4) (sysm_calls s 5).

Lemma stat_note_inputSA : forall s, sys_wf s ->
  (literal_check AddrAUS.d___str__86 (removelast S_A32_proof.FMT_statS) && (last S_A32_proof.FMT_statS 1 =? 0) && PL.pass1_ok S_A32_proof.FMT_statS)%bool = true /\
  A_nsiteS.args_staticA (stat_wordsSA s) (stat_argsSA s) /\
  Printf_lines.renders S_A32_proof.FMT_statS (stat_argsSA s) (stat_textSA s) /\
  PL.fp_calls (length S_A32_proof.FMT_statS) S_A32_proof.FMT_statS (stat_argsSA s) = [] /\
  1 <= zlength (stat_textSA s) <= 239 /\ Forall (fun ch => 0 <= ch < 256) (stat_textSA s).
Proof.
  intros s W. pose proof (S_A32_proof.present_range s). pose proof (S_A32_proof.size_range s W).
  pose proof (S_A32_proof.digest_range s). pose proof (S_A32_proof.nfds_range s).
  assert (C : forall k, 0 <= sysm_calls s k < 2^32) by (intros; apply S_A32_proof.calls_range; exact W).
  split; [vm_compute; reflexivity|]. split.
  - unfold stat_wordsSA, stat_argsSA. cbn [A_nsiteS.args_staticA].
    split; [apply S_A32_proof.arg_i_ok; lia|]. split; [apply S_A32_proof.arg_lu_ok; assumption|].
    split; [apply S_A32_proof.arg_lu_ok; assumption|]. split; [apply S_A32_proof.arg_i_ok; lia|].
    do 6 (split; [apply S_A32_proof.arg_u_ok; apply C|]). exact I.
  - unfold stat_argsSA, stat_textSA. split; [apply S_A32_proof.line_statS; first [apply C|lia]|].
    split; [reflexivity|]. split; [apply S_A32_proof.stat_lineS_len; first [apply C|lia] | apply S_A32_proof.stat_lineS_bytes].
Qed.

Lemma stat_note_frameSA : forall d line, d_pc d <= d_fe d -> 0 <= zlength line <= 239 ->
  arm_frame d (A_nsiteS.vnote_dA true line d).
Proof.
  intros d line PC NN. unfold A_nsiteS.vnote_dA.
  destruct d; cbn -[Z.ltb Z.add DslBytes.fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.ltb Z.add DslBytes.fnv_fold zlength];
    [idtac|destruct (Z.ltb_spec 262144 (d_out_written + zlength line))];
    constructor; cbn -[Z.add DslBytes.fnv_fold zlength]; unfold ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX;
    first [reflexivity | lia | exists []; reflexivity | eexists [_]; reflexivity].
Qed.

Lemma stat_modelSA {rc : runConstT} : forall RESV zstepS kd ki kg,
  zstepS 32%N = @SysArmsS.op_sys_stat ModelA.PStateA AsanCtrl.aptr ModelA.psa_so ModelA.set_so_psa ->
  forall d s, sysm_file_size (DslZlibS.zt_sys (d_t d)) <= FILE_MAX ->
    DslZlibDS.z_stepS (ModelA.amallocD RESV) ModelA.psa_so ModelA.set_so_psa zstepS kd ki kg 32%N d s =
    bindD (DslZlibDS.znote (ptr:=AsanCtrl.aptr) ModelA.psa_so ModelA.set_so_psa (stat_textSA (DslZlibS.zt_sys (d_t d))))
      (fun _ => retD 0) d s.
Proof.
  intros RESV zstepS kd ki kg Z32SA d s CAP. unfold DslZlibDS.z_stepS.
  change (32 =? 27)%N with false. change (28 <=? 32)%N with true.
  cbv beta iota zeta delta [DslMonad.bindD DslPrimD.tget DslMonad.pureD Monad.mret Monad.mbind ITree.ebind ITree.bind fst snd].
  rewrite (proj2 (Z.ltb_ge _ _) CAP), Z32SA. reflexivity.
Qed.
