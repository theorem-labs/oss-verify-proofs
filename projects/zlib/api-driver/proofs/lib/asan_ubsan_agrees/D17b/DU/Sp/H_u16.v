(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]





 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Definition u16_fun (fe : Z) (payload : list byte) (pc0 : Z) : Z * Z :=
  let '(a, pc1) := obyte fe payload pc0 in
  let '(b, pc2) := obyte fe payload pc1 in
  (a + 256 * b, pc2).
Definition u16_val (v : vmc) (payload : list byte) : Z := fst (u16_fun (mv_frame_end v) payload (mv_pc v)).
Definition u16_pc (v : vmc) (payload : list byte) : Z := snd (u16_fun (mv_frame_end v) payload (mv_pc v)).

Lemma u16_bounds : forall fe payload pc0, pc0 <= fe ->
  0 <= fst (u16_fun fe payload pc0) < 2^16 /\ pc0 <= snd (u16_fun fe payload pc0) <= fe.
Proof.
  intros fe payload pc0 H0. unfold u16_fun.
  pose proof (obyte_range fe payload pc0 H0) as [R1 P1]. destruct (obyte fe payload pc0) as [a pc1]; cbn [fst snd] in R1, P1.
  pose proof (obyte_range fe payload pc1 ltac:(lia)) as [R2 P2]. destruct (obyte fe payload pc1) as [b pc2]; cbn [fst snd] in R2, P2.
  cbn [fst snd]. lia.
Qed.

Lemma u16_wf : forall v payload, vmc_wf v -> mv_pc v <= mv_frame_end v -> vmc_wf (set_pc v (u16_pc v payload)).
Proof.
  intros v payload WF LE. pose proof (wf_frame_end v WF) as R. unfold zu64 in R.
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [_ B]. unfold u16_pc.
  set (q := snd (u16_fun (mv_frame_end v) payload (mv_pc v))) in *.
  destruct WF; split; vmcbn; try assumption; unfold zu64 in *; lia.
Qed.

Lemma u16_pre_next : forall vA v payload, u8_pre vA v payload -> u8_pre vA (set_pc v (u16_pc v payload)) payload.
Proof.
  intros vA v payload PRE. pose proof PRE as (WF & AL & VP & VB & PL & LE & FE & PP & SEP).
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [_ B].
  split; [apply u16_wf; assumption|]. cbn. unfold u16_pc in *. repeat split; try assumption; lia.
Qed.
(*            hu1: the dsl_u16 function walk is gone: in the r2 UBSan pin dsl_u16 is inlined into target_run. *)
