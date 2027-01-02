(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require Import GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBStub.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRel MRelWA MRelWP MRelH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MSoundW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import GzRef GzEqStmt PDW PDNodes PDPaths PDSound PDSoundF
  PDSoundH PDSoundZ.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ITree.Exc.
Local Open Scope Z_scope.

Local Notation VS := (gvs_of F_fpglue.FPP_gz).
Local Notation popsC CE := (@pops CE ISs i_init2_s i_inflate_s i_reset_s i_end_s VS).
Local Notation refopsI := (@refops (ISs Z) gm_strerror VS (i_init2_s RSt Z r_malloc r_free r_fresh) (i_inflate_s RSt Z)
                             (i_reset_s Z) (i_end_s RSt Z r_free)).
Local Notation rcallI gfuel := (ref_call ISs i_init2_s i_inflate_s i_reset_s i_end_s VS gfuel).

Section All.
Context {CE : Ceiling}.
Variable gfuel : nat.
Local Notation ops1 := (popsC CE).
Local Notation ops2 := refopsI.

(** The adequacy step: one call related by RMi is SIMW_ALL's call. *)
Lemma simw_of_rmi : forall out d s mo w tr r s' mo' w',
  RMi eq (fuzz_one_p ops1 (hzops out) gfuel d) (fuzz_one_p ops2 refhops gfuel d) ->
  call_pre_g s mo ->
  wpathP PnG (fuzz_one_p ops1 (hzops out) gfuel d s) mo w tr (Ok (r, s')) mo' w' ->
  tr = [] /\ ps_so (gs_p s') = ps_so (gs_p s)
  /\ rcallI gfuel d (m_fds mo) (m_fs mo) w = Some (r, m_fds mo', m_fs mo', w') /\ call_pre_g s' mo'.
Proof.
  intros out d s mo w tr r s' mo' w' HR Hpre Hp.
  assert (HS : SR s mo w (r_init (m_fds mo) (m_fs mo) w)) by (split; [exact Hpre | repeat split]).
  destruct (HR s mo w _ tr r s' mo' w' HS Hp) as (b & rs' & Hrp & <- & Htr & Hso & Hpre' & Hfd & Hfs & Hw).
  split; [exact Htr|]. split; [exact Hso|]. split; [|exact Hpre'].
  unfold ref_call, gz_call. rewrite Hrp, Hfd, Hfs, Hw. reflexivity.
Qed.

(** RelHyps at the instance. *)
Definition RH_inst : RelHyps ops1 ops2 RDz RIz (@RMi) :=
  relhyps_inst (@RMi) RMi_ret RMi_bind RMi_mono RMi_malloc RMi_free RMi_fresh RMi_unr RMi_unr_bind RMi_assoc1
    RMi_assoc2 RMi_write RMi_read RMi_lseek RMi_close RMi_open RMi_fcntl.

(** SIMW_ALL at the instance, at any fuel. *)
Theorem simw_all : forall out d s mo w tr r s' mo' w', Forall (fun b => 0 <= b < 256) d -> call_pre_g s mo ->
  wpathP PnG (fuzz_one_p ops1 (hzops out) gfuel d s) mo w tr (Ok (r, s')) mo' w' ->
  tr = [] /\ ps_so (gs_p s') = ps_so (gs_p s)
  /\ rcallI gfuel d (m_fds mo) (m_fs mo) w = Some (r, m_fds mo', m_fs mo', w') /\ call_pre_g s' mo'.
Proof.
  intros out d s mo w tr r s' mo' w' Hd Hpre Hp.
  apply (simw_of_rmi out d s mo w tr r s' mo' w'); [|exact Hpre|exact Hp].
  eapply (R_fuzz_one_p RH_inst gfuel (hzops out) refhops).
  all: first [ exact Hd | exact RMi_remove | exact RMi_vla_zero | exact RMi_vla_none | exact RMi_vla_close
             | exact (R_gzputc RH_inst gfuel) | exact (R_gzputs RH_inst gfuel) | exact (R_gzfwrite RH_inst gfuel)
             | exact (R_gzprintf RH_inst gfuel) | exact (R_gzflush RH_inst gfuel)
             | exact (R_gzsetparams RH_inst gfuel) | exact (R_gzclose_w RH_inst gfuel) ].
Qed.

End All.
