(** * ZL2W.FstatCharJ: lps's fstat at an NFstat node, WITHOUT minv.  NEW.
    Lib/Nodes' fstat_facts asks [minv mo] only for its last conjunct (the next model's minv); a J lift has no minv at
    the config's model, so [fstat_char] is the rest: at a node whose descriptor is safe (Lib/Nodes' nsafe, an opened
    kind with a usable stat pin), every answer of the call is an answer of [check_fstat] at the all-writable input
    [fstat_in0], and the call is modeled.  The proof is fstat_facts' text, in Lib/Nodes' imports. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Syscall Uapi.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File DPath.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Prelude.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs Require Import Stat.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.PropExec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.MState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Exec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.ITree.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.ITreeFO.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.FO.FOCore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.OpenGuard.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Nodes.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.

Lemma fstat_char : forall segs ms mo fd sb,
  at_node segs (NFstat fd sb) ms -> nsafe (NFstat fd sb) mo ->
  let i := sys_input segs ms (Z_to_bv 64 80) in
  (forall eff m' evs, syscall_spec i mo (Ok eff m' evs) <->
                      check_fstat fstat_in0 (Z_to_bv 64 fd) (Z_to_bv 64 sb) eff mo = CheckOk m' evs)
  /\ ~ syscall_spec i mo Unmodeled.
Proof.
  intros segs ms mo fd sb (Hsvc & Hfd & Ha0 & Ha1 & Hlo & W) (e & id & ok & Hlk & Hpin & Hus). cbv zeta.
  pose proof W as (Hb0 & _).
  set (i := sys_input segs ms (Z_to_bv 64 80)).
  assert (Hfd32 : fd32 (Z_to_bv 64 fd) = Z_to_bv 64 fd) by (rewrite fd32_id by (rewrite unsigned_lit; lia); reflexivity).
  assert (Hsp : forall o, syscall_spec i mo o <-> fstat_spec (Z_to_bv 64 fd) (Z_to_bv 64 sb) i mo o).
  { intros o. subst i. rewrite syscall_spec_80 by reflexivity. rewrite in_a0_si, in_a1_si, Ha0, Ha1, Hfd32.
    reflexivity. }
  assert (Hw : exists w, read_bytes_map (in_wmem i) (Z_to_bv 64 sb) (Z_to_bv 64 STAT_SIZE) = Some w).
  { subst i. rewrite in_wmem_si. apply (wr_at_read_bytes_map segs ms sb STAT_SIZE). exact W.
    unfold STAT_SIZE. rewrite unsigned_lit; lia. }
  assert (Hck : forall e', check_fstat i (Z_to_bv 64 fd) (Z_to_bv 64 sb) e' mo =
                           check_fstat fstat_in0 (Z_to_bv 64 fd) (Z_to_bv 64 sb) e' mo)
    by (intros e'; apply check_fstat_wmem; [exact Hw | apply fstat_in0_total]).
  assert (Hacc : access_okb (Z_to_bv 64 sb) STAT_SIZE = true).
  { replace STAT_SIZE with (bv_unsigned (Z_to_bv 64 STAT_SIZE)) by (unfold STAT_SIZE; rewrite unsigned_lit; lia).
    apply access_okb_wr; unfold TASK_SIZE, STAT_SIZE in *; lia. }
  split.
  - intros eff mo' evs. rewrite Hsp, <- Hck. split; [apply check_fstat_complete_ok| apply check_fstat_sound_ok].
  - intros H. destruct Hw as [w Hw].
    assert (Hlk' : fd_lookup (m_fds mo) (fd32 (in_arg i 0)) = Some e).
    { subst i. rewrite in_a0_si, Ha0, Hfd32. exact Hlk. }
    assert (Hpin' : open_pin mo (fd32 (in_arg i 0)) e = Some (id, ok)).
    { subst i. rewrite in_a0_si, Ha0, Hfd32. exact Hpin. }
    assert (Hacc' : access_okb (in_arg i 1) STAT_SIZE = true) by (subst i; rewrite in_a1_si, Ha1; exact Hacc).
    assert (Hw' : read_bytes_map (in_wmem i) (in_arg i 1) (Z_to_bv 64 STAT_SIZE) = Some w)
      by (subst i; rewrite in_a1_si, Ha1; exact Hw).
    exact (proj1 (mapped_stat_in_domain i mo e id ok w eq_refl Hlk' Hpin' Hacc' Hw' Hus) H).
Qed.
