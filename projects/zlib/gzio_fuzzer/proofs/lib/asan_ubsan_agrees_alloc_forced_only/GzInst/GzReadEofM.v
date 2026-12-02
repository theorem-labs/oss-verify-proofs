(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: open_spec also asks the path to end below TASK_SIZE, since the path read checks access_ok at every byte. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_minifyimpl/proofs/lib/Plain/F_syscalls.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 34 of its 64 lines of code are new or changed and 235 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/plain_halts_any_exit/GzInst/GzReadEofM.v of this fuzz target, with its module paths changed. *)
(* reloc-zl14g5 dc9d09aa3a8ceae338f4826575635bc7 *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes SysStep Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes MuslSys.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
Import ITree.Exc.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Open Scope Z_scope.
Open Scope bv_scope.

(** A hypothesis the store and call tactics leave alone. *)
Local Definition held (P : Prop) : Prop := P.

Lemma dec_eof_Some : forall B n rsp u, (0 <= n)%Z -> dec_eof B n rsp = Some u ->
  rsp = mkEffect (Z_to_bv 64 0) (delivered_writes (Z_to_bv 64 B) []) [].
Proof.
  intros B n rsp u Hn H. unfold dec_eof in H.
  destruct (dec_read B n rsp) as [a|] eqn:E; [| discriminate].
  destruct a as [e|[|b bs]]; try discriminate.
  apply dec_read_Some in E; [| exact Hn]. destruct E as [-> _]. reflexivity.
Qed.

Lemma read_eof_m : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m (fd count : Z) (errv : word) (lo : Z),
  stk psegs m lo (bv_unsigned sp) ->
  wr_at psegs m (bv_unsigned a1) count ->
  rw_cells psegs m (errno_addr tp) [C4 errv] ->
  mem_inv psegs m ->
  a0 = Z_to_bv 64 fd -> a2 = Z_to_bv 64 count ->
  (3 <= fd < 2^32)%Z -> (0 < count <= 0x7ffff000)%Z ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl psegs (at_node psegs) (enode (NRead fd (bv_unsigned a1) count) (dec_eof (bv_unsigned a1) count))
       (epost (fun _ => sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m 0))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x2c4f4) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros ST WR ERR MI -> -> FD CNT LO SEP1 TP.
  pose proof (wr_at_below psegs m (bv_unsigned a1) count MI WR ltac:(lia)) as TOP47. unfold UTOP in TOP47.
  change (wr_at psegs m (bv_unsigned a1) count) with (held (wr_at psegs m (bv_unsigned a1) count)) in WR.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  apply impl_enode.
  carve_frame 16%nat ST.
  do 18 step.
  step_ecall.
  split.
  { at_node_red. split_spine.
    all: try solve [reflexivity | lia | assumption | symmetry; apply Z_to_bv_bv_unsigned].
    unfold held in WR. eapply wr_at_transport; [exact WR| eassumption]. }
  intros rsp u Hdec. apply dec_eof_Some in Hdec; [| lia]. subst rsp. sys_nret.
  do 3 step. release_frame FR ST (bv_unsigned sp).
  step. call sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
  assert (E1 : sysret_val (Z_to_bv 64 0) = cret 0) by exact (proj1 (sysret_cret (Z_to_bv 64 0) errv)).
  assert (E2 : sysret_errno (Z_to_bv 64 0) errv = cerrno 0 errv) by exact (proj2 (sysret_cret (Z_to_bv 64 0) errv)).
  unfold sys1_post. rewrite <- E1, <- E2. finish.
Qed.
