(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/asan_ubsan_agrees/P/Startup.v, SHA-256
   7273c533468fd632407581950e861639c825eec14ecda4f93478ff004096cfdd; one text for this file and
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/asan_agrees/P/Startup.v, SHA-256
   fbecfa8d0127440f1a1b67c608bc248792620baef91a490ad0eaf337883825bd; it loads the files of this library and names them
   by path *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.SysStep
  ubsan_halts.Lib.RegsEquiv ubsan_halts.Lib.Image.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.StrFun ubsan_halts.Spec.Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.InitMem Core.P.F_memset Core.P.F_memcpy ubsan_halts.P.Startup_glue Asan.P.Startup_B Asan.P.Startup_A
  Asan.P.Startup_C Asan.P.Exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Import ListNotations.
Open Scope bv_scope.
Import ubsan_halts.Lib.ITree.Exc.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac clear_big := repeat match goal with
  | H : rw_cells _ _ _ _ |- _ => clear H
  | H : ro_cells _ _ _ _ |- _ => clear H
  | H : bytes_at _ _ _ _ |- _ => clear H
  | H : u8arr _ _ _ _ |- _ => clear H
  | H : u32arr _ _ _ _ |- _ => clear H
  | H : u64arr _ _ _ _ |- _ => clear H
  | H : u8ro _ _ _ _ |- _ => clear H
  | H : stk _ _ _ _ |- _ => clear H
  | H : munch _ _ _ |- _ => clear H
  | H : wmono _ _ _ |- _ => clear H
  | H : mem_inv _ _ |- _ => clear H
  end.
Local Ltac tslia ::= first [ exact I | clear_big; first [ tlia | split; [ tlia | exact I ] ] ].


Section AtMain.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid : word).

  Context {RN__ : RunRnd}.
  Notation usp0 := (bv_unsigned sp0).

  Definition crt_written : list (Z * Z) :=
    [(0x2e960, 0x2e961); (0x3e9e0, 0x3e9e8); (0x3e9f0, 0x3eb70); (0x3ed98, 0x3eda0); (0x3eda8, 0x3ee28)]%Z.

  (* the entry block the launch laid at [sp0], [Run.entry_stack_image] of the run
     ('s build_stack_bytes: the auxv's launch fields, the entry, the block's top, the exec name, the gid). *)

End AtMain.



Section Proof.
  (* sem727: the launch fixes argv / envp / the exec
     name / uid / gid / hwcap (the ProcInput), the mmap base and the draw; the entry's own conjuncts
     (valid_launch, entry_launch_ok_va Sv48) replace r30q2's VFIT. *)
  Variables (sp0 brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Notation argv := (in_argv inp).
  Notation envp := (in_envp inp).
  Notation execfn := (in_execfn inp).
  Notation uid := (in_uid inp).
  Notation gid := (in_gid inp).
  Notation hw := (in_hwcap inp).
  Notation la := (launch_auxv inp sp0 mbase).
  Hypothesis VSP : valid_sp sp0.
  Hypothesis VARGV : valid_argv argv.
  Hypothesis VENVP : valid_envp envp.
  Hypothesis VLAUNCH : valid_launch inp.
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp0 brk0 mbase draw) inp.
  Notation usp0 := (bv_unsigned sp0).
  Notation rrn := (run_rnd_of inp sp0 mbase draw).

  Lemma run_geom : geom_ok (la_rseq la) sp0 (ed_top draw) argv envp execfn.
  Proof. exact (geom_of_launch Sv48 inp sp0 brk0 mbase draw LOK). Qed.

  (* port727: the launch fact the main-side statements take as a premise
     (rmain_stmt, main_to_P1_stmt, main_usage_stmt); P/Impl discharges it with this lemma.  The donor's own
     lemma and proof (Plain/Startup.v l.161-162). *)
  Lemma run_launch_ok : launch_ok la sp0 (ed_top draw) argv envp execfn.
  Proof. split; [exact run_geom | exact (top_of_launch inp sp0 brk0 mbase draw LOK)]. Qed.



  Lemma wlo_facts : (usp0 - stack_max_size <= stack_window_lo (in_kernel inp) mbase draw
                     <= usp0 + 2244095 - stack_max_size)%Z.
  Proof.
    split; [exact (stack_window_lo_ge_sp inp sp0 brk0 mbase draw LOK)|].
    exact (stack_window_lo_valid inp sp0 brk0 mbase draw VLAUNCH LOK).
  Qed.

End Proof.
