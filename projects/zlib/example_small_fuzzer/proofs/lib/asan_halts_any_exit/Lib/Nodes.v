(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Nodes.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 1935 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require MState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require MState Mem Exec ITree.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.MState.PropExec OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.MState OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Mem OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Exec OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ITree.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import ITreeFO.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Export RelSpec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Nodes () := "I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes7at_nodeK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4node06C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4minvI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes6option00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C4ELinuxProcessSemantics?LinuxProcessSem5State8m_haltedK47Corelib4Init9Datatypes6option02C4ELinuxProcessSemantics?LinuxProcessSem5State5m_tidK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes:node_factsK47Corelib4Init9Datatypes6option01C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes7PerNode9facts_detC45stdpp9bitvector;definitions7Z_to_bvK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00I4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00I47Corelib4Init9Datatypes3nat00I4ELinuxProcessSemantics?LinuxProcessSem5State5event00I4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome00I4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00C47Corelib4Init5Logic3iffC4ELinuxProcessSemantics?LinuxProcessSem5Specs<syscall_specC4ELinuxProcessSemantics?LinuxProcessSem3Run9sys_inputC6ELinuxProcessSemantics?LinuxProcessSem3Sys6Kernel4ForkDset_tid_address_specC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses>iff_TransitiveK4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome01C47Corelib7Classes9Morphisms?eq_proper_proxyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7RelSpec?syscall_spec_96I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5NodesEset_tid_known_outcomeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree4respC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4eff0C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01C45stdpp9bitvector;definitions;bv_unsignedC6ELinuxProcessSemantics?LinuxProcessSem3Sys6Kernel4Fork@PID_MAX_ENVELOPEC4ELinuxProcessSemantics?LinuxProcessSem5State8with_tidC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes5stripK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes>strip_mkEffectC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes5nstepC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingC47Corelib4Init5Logic3notK4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7RelSpecEset_tid_fresh_outcomeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7RelSpec6Ok_injC47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes7PerNode=minv_with_tidK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4node01I47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4aregK45stdpp9bitvector;definitions2bv01C56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init9Datatypes6lengthI47Corelib4Init5Peano2le00K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C56Stdlib6ZArith6BinInt1Z2leC46Stdlib5Lists4List6concatC4ELinuxProcessSemantics?LinuxProcessSem5State<MAX_RW_COUNTC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_romC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7seg_romC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem8bytes_atC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_memC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes;iovec_bytesI46Stdlib5Lists4List7Forall200C47Corelib4Init9Datatypes3sndC47Corelib4Init9Datatypes3fstC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes8PerNode3=iovs_ok_of_atC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith4Znat5Nat2Z6inj_leC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes6iov_okC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<ms_read_byteC4ELinuxProcessSemantics?LinuxProcessSem5State9TASK_SIZEC46Stdlib5Lists4List>Forall2_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes8std_chanI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00C4ELinuxProcessSemantics?LinuxProcessSem5State9fd_lookupC4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry01C5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall5w_is0K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics?LinuxProcessSem5State<SyscallInput00C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs9ReadWrite;writev_specC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall4fd32C4ELinuxProcessSemantics?LinuxProcessSem5State6in_argC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7RelSpec?syscall_spec_66C47Corelib7Classes?RelationClasses;reflexivityC47Corelib7Classes?RelationClasses=iff_ReflexiveC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall7fd32_idC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffK46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega=RingMicromega3Op201C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState<unsigned_litK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega5Tauto8GFormula05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes8in_a2_siC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes8in_a1_siC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes8in_a0_siC45stdpp9bitvector;definitions4BvWfC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z9mod_smallK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula03C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs9ReadWrite8iovcnt32I4ELinuxProcessSemantics?LinuxProcessSem5State:iov_import00C4ELinuxProcessSemantics?LinuxProcessSem5State=import_iovecsC4ELinuxProcessSemantics?LinuxProcessSem5State6in_memK4ELinuxProcessSemantics?LinuxProcessSem5State:iov_import01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem2waC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes;bytes_at_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes8bytes_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5NodesFimport_iovecs_bytes_inC46Stdlib9micromega;ZifyClasses;rew_iff_revK46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes>wa_unsigned_idC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes9in_mem_siC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes=iovs_total_okC4ELinuxProcessSemantics?LinuxProcessSem5State:iovs_totalC4ELinuxProcessSemantics?LinuxProcessSem5State=gather_iovecsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes@gather_iovecs_okC4ELinuxProcessSemantics?LinuxProcessSem5StateFimport_iovecs_accessesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes9facts_detC4ELinuxProcessSemantics?LinuxProcessSem5State<with_copyinsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7RelSpecHwritev_chan_zero_outcomeC47Corelib5Lists7ListDef3mapK4ELinuxProcessSemantics?LinuxProcessSem5State5event02C47Corelib5Lists7ListDef6firstnK47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5NodesBstrip_with_copyinsC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkappC56Stdlib6ZArith4Znat5Nat2Z8inj_succC47Corelib4Init9Datatypes3appC4ELinuxProcessSemantics?LinuxProcessSem5StateCiov_prefix_accessesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7RelSpecCwritev_chan_outcomeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes;minv_readerK47Corelib4Init5Logic2or02I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4node00C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap@mmap_noreserve_bC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes7vm_onlyC4ELinuxProcessSemantics?LinuxProcessSem5State;eff_copyinsK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4node02K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4node03K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4node04K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4node05K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4node07K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4node08I6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result00C7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm4Mmap9check_brkK6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result01C4ELinuxProcessSemantics?LinuxProcessSem3RunDspurious_refusal_cfgC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2FO6FOCore@alloc_forced_cfgC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes:pure_inputC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes=nstep_brk_iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes?check_brk_shapeK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4node09C7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm4Mmap:check_mmapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes>nstep_mmap_iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes@check_mmap_shapeK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4node0:C7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm4Mmap<check_munmapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes@nstep_munmap_iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5NodesBcheck_munmap_shapeK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4node0;C7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm8Mprotect>check_mprotectC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5NodesBnstep_mprotect_iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5NodesDcheck_mprotect_shape".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.

Definition areg (ms : machine_state) (r : bv 5) : word := reg_get (ms_regs ms) r.
Lemma in_a0_si : forall segs ms x8, in_arg (sys_input segs ms x8) 0 = areg ms 10.
Proof. reflexivity. Qed.
Lemma in_a1_si : forall segs ms x8, in_arg (sys_input segs ms x8) 1 = areg ms 11.
Proof. reflexivity. Qed.
Lemma in_a2_si : forall segs ms x8, in_arg (sys_input segs ms x8) 2 = areg ms 12.
Proof. reflexivity. Qed.
Lemma in_a3_si : forall segs ms x8, in_arg (sys_input segs ms x8) 3 = areg ms 13.
Proof. reflexivity. Qed.
Lemma in_a4_si : forall segs ms x8, in_arg (sys_input segs ms x8) 4 = areg ms 14.
Proof. reflexivity. Qed.
Lemma in_a5_si : forall segs ms x8, in_arg (sys_input segs ms x8) 5 = areg ms 15.
Proof. reflexivity. Qed.
Lemma in_mem_si : forall segs ms x8, in_mem (sys_input segs ms x8) = ms_read_byte ms.
Proof. reflexivity. Qed.
Lemma in_wmem_si : forall segs ms x8, in_wmem (sys_input segs ms x8) = ms_writable_byte segs ms.
Proof. reflexivity. Qed.

Definition bytes_in (mp : word -> option byte) (a : Z) (bs : list byte) : Prop :=
  0 <= a /\ a + Z.of_nat (length bs) <= 2^64 /\
  forall i, (i < length bs)%nat -> mp (wa (a + Z.of_nat i)) = nth_error bs i.

Lemma ms_read_byte_mrd : forall segs ms a,
  ms_rom ms = seg_rom segs -> ms_read_byte ms a = mrd segs (ms_mem ms) a.
Proof. intros segs ms a H. unfold ms_read_byte, mrd. rewrite H. reflexivity. Qed.

Lemma bytes_at_in : forall segs ms a bs,
  ms_rom ms = seg_rom segs -> bytes_at segs (ms_mem ms) a bs -> bytes_in (ms_read_byte ms) a bs.
Proof.
  intros segs ms a bs Hrom (Ha & Hl & H). split; [lia|]. split; [lia|].
  intros i Hi. rewrite (ms_read_byte_mrd segs) by exact Hrom. apply H. exact Hi.
Qed.

Lemma bytes_in_app : forall mp a bs1 bs2,
  bytes_in mp a (bs1 ++ bs2) <-> bytes_in mp a bs1 /\ bytes_in mp (a + Z.of_nat (length bs1)) bs2.
Proof.
  intros mp a bs1 bs2. unfold bytes_in. rewrite length_app. split.
  - intros (Ha & Hl & H). repeat split; try lia.
    + intros i Hi. rewrite (H i) by lia. rewrite nth_error_app1 by lia. reflexivity.
    + intros i Hi. replace (a + Z.of_nat (length bs1) + Z.of_nat i) with (a + Z.of_nat (length bs1 + i)) by lia.
      rewrite (H (length bs1 + i)%nat) by lia. rewrite nth_error_app2 by lia. f_equal. lia.
  - intros ((Ha & Hl1 & H1) & (Ha2 & Hl2 & H2)). repeat split; try lia.
    intros i Hi. destruct (Nat.ltb_spec0 i (length bs1)).
    + rewrite nth_error_app1 by lia. apply H1. lia.
    + rewrite nth_error_app2 by lia. rewrite <- (H2 (i - length bs1)%nat) by lia. f_equal. f_equal. lia.
Qed.

Lemma bytes_in_cons : forall mp a b bs,
  bytes_in mp a (b :: bs) -> mp (wa a) = Some b /\ bytes_in mp (a + 1) bs.
Proof.
  intros mp a b bs H. change (b :: bs) with ([b] ++ bs) in H. apply bytes_in_app in H as [H1 H2].
  split; [|exact H2]. destruct H1 as (_ & _ & H1). specialize (H1 0%nat ltac:(cbn; lia)).
  rewrite Z.add_0_r in H1. exact H1.
Qed.

Lemma read_bytes_aux_bytes_in : forall bs mp a,
  bytes_in mp a bs -> read_bytes_aux mp (wa a) (length bs) = Some bs.
Proof.
  induction bs as [|b bs IH]; intros mp a H; [reflexivity|].
  apply bytes_in_cons in H as [Hb H]. cbn [read_bytes_aux length]. rewrite Hb.
  rewrite wa_succ, (IH _ _ H). reflexivity.
Qed.

Lemma word_to_nat_of_nat : forall n, Z.of_nat n < 2^64 -> word_to_nat (Z_to_bv 64 (Z.of_nat n)) = n.
Proof. intros. unfold word_to_nat. rewrite unsigned_lit by lia. lia. Qed.

Lemma read_bytes_map_bytes_in : forall bs mp a,
  bytes_in mp a bs -> Z.of_nat (length bs) < 2^64 ->
  read_bytes_map mp (wa a) (Z_to_bv 64 (Z.of_nat (length bs))) = Some bs.
Proof.
  intros bs mp a H Hl. rewrite read_bytes_map_eq. rewrite word_to_nat_of_nat by exact Hl.
  apply read_bytes_aux_bytes_in, H.
Qed.


Lemma read_cstr_aux_bytes_in : forall str fuel mp a,
  (length str < fuel)%nat -> ~ In (Z_to_bv 8 0) str ->
  (a + Z.of_nat (length str) < TASK_SIZE)%Z ->
  bytes_in mp a (str ++ [Z_to_bv 8 0]) ->
  read_cstr_aux mp (wa a) fuel = CstrOk str.
Proof.
  induction str as [|b str IH]; intros fuel mp a Hf Hnz Hlo H.
  - destruct fuel as [|fuel]; [cbn in Hf; lia|]. pose proof H as (Ha0 & _ & _).
    cbn [app] in H. apply bytes_in_cons in H as [Hb _].
    assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; unfold TASK_SIZE in Hlo; lia).
    assert (Hacc : access_okb (wa a) 1 = true) by (rewrite access_okb_one, Hwa; apply Z.ltb_lt; lia).
    rewrite (read_cstr_aux_accepted _ _ _ Hacc). rewrite Hb. reflexivity.
  - destruct fuel as [|fuel]; [cbn in Hf; lia|]. pose proof H as (Ha0 & _ & _).
    cbn [app] in H. apply bytes_in_cons in H as [Hb H].
    cbn [length] in Hlo.
    assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; unfold TASK_SIZE in Hlo; lia).
    assert (Hacc : access_okb (wa a) 1 = true) by (rewrite access_okb_one, Hwa; apply Z.ltb_lt; lia).
    rewrite (read_cstr_aux_accepted _ _ _ Hacc). rewrite Hb.
    assert (Hne : bv_eqb b (Z_to_bv 8 0) = false).
    { destruct (bv_eqb b (Z_to_bv 8 0)) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. exfalso. apply Hnz. left. congruence. }
    rewrite Hne, wa_succ. rewrite (IH fuel mp (a + 1)); [reflexivity| cbn in Hf; lia | | lia |exact H].
    intro Hin. apply Hnz. right. exact Hin.
Qed.

Lemma read_cstr_aux_toolong_bytes_in : forall fuel str mp a,
  (fuel <= length str)%nat -> ~ In (Z_to_bv 8 0) str ->
  (fuel <> 0%nat -> a + Z.of_nat fuel <= TASK_SIZE)%Z ->
  bytes_in mp a str ->
  read_cstr_aux mp (wa a) fuel = CstrTooLong.
Proof.
  induction fuel as [|fuel IH]; intros str mp a Hf Hnz Hlo H; [reflexivity|].
  specialize (Hlo ltac:(lia)).
  destruct str as [|b str]; [cbn in Hf; lia|]. pose proof H as (Ha0 & _ & _). apply bytes_in_cons in H as [Hb H].
  assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; unfold TASK_SIZE in Hlo; lia).
  assert (Hacc : access_okb (wa a) 1 = true) by (rewrite access_okb_one, Hwa; apply Z.ltb_lt; lia).
  rewrite (read_cstr_aux_accepted _ _ _ Hacc). rewrite Hb.
  assert (Hne : bv_eqb b (Z_to_bv 8 0) = false).
  { destruct (bv_eqb b (Z_to_bv 8 0)) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. exfalso. apply Hnz. left. congruence. }
  rewrite Hne, wa_succ. rewrite (IH str mp (a + 1)); [reflexivity| cbn in Hf; lia | | intros _; lia |exact H].
  intro Hin. apply Hnz. right. exact Hin.
Qed.

Definition iovec_bytes (iovs : list (word * word)) : list byte :=
  flat_map (fun p => le8 (fst p) ++ le8 (snd p)) iovs.

Lemma length_iovec_bytes : forall iovs, length (iovec_bytes iovs) = (16 * length iovs)%nat.
Proof.
  induction iovs as [|[b l] iovs IH]; [reflexivity|]. cbn [iovec_bytes flat_map fst snd].
  rewrite !length_app, !length_le8. unfold iovec_bytes in IH. rewrite IH. cbn [length]. lia.
Qed.

Lemma read_u64_bytes_in : forall mp a v,
  bytes_in mp a (le8 v) -> read_u64 mp (wa a) = Some v.
Proof.
  intros mp a v H. unfold read_u64.
  pose proof (read_bytes_map_bytes_in _ _ _ H ltac:(rewrite length_le8; cbn; lia)) as R. rewrite length_le8 in R.
  change (Z.of_nat 8) with 8 in R. rewrite R. rewrite le_bytes_to_word_le8. reflexivity.
Qed.

Lemma wa_add : forall a (k : word), (wa a + k)%bv = wa (a + bv_unsigned k).
Proof. intros. rewrite <- (Z_to_bv_bv_unsigned k) at 1. unfold wa. apply lit_add_lit. Qed.

Lemma wa_unsigned_id : forall w : word, wa (bv_unsigned w) = w.
Proof. intros. unfold wa. apply Z_to_bv_bv_unsigned. Qed.

Lemma copy_iovecs_aux_bytes_in : forall iovs (bufs : list (list byte)) mp a,
  bytes_in mp a (iovec_bytes iovs) ->
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63) iovs bufs ->
  copy_iovecs_aux mp (wa a) (length iovs) = ImpOk iovs.
Proof.
  induction iovs as [|[b l] iovs IH]; intros bufs mp a H HF; [reflexivity|].
  inversion HF as [|iov bs iovs' bufs' [Hl Hlen] HF' E1 E2]; subst.
  cbn [iovec_bytes flat_map fst snd] in H. rewrite <- app_assoc in H.
  apply bytes_in_app in H as [H1 H]. apply bytes_in_app in H as [H2 H3].
  rewrite !length_le8 in H2. rewrite !length_le8 in H3.
  cbn [copy_iovecs_aux length]. unfold read_iovec_entry. rewrite (read_u64_bytes_in _ _ _ H1).
  rewrite !wa_add. change (bv_unsigned (8%bv : word)) with 8. change (bv_unsigned (16%bv : word)) with 16.
  replace (a + Z.of_nat 8) with (a + 8) in H2 by lia. rewrite (read_u64_bytes_in _ _ _ H2).
  cbn [snd] in Hl. subst l. rewrite unsigned_lit by lia.
  replace (2 ^ 63 <=? Z.of_nat (length bs)) with false by (symmetry; apply Z.leb_gt; lia).
  replace (a + Z.of_nat 8 + Z.of_nat 8) with (a + 16) in H3 by lia.
  unfold iovec_bytes in IH. rewrite (IH _ _ _ H3 HF'). reflexivity.
Qed.

Lemma iovs_access_okb_of : forall iovs (bufs : list (list byte)),
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63 /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= TASK_SIZE) iovs bufs ->
  iovs_access_okb iovs = true.
Proof.
  intros iovs bufs H. induction H as [|[b l] bs iovs bufs (Hl & Hlen & Hb) _ IH]; [reflexivity|].
  unfold iovs_access_okb in *. cbn [forallb fst snd]. rewrite IH, andb_true_r.
  cbn [snd] in Hl. subst l. cbn [fst] in Hb. rewrite unsigned_lit by lia. apply access_okb_of_le; [lia| exact Hb].
Qed.

Lemma import_iovecs_bytes_in : forall iovs (bufs : list (list byte)) mp a,
  bytes_in mp a (iovec_bytes iovs) ->
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63 /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= TASK_SIZE) iovs bufs ->
  (1 <= length iovs <= 1024)%nat ->
  a + 16 * Z.of_nat (length iovs) <= TASK_SIZE ->
  Z.of_nat (length (concat bufs)) <= MAX_RW_COUNT ->
  import_iovecs mp (wa a) (Z_to_bv 64 (Z.of_nat (length iovs))) = ImpOk iovs.
Proof.
  intros iovs bufs mp a H HF Hn Ha Hmax. pose proof H as (Ha0 & _ & _).
  assert (HF' : Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63) iovs bufs).
  { clear -HF. induction HF as [|x y l l' (H1 & H2 & _) _ IH]; constructor; auto. }
  pose proof (copy_iovecs_aux_bytes_in iovs bufs mp a H HF') as Hcopy.
  unfold import_iovecs. unfold bv_eqb. rewrite !unsigned_lit by lia.
  destruct (Z.eqb_spec (Z.of_nat (length iovs)) 1) as [E1|N1].
  -
    replace (negb (access_okb (wa a) 16)) with false
      by (symmetry; rewrite (access_okb_of_le (wa a) 16); [reflexivity|lia|]; rewrite wa_unsigned by (unfold TASK_SIZE in *; lia); lia).
    destruct iovs as [|[b l] [|? ?]]; try (cbn in E1; lia).
    inversion HF as [|iov bs iovs' bufs' (Hl & Hlen & Hb) HF2 E2 E3]; subst.
    cbn [copy_iovecs_aux length] in Hcopy.
    destruct (read_iovec_entry mp (wa a)) as [b' l'| |] eqn:Er; try discriminate.
    cbn in Hcopy. injection Hcopy as <- <-.
    cbn [fst snd] in Hl, Hb |- *. subst. rewrite unsigned_lit by lia.
    inversion HF2; subst. cbn [concat] in Hmax. rewrite app_nil_r in Hmax.
    rewrite Z.min_l by lia.
    match goal with |- context [access_okb ?bb _] =>
      rewrite (access_okb_of_le bb (Z.of_nat (length bs))); [reflexivity|lia|exact Hb]
    end.
  - replace (Z.of_nat (length iovs) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (IOV_MAX <? Z.of_nat (length iovs)) with false by (symmetry; apply Z.ltb_ge; unfold IOV_MAX; lia).
    replace (negb (access_okb (wa a) (16 * Z.of_nat (length iovs)))) with false
      by (symmetry; rewrite (access_okb_of_le (wa a)); [reflexivity|lia|]; rewrite wa_unsigned by (unfold TASK_SIZE in *; lia); lia).
    rewrite word_to_nat_of_nat by lia. rewrite Hcopy. rewrite (iovs_access_okb_of iovs bufs HF). reflexivity.
Qed.

Definition iov_ok (mp : word -> option byte) (iov : word * word) (bs : list byte) : Prop :=
  snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^64 /\ bytes_in mp (bv_unsigned (fst iov)) bs.

Lemma gather_iovecs_ok : forall mp iovs bufs,
  Forall2 (iov_ok mp) iovs bufs -> gather_iovecs mp iovs = Some (concat bufs).
Proof.
  intros mp iovs bufs H. induction H as [|[b l] bs iovs bufs (Hl & Hlen & Hb) _ IH]; [reflexivity|].
  cbn [gather_iovecs fst snd] in *. subst l.
  rewrite <- (wa_unsigned_id b). rewrite (read_bytes_map_bytes_in _ _ _ Hb Hlen). rewrite IH. reflexivity.
Qed.

Lemma iovs_total_ok : forall mp iovs bufs,
  Forall2 (iov_ok mp) iovs bufs -> iovs_total iovs = Z.of_nat (length (concat bufs)).
Proof.
  intros mp iovs bufs H. induction H as [|[b l] bs iovs bufs (Hl & Hlen & Hb) _ IH]; [reflexivity|].
  cbn [iovs_total fst snd concat] in *. subst l. rewrite length_app, IH.
  rewrite unsigned_lit by lia. lia.
Qed.

Lemma read_bytes_aux_wr_at : forall segs m a n k,
  wr_at segs m a n -> Z.of_nat k <= n ->
  exists w, read_bytes_aux (wview segs m) (wa a) k = Some w.
Proof.
  intros segs m a n k W Hk. destruct W as (Ha & Hn & H). revert a n Ha Hn H Hk.
  induction k as [|k IH]; intros a n Ha Hn H Hk; cbn [read_bytes_aux]; [eexists; reflexivity|].
  destruct (wview segs m (wa a)) eqn:E.
  2:{ exfalso. apply (H 0); [lia|]. rewrite Z.add_0_r. exact E. }
  rewrite wa_succ.
  destruct (IH (a + 1) (n - 1)) as [w Hw]; try lia.
  { intros i Hi. replace (a + 1 + i) with (a + (1 + i)) by lia. apply H. lia. }
  rewrite Hw. eexists; reflexivity.
Qed.

Inductive node : Type :=
| NWritev (fd : Z) (bufs : list (list byte))
| NOpen (path : list byte)
| NRead (fd : Z) (buf : Z) (count : Z)
| NClose (fd : Z)
| NIoctl (fd : Z) (req : Z)
| NSetTid
| NExit (code : Z)
| NBrk (req : Z)
| NMmap (addr len prot flags : Z)
| NMunmap (addr len : Z)
| NMprotect (addr len prot : Z).

Definition pure_input (no : Z) (args : list word) : SyscallInput :=
  mkInput (Z_to_bv 64 no) args (fun _ => None) (fun _ => None).

Definition node_input (n : node) : option SyscallInput :=
  match n with
  | NBrk req => Some (pure_input 214 [Z_to_bv 64 req])
  | NMmap addr len prot flags =>
      Some (pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags; Z_to_bv 64 (-1); Z_to_bv 64 0])
  | NMunmap addr len => Some (pure_input 215 [Z_to_bv 64 addr; Z_to_bv 64 len])
  | NMprotect addr len prot => Some (pure_input 226 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot])
  | _ => None
  end.

Section AtNode.
Variable segs : list Segment.

Definition at_node (n : node) (ms : machine_state) : Prop :=
  match n with
  | NWritev fd bufs =>
      ms_svc_pending ms = Some (Z_to_bv 64 66) /\
      (fd = 1 \/ fd = 2) /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 12 = Z_to_bv 64 (Z.of_nat (length bufs)) /\
      (1 <= length bufs <= 1024)%nat /\
      Z.of_nat (length (concat bufs)) <= MAX_RW_COUNT /\
      ms_rom ms = seg_rom segs /\
      bv_unsigned (areg ms 11) + 16 * Z.of_nat (length bufs) <= 0x800000000000 /\
      exists iovs : list (word * word),
        bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (iovec_bytes iovs) /\
        Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                               bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                               bytes_at segs (ms_mem ms) (bv_unsigned (fst iov)) bs) iovs bufs
  | NOpen path =>
      ms_svc_pending ms = Some (Z_to_bv 64 56) /\
      areg ms 10 = Z_to_bv 64 (-100) /\
      Z.ldiff (bv_unsigned (areg ms 12)) open_ignored_flags = 0 /\
      ~ In (Z_to_bv 8 0) path /\
      ms_rom ms = seg_rom segs /\
      bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0]) /\
      
      bv_unsigned (areg ms 11) + Z.of_nat (length path) < 0x800000000000
  | NRead fd buf count =>
      ms_svc_pending ms = Some (Z_to_bv 64 63) /\
      3 <= fd < 2^32 /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 11 = Z_to_bv 64 buf /\
      areg ms 12 = Z_to_bv 64 count /\
      0 < count <= 0x7ffff000 /\
      buf + count <= 0x800000000000 /\
      wr_at segs (ms_mem ms) buf count
  | NClose fd =>
      ms_svc_pending ms = Some (Z_to_bv 64 57) /\
      3 <= fd < 2^32 /\
      areg ms 10 = Z_to_bv 64 fd
  | NIoctl fd req =>
      ms_svc_pending ms = Some (Z_to_bv 64 29) /\
      0 <= fd <= 2 /\ req = 21523 /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 11 = Z_to_bv 64 req
  | NSetTid =>
      ms_svc_pending ms = Some (Z_to_bv 64 96)
  | NExit code =>
      (ms_svc_pending ms = Some (Z_to_bv 64 93) \/ ms_svc_pending ms = Some (Z_to_bv 64 94)) /\
      areg ms 10 = Z_to_bv 64 code
  | NBrk req =>
      ms_svc_pending ms = Some (Z_to_bv 64 214) /\
      areg ms 10 = Z_to_bv 64 req
  | NMmap addr len prot flags =>
      ms_svc_pending ms = Some (Z_to_bv 64 222) /\
      areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len /\
      areg ms 12 = Z_to_bv 64 prot /\ areg ms 13 = Z_to_bv 64 flags /\
      areg ms 14 = Z_to_bv 64 (-1) /\ areg ms 15 = Z_to_bv 64 0
  | NMunmap addr len =>
      ms_svc_pending ms = Some (Z_to_bv 64 215) /\
      areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len
  | NMprotect addr len prot =>
      ms_svc_pending ms = Some (Z_to_bv 64 226) /\
      areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len /\ areg ms 12 = Z_to_bv 64 prot
  end.

End AtNode.

Ltac at_node_red :=
  cbn [at_node]; unfold areg; cbn [ms_regs ms_svc_pending ms_rom ms_mem MSsvc MS];
  repeat match goal with
  | |- context [reg_get ?R ?r] =>
      let p := eval vm_compute in (bv_key r) in
      let R' := eval hnf in R in
      change (reg_get R r) with (match tget p R' with Some v => v | None => w0 end);
      cbv beta iota delta [tget]
  end.

Ltac split_spine :=
  lazymatch goal with
  | |- _ /\ _ => split; [|split_spine]
  | |- _ => idtac
  end.

Definition eff0 (r : word) : resp := mkEffect r [] [].
Definition efferr (e : Z) : resp := eff0 (errno_ret e).

Definition strip (eff : resp) : resp :=
  mkEffectU (eff_ret eff) (eff_writes eff) (eff_zeros eff) (eff_unmaps eff) (eff_copies eff) [].

Lemma nret_strip : forall ms eff, nret ms (strip eff) = nret ms eff.
Proof. reflexivity. Qed.

Lemma strip_mkEffect : forall r ws zs, strip (mkEffect r ws zs) = mkEffect r ws zs.
Proof. reflexivity. Qed.

Lemma strip_with_copyins : forall R eff, strip (with_copyins R eff) = strip eff.
Proof. reflexivity. Qed.

Lemma strip_strip : forall eff, strip (strip eff) = strip eff.
Proof. reflexivity. Qed.

Definition open_result (mo : Model) (ent : FdEntry) (eff : resp) (mo' : Model) : Prop :=
  (exists e, In e openat_errnos /\ eff = efferr e /\ mo' = mo)
  \/ (let fd := alloc_fd (m_fds mo) in
      fd_lookup (m_fds mo) fd = None /\ eff = eff0 fd /\
      mo' = with_fds (fd_insert (m_fds mo) fd ent) mo).

Definition nstep (n : node) (mo : Model) (eff : resp) (mo' : Model) (evs : list event) : Prop :=
  match n with
  | NWritev fd bufs =>
      mo' = mo /\
      let bs := concat bufs in
      (bs = [] /\ eff = eff0 (Z_to_bv 64 0) /\ evs = [])
      \/ (exists k, (1 <= k <= length bs)%nat /\
                    eff = eff0 (Z_to_bv 64 (Z.of_nat k)) /\
                    evs = map (WriteEv (Z_to_bv 64 fd)) (firstn k bs))
  | NOpen path =>
      evs = [] /\
      if (path_max <=? length path)%nat then eff = efferr ENAMETOOLONG /\ mo' = mo
      else match path with
           | [] => eff = efferr ENOENT /\ mo' = mo
           | _ => if path_eqb path dot_path then open_result mo FdDir eff mo'
                  else match fs_lookup (m_fs mo) path with
                       | None => eff = efferr ENOENT /\ mo' = mo
                       | Some _ => open_result mo (FdFile path (Z_to_bv 64 0)) eff mo'
                       end
           end
  | NRead fd buf count =>
      evs = [] /\
      match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
      | None => eff = efferr EBADF /\ mo' = mo
      | Some FdDir => eff = efferr EISDIR /\ mo' = mo
      | Some (FdFile p off) =>
          match fs_lookup (m_fs mo) p with
          | None => False
          | Some data =>
              let bs := file_read data off (Z_to_bv 64 count) in
              eff = mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) [] /\
              mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo
          end
      | Some _ => False
      end
  | NClose fd =>
      evs = [] /\ 3 <= fd < 2^32 /\
      match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
      | None => eff = efferr EBADF /\ mo' = mo
      | Some _ => eff = eff0 (Z_to_bv 64 0) /\ mo' = with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo
      end
  | NIoctl fd req => evs = [] /\ eff = efferr ENOTTY /\ mo' = mo
  | NSetTid =>
      evs = [] /\ exists t, eff = eff0 t /\
      match m_tid mo with
      | Some t0 => t = t0 /\ mo' = mo
      | None => 0 < bv_unsigned t < PID_MAX_ENVELOPE /\ mo' = with_tid t mo
      end
  | NExit _ => False
  | NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ =>
      evs = [] /\
      match node_input n with
      | Some i => syscall_spec i mo (Ok eff mo' evs) /\ ~ spurious_refusal_cfg alloc_forced_cfg i mo eff
      | None => False
      end
  end.

Definition nexit (n : node) (mo : Model) (code : word) (mo' : Model) : Prop :=
  match n with
  | NExit c => code = bv_and (Z_to_bv 64 c) (Z_to_bv 64 255) /\ mo' = with_halted code mo
  | _ => False
  end.

Definition minv (mo : Model) : Prop :=
  fd_lookup (m_fds mo) (Z_to_bv 64 0) = Some (FdChannel (Z_to_bv 64 0)) /\
  fd_lookup (m_fds mo) (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) /\
  fd_lookup (m_fds mo) (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) /\
  (forall k c, fd_lookup (m_fds mo) k = Some (FdChannel c) -> bv_unsigned k < 3) /\
  (forall k p off, fd_lookup (m_fds mo) k = Some (FdFile p off) -> fs_lookup (m_fs mo) p <> None) /\
  (forall k p off, fd_lookup (m_fds mo) k <> Some (FdFileW p off)) /\
  (forall k p off, fd_lookup (m_fds mo) k <> Some (FdFileA p off)) /\
  (forall k p off, fd_lookup (m_fds mo) k <> Some (FdFileRW p off)) /\
  (forall t, m_tid mo = Some t -> 0 < bv_unsigned t < PID_MAX_ENVELOPE) /\
  (forall k s, fd_lookup (m_fds mo) k <> Some (FdSocket s)) /\
  (forall k i w, fd_lookup (m_fds mo) k <> Some (FdPipe i w)) /\
  (forall k rd wr, fd_lookup (m_fds mo) k <> Some (FdDevNull rd wr)) /\
  (forall k, fd_lookup (m_fds mo) k <> Some FdUrandom) /\
  m_vm_lazy mo = [] /\
  m_vm_materialized mo = [] /\
  
  (forall k i s st, fd_lookup (m_fds mo) k <> Some (FdStream i s st)) /\
  (forall k c, fd_lookup (m_fds mo) k <> Some (FdEventfd c)) /\
  (forall k f, fd_lookup (m_fds mo) k <> Some (FdDgram f)) /\
  (forall k i af, fd_lookup (m_fds mo) k <> Some (FdAnon i af)) /\
  m_channel_reader mo = true.


Lemma minv_init : forall reserved brk mbase sp lim inp,
  in_channel_reader inp = true ->
  minv (init_model reserved brk mbase sp lim inp).
Proof.
  intros reserved brk mbase sp lim inp Hrdr. unfold minv. rewrite m_fds_init_model, m_fs_init_model, m_tid_init_model.
  replace (m_channel_reader (init_model reserved brk mbase sp lim inp)) with (in_channel_reader inp) by reflexivity.
  repeat split; try reflexivity; try (intros; discriminate); try exact Hrdr.
  - intros k c H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k) eqn:E0. { apply bv_eqb_eq in E0. subst k. vm_compute. reflexivity. }
    destruct (bv_eqb (Z_to_bv 64 1) k) eqn:E1. { apply bv_eqb_eq in E1. subst k. vm_compute. reflexivity. }
    destruct (bv_eqb (Z_to_bv 64 2) k) eqn:E2. { apply bv_eqb_eq in E2. subst k. vm_compute. reflexivity. }
    discriminate.
  - intros k p off H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k p off H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k p off H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k p off H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k s H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k i w H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k rd wr H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  
  - intros k i s st H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k c H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k f H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
  - intros k i af H. cbn [fd_lookup] in H.
    destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|].
    destruct (bv_eqb (Z_to_bv 64 2) k); discriminate.
Qed.

Definition munmap_safe_b (addr len : word) (h : VmMaps) : bool :=
  if negb (Z.eqb (bv_unsigned addr mod page_size) 0) || w_is0 len then true
  else
    let nZ := page_round_up_Z (bv_unsigned len) in
    if (TASK_SIZE <? bv_unsigned addr + nZ) then true
    else
      let n := Z_to_bv 64 nZ in
      map_has (vm_maps h) addr n || munmap_free_ok h addr nZ.

Definition mprotect_safe_b (addr len prot : word) (h : VmMaps) : bool :=
  if mprotect_grows_conflict_b prot then true
  else if negb (Z.eqb (bv_unsigned addr mod page_size) 0) then true
  else if w_is0 len then true
  else if (two_pow_64 <=? bv_unsigned addr + page_round_up_Z (bv_unsigned len)) then true
  else if mprotect_modeled_b prot then
    let nZ := page_round_up_Z (bv_unsigned len) in
    let n := Z_to_bv 64 nZ in
    (map_contains (vm_noaccess h) addr n && map_contains (vm_maps h) addr n)
    || (map_contains (vm_maps h) addr n && region_free (vm_noaccess h) addr n)
  else false.


Definition mmap_safe_b (addr len prot flags fd off : word) (h : VmMaps) : bool :=
  negb (mmap_noreserve_b flags) &&
  (if negb (mmap_off_aligned_b off) then true
   else if negb (mmap_anon_b flags) then false
   else if w_is0 len then mmap_plain_anon_b flags
   else if mmap_modeled_b prot flags off then true
   else if mmap_noaccess_b prot flags off then true
   else if mmap_fixed_noaccess_b prot flags off then
     let nZ := page_round_up_Z (bv_unsigned len) in
     let n := Z_to_bv 64 nZ in
     if (two_pow_64 <=? bv_unsigned addr + nZ) then true
     else if negb (bv_unsigned addr + nZ <=? alloc_top h) then false
     else if negb (Z.eqb (bv_unsigned addr mod page_size) 0) then true
     else if negb (0 <? bv_unsigned addr) then false
     else (region_free (vm_reserved h) addr n && map_contains (vm_maps h) addr n)
          || region_free (vm_reserved h ++ vm_maps h) addr n
          || region_free (vm_reserved h) addr n
   else false).


Lemma place_declined_b_null : forall kb h nZ,
  place_declined_b kb h (Z_to_bv 64 0) nZ = false.
Proof.
  intros kb h nZ. unfold place_declined_b. cbv zeta.
  assert (G0 : hint_address (Z_to_bv 64 0) = 0%Z).
  { unfold hint_address, page_round_down_Z. rewrite unsigned_lit by lia. reflexivity. }
  rewrite G0. reflexivity.
Qed.

Definition nsafe (n : node) (mo : Model) : Prop :=
  match n with
  | NOpen path => path_has_slash path = false /\ path_eqb path dotdot_path = false
  | NMmap addr len prot flags =>
      mmap_safe_b (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
                  (Z_to_bv 64 (-1)) (Z_to_bv 64 0) (m_vmmaps mo) = true
      
      /\ (mmap_modeled_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true \/
          mmap_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
          place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr)
            (page_round_up_Z (bv_unsigned (Z_to_bv 64 len))) = false)
  | NMunmap addr len => munmap_safe_b (Z_to_bv 64 addr) (Z_to_bv 64 len) (m_vmmaps mo) = true
  | NMprotect addr len prot =>
      mprotect_safe_b (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (m_vmmaps mo) = true
      
      /\ region_free (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo)))
           (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z (bv_unsigned (Z_to_bv 64 len)))) = true
  | _ => True
  end.

Section Generic.
Variable segs : list Segment.

Lemma sstep_svc_inv : forall ms mo x8 evs X,
  ms_svc_pending ms = Some x8 -> sstep segs (mkCfg ms mo) evs X ->
  (exists eff mo' mo'', syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) /\ m_halted mo' = None /\
                  materialize_model_accesses mo' (syscall_effect_accesses eff) = Some mo'' /\
                  X = SNext (mkCfg (nret ms eff) mo''))
  \/ (exists eff mo' evs0, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\ m_halted mo' = None /\
                  materialize_model_accesses mo' (syscall_effect_accesses eff) = None /\
                  evs = [] /\ X = SError)
  \/ (exists eff mo' evs0 code, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\ m_halted mo' = Some code /\
                  evs = evs0 ++ [ExitEv code (m_fs mo')] /\ X = SNext (mkCfg ms mo'))
  \/ (exists eff mo' evs0 sig, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\ m_killed mo' = Some sig /\
                  evs = evs0 ++ [KillEv sig (m_fs mo')] /\ X = SNext (mkCfg ms mo'))
  \/ (syscall_spec (sys_input segs ms x8) mo Unmodeled /\ evs = [] /\ X = SError).
Proof.
  intros ms mo x8 evs X Hsvc Hst. inversion Hst; subst; try congruence;
    match goal with H : ms_svc_pending ms = Some ?x |- _ => rewrite Hsvc in H; inversion H; subst end.
  - left. eexists _, _, _. eauto.
  - right; left. eexists _, _, _. eauto 6.
  - right; right; left. eexists _, _, _, _. eauto.
  - right; right; right; left. eexists _, _, _, _. eauto.
  - right; right; right; right. auto.
Qed.

Lemma killed_not_running : forall mo sig, m_killed mo = Some sig -> m_halted mo <> None.
Proof. intros mo sig Hk Hh. rewrite (m_killed_of_m_halted_none mo Hh) in Hk. discriminate. Qed.

Definition node_facts (ms : machine_state) (mo : Model) (n : node) : Prop :=
  exists x8, ms_svc_pending ms = Some x8 /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) -> nstep n mo (strip eff) mo' evs) /\
  (forall rsp mo' evs, nstep n mo rsp mo' evs ->
      exists eff, strip eff = rsp /\ syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs)) /\
  (~ syscall_spec (sys_input segs ms x8) mo Unmodeled) /\
  (forall rsp mo' evs, nstep n mo rsp mo' evs -> m_halted mo' = None /\ minv mo').

Lemma minv_lazy : forall mo, minv mo -> m_vm_lazy mo = [].
Proof. intros mo H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))))))))). Qed.

Lemma minv_materialized : forall mo, minv mo -> m_vm_materialized mo = [].
Proof. intros mo H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H))))))))))))))). Qed.


Lemma minv_reader : forall mo, minv mo -> m_channel_reader mo = true.
Proof. intros mo H. unfold minv in H. tauto. Qed.

Definition vm_backed_bytes (h : VmMaps) : Z := live_bytes (vm_backed_maps h).

Lemma maps_subtract_all_nil : forall maps, maps_subtract_all maps [] = maps.
Proof. reflexivity. Qed.

Lemma vm_backing_used_minv : forall mo, minv mo -> vm_backing_used mo = vm_backed_bytes (m_vmmaps mo).
Proof.
  intros mo H. unfold vm_backing_used, vm_backed_bytes. rewrite (minv_lazy mo H), (minv_materialized mo H).
  rewrite maps_subtract_all_nil. cbn [length Z.of_nat]. lia.
Qed.

Lemma node_kit : forall ms mo n,
  node_facts ms mo n -> m_halted mo = None ->
  (forall evs X, sstep segs (mkCfg ms mo) evs X ->
     exists rsp mo', X = SNext (mkCfg (nret ms rsp) mo') /\ nstep n mo rsp mo' evs)
  /\ (forall rsp mo' evs, nstep n mo rsp mo' evs ->
        m_halted mo' = None /\ minv mo' /\ sstep segs (mkCfg ms mo) evs (SNext (mkCfg (nret ms rsp) mo')))
  /\ (exists rsp mo' evs, nstep n mo rsp mo' evs).
Proof.
  intros ms mo n (x8 & Hsvc & Hc & Hs & Hnu & Hpres) Hh. split; [|split].
  - intros evs X Hst. destruct (sstep_svc_inv _ _ _ _ _ Hsvc Hst)
      as [(eff & mo' & mo'' & Hsp & Hh' & Hmat & ->)
         |[(eff & mo' & evs0 & Hsp & Hh' & Hmat & -> & ->)
         |[(eff & mo' & evs0 & code & Hsp & Hh' & -> & ->)
         |[(eff & mo' & evs0 & sig & Hsp & Hk' & -> & ->)
         | (Hsp & -> & ->)]]]].
    + pose proof (Hc _ _ _ Hsp) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. inversion Hmat; subst.
      exists (strip eff), mo''. split; [reflexivity| exact Hn].
    + exfalso. pose proof (Hc _ _ _ Hsp) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. discriminate.
    + exfalso. pose proof (Hc _ _ _ Hsp) as Hn. destruct (Hpres _ _ _ Hn) as [Hh'' _]. congruence.
    + exfalso. pose proof (Hc _ _ _ Hsp) as Hn. destruct (Hpres _ _ _ Hn) as [Hh'' _].
      exact (killed_not_running _ _ Hk' Hh'').
    + exfalso. exact (Hnu Hsp).
  - intros rsp mo' evs Hn. destruct (Hpres _ _ _ Hn) as [Hh' Hminv']. split; [exact Hh'|]. split; [exact Hminv'|].
    destruct (Hs _ _ _ Hn) as (eff & <- & Hsp). rewrite nret_strip.
    eapply sstep_syscall; [exact Hh | exact Hsvc | exact Hsp | exact Hh' |].
    apply materialize_model_accesses_no_lazy. exact (minv_lazy _ Hminv').
  - pose proof (receptive (sys_input segs ms x8) mo) as Hr.
    destruct (syscall_spec_witness (sys_input segs ms x8) mo) as [eff mo' evs|] eqn:E.
    + exists (strip eff), mo', evs. apply Hc. exact Hr.
    + exfalso. exact (Hnu Hr).
Qed.

Lemma exit_kit : forall ms mo x8 code,
  ms_svc_pending ms = Some x8 -> m_halted mo = None ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <->
     o = Ok (eff0 (Z_to_bv 64 0)) (with_halted code mo) []) ->
  (forall evs X, sstep segs (mkCfg ms mo) evs X ->
     X = SNext (mkCfg ms (with_halted code mo)) /\ evs = [ExitEv code (m_fs mo)])
  /\ sstep segs (mkCfg ms mo) [ExitEv code (m_fs mo)] (SNext (mkCfg ms (with_halted code mo))).
Proof.
  intros ms mo x8 code Hsvc Hh Hchar. split.
  - intros evs X Hst. destruct (sstep_svc_inv _ _ _ _ _ Hsvc Hst)
      as [(eff & mo' & mo'' & Hsp & Hh' & Hmat & ->)
         |[(eff & mo' & evs0 & Hsp & Hh' & Hmat & -> & ->)
         |[(eff & mo' & evs0 & code' & Hsp & Hh' & -> & ->)
         |[(eff & mo' & evs0 & sig & Hsp & Hk' & -> & ->)
         | (Hsp & -> & ->)]]]].
    + exfalso. apply Hchar in Hsp. apply Ok_inj in Hsp as (_ & -> & _). cbn in Hh'. discriminate.
    + exfalso. apply Hchar in Hsp. apply Ok_inj in Hsp as (_ & -> & _). cbn in Hh'. discriminate.
    + apply Hchar in Hsp. apply Ok_inj in Hsp as (_ & -> & ->). cbn in Hh'. inversion Hh'; subst.
      split; reflexivity.
    + exfalso. apply Hchar in Hsp. apply Ok_inj in Hsp as (_ & -> & _). cbn in Hk'. discriminate.
    + exfalso. apply Hchar in Hsp. discriminate Hsp.
  - change [ExitEv code (m_fs mo)] with ([] ++ [ExitEv code (m_fs (with_halted code mo))]).
    eapply sstep_exit; [exact Hh|exact Hsvc| |reflexivity|reflexivity].
    apply Hchar. reflexivity.
Qed.



Lemma in_sysno_si : forall ms x8, in_sysno (sys_input segs ms x8) = x8.
Proof. reflexivity. Qed.

Lemma sstep_cfg_svc_inv : forall cfg ms mo x8 evs X,
  ms_svc_pending ms = Some x8 -> sstep_cfg segs cfg (mkCfg ms mo) evs X ->
  (exists eff mo' mo'', syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) /\
     ~ spurious_refusal_cfg cfg (sys_input segs ms x8) mo eff /\ m_halted mo' = None /\
     materialize_model_accesses mo' (syscall_effect_accesses eff) = Some mo'' /\
     X = SNext (mkCfg (nret ms eff) mo''))
  \/ (exists eff mo' evs0, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\
     ~ spurious_refusal_cfg cfg (sys_input segs ms x8) mo eff /\ m_halted mo' = None /\
     materialize_model_accesses mo' (syscall_effect_accesses eff) = None /\ evs = [] /\ X = SError)
  \/ (exists eff mo' evs0 code, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\
     m_halted mo' = Some code /\ m_killed mo' = None /\
     evs = evs0 ++ [ExitEv code (m_fs mo')] /\ X = SNext (mkCfg ms mo'))
  \/ (exists eff mo' evs0 sig, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\
     m_killed mo' = Some sig /\ evs = evs0 ++ [KillEv sig (m_fs mo')] /\ X = SNext (mkCfg ms mo'))
  \/ (syscall_spec (sys_input segs ms x8) mo Unmodeled /\ evs = [] /\ X = SError).
Proof.
  intros cfg ms mo x8 evs X Hsvc Hst. inversion Hst; subst; try congruence;
    match goal with H : ms_svc_pending ms = Some ?x |- _ => rewrite Hsvc in H; inversion H; subst end.
  - left. eexists _, _, _. eauto 7.
  - right; left. eexists _, _, _. eauto 7.
  - right; right; left. eexists _, _, _, _. eauto 6.
  - right; right; right; left. eexists _, _, _, _. eauto.
  - right; right; right; right. auto.
Qed.


Definition node_facts_fo (ms : machine_state) (mo : Model) (n : node) : Prop :=
  exists x8, ms_svc_pending ms = Some x8 /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) ->
     ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff -> nstep n mo (strip eff) mo' evs) /\
  (forall rsp mo' evs, nstep n mo rsp mo' evs ->
      exists eff, strip eff = rsp /\ syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs)
                  /\ ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff) /\
  (~ syscall_spec (sys_input segs ms x8) mo Unmodeled) /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) -> m_halted mo' = None) /\
  (forall rsp mo' evs, nstep n mo rsp mo' evs -> m_halted mo' = None /\ minv mo').

Lemma node_kit_cfg : forall ms mo n,
  node_facts_fo ms mo n -> m_halted mo = None ->
  (forall evs X, sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
     exists rsp mo', X = SNext (mkCfg (nret ms rsp) mo') /\ nstep n mo rsp mo' evs)
  /\ (forall rsp mo' evs, nstep n mo rsp mo' evs ->
        m_halted mo' = None /\ minv mo'
        /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms rsp) mo')))
  /\ (exists rsp mo' evs, nstep n mo rsp mo' evs).
Proof.
  intros ms mo n (x8 & Hsvc & Hc & Hs & Hnu & Hh0 & Hpres) Hh. split; [|split].
  - intros evs X Hst. destruct (sstep_cfg_svc_inv _ _ _ _ _ _ Hsvc Hst)
      as [(eff & mo' & mo'' & Hsp & Hns & Hh' & Hmat & ->)
         |[(eff & mo' & evs0 & Hsp & Hns & Hh' & Hmat & -> & ->)
         |[(eff & mo' & evs0 & code & Hsp & Hh' & Hk' & -> & ->)
         |[(eff & mo' & evs0 & sig & Hsp & Hk' & -> & ->)
         | (Hsp & -> & ->)]]]].
    + pose proof (Hc _ _ _ Hsp Hns) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. inversion Hmat; subst.
      exists (strip eff), mo''. split; [reflexivity| exact Hn].
    + exfalso. pose proof (Hc _ _ _ Hsp Hns) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. discriminate.
    + exfalso. pose proof (Hh0 _ _ _ Hsp) as Hh''. congruence.
    + exfalso. pose proof (Hh0 _ _ _ Hsp) as Hh''. exact (killed_not_running _ _ Hk' Hh'').
    + exfalso. exact (Hnu Hsp).
  - intros rsp mo' evs Hn. destruct (Hpres _ _ _ Hn) as [Hh' Hminv']. split; [exact Hh'|]. split; [exact Hminv'|].
    destruct (Hs _ _ _ Hn) as (eff & <- & Hsp & Hns). rewrite nret_strip.
    eapply sstep_cfg_syscall; [exact Hh | exact Hsvc | exact Hsp | exact Hns | exact Hh' |].
    apply materialize_model_accesses_no_lazy. exact (minv_lazy _ Hminv').
  - pose proof (receptive (sys_input segs ms x8) mo) as Hr.
    destruct (syscall_spec_witness (sys_input segs ms x8) mo) as [eff mo' evs|] eqn:E.
    + destruct (nonspurious_outcome_exists alloc_forced_cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hs2 & Hns2).
      exists (strip eff2), mo2, evs2. exact (Hc _ _ _ Hs2 Hns2).
    + exfalso. exact (Hnu Hr).
Qed.

Lemma exit_kit_cfg : forall cfg ms mo x8 code,
  ms_svc_pending ms = Some x8 -> m_halted mo = None ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <->
     o = Ok (eff0 (Z_to_bv 64 0)) (with_halted code mo) []) ->
  (forall evs X, sstep_cfg segs cfg (mkCfg ms mo) evs X ->
     X = SNext (mkCfg ms (with_halted code mo)) /\ evs = [ExitEv code (m_fs mo)])
  /\ sstep_cfg segs cfg (mkCfg ms mo) [ExitEv code (m_fs mo)] (SNext (mkCfg ms (with_halted code mo))).
Proof.
  intros cfg ms mo x8 code Hsvc Hh Hchar. split.
  - intros evs X Hst.
    exact (proj1 (exit_kit ms mo x8 code Hsvc Hh Hchar) evs X (sstep_cfg_sub segs cfg _ _ _ Hst)).
  - change [ExitEv code (m_fs mo)] with ([] ++ [ExitEv code (m_fs (with_halted code mo))]).
    eapply sstep_cfg_exit; [exact Hh|exact Hsvc| |reflexivity|reflexivity].
    apply Hchar. reflexivity.
Qed.


Lemma node_facts_fo_of_node_facts : forall ms mo n,
  (forall x8, ms_svc_pending ms = Some x8 -> injected_family_off alloc_forced_cfg (sys_input segs ms x8) = false) ->
  node_facts ms mo n -> node_facts_fo ms mo n.
Proof.
  intros ms mo n Hon (x8 & Hsvc & Hsnd & Hcpl & Hnu & Hpres).
  pose proof (Hon x8 Hsvc) as Hoff.
  exists x8. split; [exact Hsvc|]. split; [|split; [|split; [|split]]].
  - intros eff mo' evs Hc _. exact (Hsnd _ _ _ Hc).
  - intros rsp mo' evs HP. destruct (Hcpl _ _ _ HP) as (eff & Hst & Hc).
    exists eff. split; [exact Hst|]. split; [exact Hc|]. apply spurious_refusal_family_on. exact Hoff.
  - exact Hnu.
  - intros eff mo' evs Hc. exact (proj1 (Hpres _ _ _ (Hsnd _ _ _ Hc))).
  - exact Hpres.
Qed.

End Generic.


Lemma spurious_iff_of_checks : forall cfg i1 i2 m eff,
  in_sysno i1 = in_sysno i2 -> in_arg i1 0 = in_arg i2 0 ->
  (forall e, check_syscall i1 e m = check_syscall i2 e m) ->
  spurious_refusal_cfg cfg i1 m eff <-> spurious_refusal_cfg cfg i2 m eff.
Proof.
  intros cfg i1 i2 m eff Hno Ha0 Hc.
  unfold spurious_refusal_cfg, injected_family_off, refusal_b. rewrite Hno, Ha0.
  split; intros (H1 & H2 & (eff' & m' & evs' & Hs & Hr)); (split; [exact H1|]); (split; [exact H2|]);
    exists eff', m', evs'; (split; [| exact Hr]); apply check_syscall_ok_iff;
    [rewrite <- Hc | rewrite Hc]; apply check_syscall_ok_iff; exact Hs.
Qed.

Lemma abi_low32_small : forall z, 0 <= z < 2^32 -> abi_low32 (Z_to_bv 64 z) = Z_to_bv 64 z.
Proof.
  intros z Hz. unfold abi_low32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma w_is0_lit : forall z, 0 <= z < 2^64 -> w_is0 (Z_to_bv 64 z) = (z =? 0).
Proof. intros z Hz. unfold w_is0, bv_eqb. rewrite unsigned_lit by lia. reflexivity. Qed.

Lemma close_ebadf_outcome : forall fd i m o,
  fd_lookup (m_fds m) fd = None ->
  close_spec fd i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd i m o Hlk. unfold close_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk. split; reflexivity.
Qed.

Lemma ioctl_ebadf_outcome : forall fd req i m o,
  fd_lookup (m_fds m) fd = None ->
  ioctl_spec fd req i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd req i m o Hlk. unfold ioctl_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk. split; reflexivity.
Qed.

Lemma set_tid_known_outcome : forall i m t0 o,
  m_tid m = Some t0 ->
  set_tid_address_spec i m o <-> o = Ok (mkEffect t0 [] []) m [].
Proof.
  intros i m t0 o Htid. unfold set_tid_address_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Htid in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. rewrite Htid. split; reflexivity.
Qed.

Lemma exit_outcome : forall code i m o,
  exit_spec code i m o <-> o = Ok (mkEffect (Z_to_bv 64 0) [] []) (with_halted (bv_and code (Z_to_bv 64 255)) m) [].
Proof.
  intros code i m o. unfold exit_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; reflexivity.
Qed.

Lemma syscall_spec_93 : forall i m o,
  bv_unsigned (in_sysno i) = 93%Z ->
  syscall_spec i m o <-> exit_spec (in_arg i 0) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_94 : forall i m o,
  bv_unsigned (in_sysno i) = 94%Z ->
  syscall_spec i m o <-> exit_spec (in_arg i 0) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma read_ebadf_outcome : forall fd buf count i m o,
  fd_lookup (m_fds m) fd = None ->
  read_spec fd buf count i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd buf count i m o Hlk. unfold read_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
    eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk. split; reflexivity.
Qed.

Section PerNode.
Variable segs : list Segment.

Lemma facts_det : forall ms mo n x8 E mo1 evs1,
  ms_svc_pending ms = Some x8 ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <-> o = Ok E mo1 evs1) ->
  (forall rsp mo' evs, nstep n mo rsp mo' evs <-> (rsp = strip E /\ mo' = mo1 /\ evs = evs1)) ->
  m_halted mo1 = None -> minv mo1 ->
  node_facts segs ms mo n.
Proof.
  intros ms mo n x8 E mo1 evs1 Hsvc Hchar Hn Hh1 Hm1. exists x8. split; [exact Hsvc|]. split; [|split; [|split]].
  - intros eff mo' evs Hsp. apply Hchar in Hsp. apply Ok_inj in Hsp as (-> & -> & ->). apply Hn. repeat split; reflexivity.
  - intros rsp mo' evs Hns. apply Hn in Hns as (-> & -> & ->). exists E. split; [reflexivity|]. apply Hchar. reflexivity.
  - intros Hsp. apply Hchar in Hsp. discriminate Hsp.
  - intros rsp mo' evs Hns. apply Hn in Hns as (-> & -> & ->). auto.
Qed.

Lemma unsigned_sysno : forall z, 0 <= z < 2^64 -> bv_unsigned (in_sysno (pure_input z [])) = z.
Proof. intros. cbn [in_sysno pure_input]. apply unsigned_lit. assumption. Qed.

Lemma bv_eqb_sym : forall (a b : word), bv_eqb a b = bv_eqb b a.
Proof. intros. unfold bv_eqb. apply Z.eqb_sym. Qed.

Lemma fd_lookup_filter : forall fds fd k, bv_eqb fd k = false ->
  fd_lookup (List.filter (fun p => negb (bv_eqb (fst p) fd)) fds) k = fd_lookup fds k.
Proof.
  induction fds as [|[k' e] fds IH]; intros fd k Hne; [reflexivity|].
  cbn [List.filter fst]. destruct (bv_eqb k' fd) eqn:E; cbn [negb fd_lookup].
  - apply bv_eqb_eq in E; subst k'. rewrite Hne. apply IH. exact Hne.
  - rewrite IH by exact Hne. reflexivity.
Qed.

Lemma fd_lookup_insert : forall fds fd e k,
  fd_lookup (fd_insert fds fd e) k = if bv_eqb fd k then Some e else fd_lookup fds k.
Proof.
  intros. unfold fd_insert. cbn [fd_lookup]. destruct (bv_eqb fd k) eqn:E; [reflexivity|].
  apply fd_lookup_filter. exact E.
Qed.

Lemma fd_lookup_remove : forall fds fd k,
  fd_lookup (fd_remove fds fd) k = if bv_eqb fd k then None else fd_lookup fds k.
Proof.
  intros. unfold fd_remove. destruct (bv_eqb fd k) eqn:E.
  - apply bv_eqb_eq in E; subst k. induction fds as [|[k' e] fds IH]; [reflexivity|].
    cbn [List.filter fst]. destruct (bv_eqb k' fd) eqn:E'; cbn [negb fd_lookup]; [exact IH|].
    rewrite E'. exact IH.
  - apply fd_lookup_filter. exact E.
Qed.

Lemma minv_with_fds : forall mo fds',
  minv mo ->
  fd_lookup fds' (Z_to_bv 64 0) = Some (FdChannel (Z_to_bv 64 0)) ->
  fd_lookup fds' (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) ->
  fd_lookup fds' (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  (forall k e, fd_lookup fds' k = Some e ->
     fd_lookup (m_fds mo) k = Some e \/
     match e with FdDir => True | FdFile p _ => fs_lookup (m_fs mo) p <> None | _ => False end) ->
  minv (with_fds fds' mo).
Proof.
  intros mo fds' (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & MRd)
    H0 H1 H2 Hnew.
  unfold minv.
  change (m_fds (with_fds fds' mo)) with fds'. change (m_fs (with_fds fds' mo)) with (m_fs mo).
  change (m_tid (with_fds fds' mo)) with (m_tid mo). change (m_vm_lazy (with_fds fds' mo)) with (m_vm_lazy mo).
  change (m_vm_materialized (with_fds fds' mo)) with (m_vm_materialized mo).
  change (m_channel_reader (with_fds fds' mo)) with (m_channel_reader mo).
  split; [exact H0|]. split; [exact H1|]. split; [exact H2|].
  split; [|split; [|split; [|split; [|split; [|split; [exact MT|split; [|split; [|split; [|split; [|split; [exact ML|
    split; [exact MM|split; [|split; [|split; [|split; [|exact MRd]]]]]]]]]]]]]]]].
  
  10: { intros k i s st Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MSt _ _ _ _ H)|destruct H]. }
  10: { intros k c Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MEv _ _ H)|destruct H]. }
  10: { intros k f Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MDg _ _ H)|destruct H]. }
  10: { intros k i af Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MAn _ _ _ H)|destruct H]. }
  - intros k c Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MC _ _ H)|destruct H].
  - intros k p off Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MF _ _ _ H)|exact H].
  - intros k p off Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MW _ _ _ H)|destruct H].
  - intros k p off Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MA _ _ _ H)|destruct H].
  - intros k p off Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MR _ _ _ H)|destruct H].
  - intros k s Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MS _ _ H)|destruct H].
  - intros k i w Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MP _ _ _ H)|destruct H].
  - intros k rd wr Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MN _ _ _ H)|destruct H].
  - intros k Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MU _ H)|destruct H].
Qed.

Lemma minv_open_insert : forall mo ent,
  minv mo ->
  fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None ->
  match ent with FdDir => True | FdFile p _ => fs_lookup (m_fs mo) p <> None | _ => False end ->
  minv (with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent) mo).
Proof.
  intros mo ent Hminv Hfree Hent. pose proof Hminv as (M0 & M1 & M2 & _).
  set (fd := alloc_fd (m_fds mo)) in *.
  assert (Hne : forall k e, fd_lookup (m_fds mo) k = Some e -> bv_eqb fd k = false).
  { intros k e Hk. destruct (bv_eqb fd k) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. subst k. congruence. }
  apply minv_with_fds; [exact Hminv| | | |]; rewrite ?fd_lookup_insert;
    rewrite ?(Hne _ _ M0), ?(Hne _ _ M1), ?(Hne _ _ M2); try assumption.
  intros k e. rewrite fd_lookup_insert. destruct (bv_eqb fd k).
  - intros H. inversion H; subst. right. exact Hent.
  - intros H. left. exact H.
Qed.

Lemma minv_update_file : forall mo k p off off',
  minv mo -> fd_lookup (m_fds mo) k = Some (FdFile p off) ->
  minv (with_fds (fd_insert (m_fds mo) k (FdFile p off')) mo).
Proof.
  intros mo k p off off' Hminv Hk. pose proof Hminv as (M0 & M1 & M2 & MC & MF & _).
  assert (Hne : forall k' c, fd_lookup (m_fds mo) k' = Some (FdChannel c) -> bv_eqb k k' = false).
  { intros k' c Hk'. destruct (bv_eqb k k') eqn:E; [|reflexivity]. apply bv_eqb_eq in E. subst k'. congruence. }
  apply minv_with_fds; [exact Hminv| | | |]; rewrite ?fd_lookup_insert;
    rewrite ?(Hne _ _ M0), ?(Hne _ _ M1), ?(Hne _ _ M2); try assumption.
  intros k' e. rewrite fd_lookup_insert. destruct (bv_eqb k k').
  - intros H. inversion H; subst. right. exact (MF _ _ _ Hk).
  - intros H. left. exact H.
Qed.

Lemma minv_remove : forall mo fd, minv mo -> 3 <= fd < 2^32 ->
  minv (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo).
Proof.
  intros mo fd Hminv Hfd. pose proof Hminv as (M0 & M1 & M2 & _).
  assert (Hne : forall z, 0 <= z < 3 -> bv_eqb (Z_to_bv 64 fd) (Z_to_bv 64 z) = false).
  { intros z Hz. unfold bv_eqb. rewrite !unsigned_lit by lia. apply Z.eqb_neq. lia. }
  apply minv_with_fds; [exact Hminv| | | |]; rewrite ?fd_lookup_remove; rewrite ?Hne by lia; try assumption.
  intros k e. rewrite fd_lookup_remove. destruct (bv_eqb _ k); [discriminate|]. intros H. left. exact H.
Qed.

Lemma m_fds_with_tid : forall mo t, m_fds (with_tid t mo) = m_fds mo. Proof. reflexivity. Qed.
Lemma m_fs_with_tid : forall mo t, m_fs (with_tid t mo) = m_fs mo. Proof. reflexivity. Qed.
Lemma m_tid_with_tid : forall mo t, m_tid (with_tid t mo) = Some t. Proof. reflexivity. Qed.
Lemma m_vm_lazy_with_tid : forall mo t, m_vm_lazy (with_tid t mo) = m_vm_lazy mo. Proof. reflexivity. Qed.

Lemma m_halted_with_tid : forall mo t, m_halted (with_tid t mo) = m_halted mo. Proof. reflexivity. Qed.

Lemma m_vm_materialized_with_tid : forall mo t, m_vm_materialized (with_tid t mo) = m_vm_materialized mo. Proof. reflexivity. Qed.

Lemma minv_with_tid : forall mo t, minv mo -> 0 < bv_unsigned t < PID_MAX_ENVELOPE -> minv (with_tid t mo).
Proof.
  intros mo t (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & MRd) Ht.
  unfold minv.
  rewrite m_fds_with_tid, m_fs_with_tid, m_tid_with_tid, m_vm_lazy_with_tid, m_vm_materialized_with_tid.
  change (m_channel_reader (with_tid t mo)) with (m_channel_reader mo).  
  split; [exact M0|]. split; [exact M1|]. split; [exact M2|]. split; [exact MC|]. split; [exact MF|].
  split; [exact MW|]. split; [exact MA|]. split; [exact MR|]. split; [|split; [exact MS| split; [exact MP| split; [exact MN| split; [exact MU| split; [exact ML| split; [exact MM|
    split; [exact MSt| split; [exact MEv| split; [exact MDg| split; [exact MAn| exact MRd]]]]]]]]]]].
  intros t' Heq. inversion Heq; subst. lia.
Qed.

Lemma std_chan : forall mo fd, minv mo -> (fd = 1 \/ fd = 2) ->
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel (Z_to_bv 64 fd)) /\
  w_is0 (Z_to_bv 64 fd) = false.
Proof.
  intros mo fd (M0 & M1 & M2 & _) [-> | ->]; split; first [exact M1 | exact M2 | reflexivity].
Qed.

Lemma minv_fd_cases : forall mo k e,
  minv mo -> fd_lookup (m_fds mo) k = Some e ->
  (exists c, e = FdChannel c /\ bv_unsigned k < 3) \/ e = FdDir \/
  (exists p off d, e = FdFile p off /\ fs_lookup (m_fs mo) p = Some d).
Proof.
  intros mo k e (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & _) Hk.
  destruct e as [c|p off|p off|p off|p off| |s|i w|rd wr| |si sside sst|ectx|fam|ai aaf].
  - left. exists c. split; [reflexivity| exact (MC _ _ Hk)].
  - right; right. destruct (fs_lookup (m_fs mo) p) as [d|] eqn:E.
    + exists p, off, d. auto.
    + exfalso. exact (MF _ _ _ Hk E).
  - exfalso. exact (MW _ _ _ Hk).
  - exfalso. exact (MA _ _ _ Hk).
  - exfalso. exact (MR _ _ _ Hk).
  - right; left. reflexivity.
  - exfalso. exact (MS _ _ Hk).
  - exfalso. exact (MP _ _ _ Hk).
  - exfalso. exact (MN _ _ _ Hk).
  - exfalso. exact (MU _ Hk).
  
  - exfalso. exact (MSt _ _ _ _ Hk).
  - exfalso. exact (MEv _ _ Hk).
  - exfalso. exact (MDg _ _ Hk).
  - exfalso. exact (MAn _ _ _ Hk).
Qed.

Lemma close_facts : forall ms mo fd,
  at_node segs (NClose fd) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NClose fd).
Proof.
  intros ms mo fd (Hsvc & Hfd & Ha0) Hminv Hh.
  assert (Hd : forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 57)) mo o <->
                         close_spec (Z_to_bv 64 fd) (sys_input segs ms (Z_to_bv 64 57)) mo o).
  { intros o. rewrite syscall_spec_57 by reflexivity. rewrite in_a0_si, Ha0.
    rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hlk.
  - apply (facts_det ms mo _ (Z_to_bv 64 57) (mkEffect (Z_to_bv 64 0) [] []) (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo) []);
      [exact Hsvc | | | exact Hh | apply minv_remove; [exact Hminv| exact Hfd]].
    + intros o. rewrite Hd. apply (close_outcome _ _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. rewrite Hlk. unfold eff0. rewrite strip_mkEffect. tauto.
  - apply (facts_det ms mo _ (Z_to_bv 64 57) (mkEffect (errno_ret EBADF) [] []) mo []); [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. rewrite Hd. apply (close_ebadf_outcome _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. rewrite Hlk. unfold efferr, eff0. rewrite strip_mkEffect. tauto.
Qed.

Lemma ioctl_facts : forall ms mo fd req,
  at_node segs (NIoctl fd req) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NIoctl fd req).
Proof.
  intros ms mo fd req (Hsvc & Hfd & Hreq & Ha0 & Ha1) Hminv Hh. subst req.
  pose proof Hminv as (M0 & M1 & M2 & _).
  assert (Hl : exists c, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel c)).
  { assert (fd = 0 \/ fd = 1 \/ fd = 2) as [-> | [-> | ->]] by lia; eexists; eassumption. }
  destruct Hl as [e Hlk].
  apply (facts_det ms mo _ (Z_to_bv 64 29) (mkEffect (errno_ret ENOTTY) [] []) mo []); [exact Hsvc | | | exact Hh | exact Hminv].
  - intros o. rewrite syscall_spec_29 by reflexivity. rewrite in_a0_si, in_a1_si, Ha0, Ha1.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    apply (ioctl_tty_outcome _ _ _ _ _ _ Hlk); [discriminate|]. vm_compute. reflexivity.
  - intros rsp mo' evs. cbn [nstep]. unfold efferr, eff0. rewrite strip_mkEffect. tauto.
Qed.

Lemma set_tid_facts : forall ms mo,
  at_node segs NSetTid ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo NSetTid.
Proof.
  ltac2:(KReplay.run1 (kr_t_Nodes ()) [] "p%1p%2p%3p'2g0000g0017S10g001mp,4segsg003DS11f1O3g004ZS12f1O1g005nS13g006HS14g006jS15g007MS16g007kS17Q17Q17Q17Q17Q17g008PS18O1O1O1S19O1O1O1O1S1:O1S1;O1S1<g0095S1=f2O1g009lQ1;O1S1>O3S1?g00:NS1@f3O1Q1<g00;BS1AQ1<f0O2Q13Q1<Q1@f4O1f0O3Q14Q1;Q13Q1<Q1@f6O1f0O3g00;\p,4segsf8f7Q11O4i204HtidpB1120f1Q1;Q13Q1<Q1@f7O1g00=6S1BQ1;f0O2S1CO3g00=Xf9f8Q11g00?9Q1:g00?_Q17Q17Q17Q17Q17g00@=Q18O1O1O1O1O1O1O1S1DO2S1Eg00@bS1Ff1g00A`S1Gg00B@S1HQ1;g00B`S1IQ15Q16Q19O1O1O1O2O1S1JQ1GQ1HQ1;Q1;O2O1S1KQ1KQ1Gg00C@S1LO1Q1GQ1HQ1;g00D8O2O1S1MO6S1Nf8Q1Gg00DWS1OO1f7g00EMS1Pg00FES1QO1g00GCS1Rg00G\S1Sg00HWS1Tp,4segsf:Q1EO3S1Uf9f0O3S1Vg00IMS1WQ1Uf9f0O3O2g00JZS1Xp-0Q1Rg00KTS1YQ1SQ1Tp,4segsf;Q1EO3S1Zf:f1O3S1[Q1WQ1Zf:f1O3f0Q13Q1PQ1QO1f1g00LES1\Q1QQ1Ff3Q1JQ1KQ1KQ1GQ1LO1Q1MO6S1]f:Q1GQ1OO1O4O3S1^Q1^g00M=S1_p-0Q1^O2O9i215lemmapB0121g00MiS1`Q1Uf9f0Q1Ag00OJQ1DO2S1aO4g00OhQ1Uf9f2f0f1O5O2i221opB0122g00QMS1bQ10Q1IQ1OO1g00RaS1cQ1<Q1BQ1;f4O2Q1<Q1Rg00S?S1dQ13Q1IQ1OO1f1Q1GQ1OO1O3S1eg00SZS1fQ1;Q1;Q1dQ13Q1bf4g00T4S1gf0O1O3S1hQ14Q1;p-0f1Q1dQ13Q1;f1f0O3S1iQ13Q10f4f>O3S1jO2Q1dQ1dg00UHS1kg00UdS1lg00VBS1mQ1:f0O2S1nO2Q1kQ1ng00VlS1oO2O2S1pQ13Q10f3g00X5S1qf0f=O2S1rO3O2i231xi242t0n10112300021012400O2i251tpB0125O2O2Q1dQ13Q1bf3g00XlS1sQ1Ff5Q1JQ1KQ1KQ1GQ1LO1Q1MO6S1tO1O3Q1dQ13Q10f2f<O3S1uQ1eO2S1vO2O2pB0122Q1cQ1bQ1Ff4Q1JQ1KQ1KQ1GQ1LO1Q1MO6S1wQ1bQ1RQ1dQ1eQ1fQ1;Q1;Q1dQ13Q1bf4Q1Ff0Q1JQ1KQ1KQ1GQ1LO1Q1MO6S1xO3Q1dQ13Q1;f0f6O3Q13Q10f3f=O3S1yO2O2pB0125O2S1zO2S1{Q1dQ13Q1bf3f0O3Q1vO2O2i261rpB0126g00ZAS1|Q1dQ13Q1IQ1OO1f0Q1GQ1OO1O3S1}Q1fQ1;Q1;Q1dQ13Q1bf3Q1xO3Q1dQ13Q1;f0f5O3Q1uO2S1~O2pB0125O2O2S20Q1dQ13Q1bf3Q1tO3S21Q1vO2pB1000Q1dQ13Q1bf2Q1wO3Q1dQ13Q10f1f;O3Q1}O2S22O2S23Q1{pB1000Q20Q1dQ1eQ1zQ1dQ13Q1bf4Q1Ff6Q1JQ1KQ1KQ1GQ1LO1Q1MO6S24O3Q1dQ1yQ13Q1IQ1OO1f2Q1GQ1OO1O3S25O2O2f0Q13Q1IQ1OO1f3Q1GQ1OO1O3Q1cQ1IQ1OO1Q1GQ1OO1Q1IQ1OO1Q1fQ1;Q1;Q1dQ13Q1bf8Q1xO3Q1dQ13Q1;f0f:O3Q13Q10f7fAO3S26O2O2pB0125S27O2Q1dQ13Q1bf8Q1Ff:Q1JQ1KQ1KQ1GQ1LO1Q1MO6S28O3S29Q1dQ26Q1eO2O2pB1000i273evspB0127Q1fQ1;Q1;Q1dQ13Q1bf7Q1xO3Q1dQ13Q1;f0f9O3Q13Q10f6f@O3S2:O2O2pB0125O2Q1fQ1;Q27Q1dQ29Q1dQ26Q13Q1IQ1OO1Q1GQ1OO1Q1GQ1OO1O3S2;O2O2f0Q1;Q1dQ13Q1bf:Q1xO3Q1dQ13Q1;f0f<O3Q13Q10f9fCO3O2O2Q1dQ13Q1bf;Q1NO3Q1dQ13Q1;f1f=O3Q13Q10f:fDO3O2Q1dQ13Q1bf<Q1Ff>Q1JQ1KQ1KQ1GQ1LO1Q1MO6S2<O3Q1dQ13Q10f;fEO3Q2;O2O2f0Q13Q1bf=Q1]O3Q1cQ1bQ1wQ1bQ1dQ13Q1;f5fAO3S2=Q13Q10f>fHO3S2>O2Q1dQ13Q1bf1Q1FfBQ1JQ1KQ1KQ1GQ1LO1Q1MO6S2?O3Q1dQ13Q10f?fIO3Q2;O2S2@O2pB1000i283rsppB0128Q1dQ13Q1;f4f@O3Q13Q10f=fGO3O2Q1dQ2=Q2>Q1dQ13Q1bQ24Q2?O3Q2@O2f0Q13Q1;f7fCO3Q1cQ1;fDQ1;Q13Q10fBfLO3Q1dQ13Q1bQ1NQ1FfFQ1JQ1KQ1KQ1GQ1LO1Q1MO6S2AO3Q1dQ13Q10fCfMO3Q2;O2O2pB1000pB0125Q13Q10fAfKO3Q1cQ10fLQ10Q1dQ13Q1bQ2AQ2AO3Q1dQ13Q10f0fMO3Q2;O2O2i293mo'pB0129Q1|Q13Q1bQ1FfEQ1JQ1KQ1KQ1GQ1LO1Q1MO6S2BQ2BO3Q1dQ13Q10fLfLO3S2CQ2;O2Q1AQ1bQ2BO2Q1|Q2CQ2;Q1AQ10fLO2Q1AQ1IQ1OO1Q1GQ1OO1O2S2DO4O4fBf0O6i2:1HpB012:f8f0O6pB012:f1f0O2n2001000010121000000pB012:f>f0O6pB012:f1f0O2n2101000010121000000pB012:pB0125f1f0O2n2011000010121123000pB012:f4f0O6pB012:f1f0O2n2011000010121000000pB012:Q23Q1dQ21Q1vQ1dQ25Q1fQ1;Q1;Q1dQ13Q1bf5Q1xO3Q1dQ13Q1;f0f7O3Q1jO2O2pB0125O2O2f0Q13Q1bf5Q1Ff7Q1JQ1KQ1KQ1GQ1LO1Q1MO6O3Q1cQ1bQ1Ff8Q1JQ1KQ1KQ1GQ1LO1Q1MO6S2EQ1bQ1dQ2:Q13Q1IQ1OO1f5Q1GQ1OO1O3S2FO2Q1dQ13Q1IQ1OO1f6Q1GQ1OO1O3S2GQ1fQ1;Q1;Q1dQ13Q1bf2Q1xO3Q1dQ13Q1;f0f;O3Q13Q10f8fBO3S2HO2S2IO2pB0125O2O2pB1000pB0128Q1dQ13Q10f5f?O3Q13Q1IQ1OO1f4Q1GQ1OO1O3S2JO2Q1dQ2:Q2FQ1dQ2GQ1fQ1;Q1;Q1dQ13Q1bQ1Ff;Q1JQ1KQ1KQ1GQ1LO1Q1MO6S2KQ1xO3Q2IO2pB0125O2O2f0Q2HQ1cQ10fCQ10Q13Q1IQ1OO1f9Q1GQ1OO1O3Q1dQ13Q1IQ1OO1f:Q1GQ1OO1O3Q1fQ1;Q1;Q1dQ13Q1bQ1Ff?Q1JQ1KQ1KQ1GQ1LO1Q1MO6S2LQ1xO3S2MQ1dQ13Q1;f0f?O3S2NQ13Q10f2fFO3O2O2pB0125O2O2pB1000pB0129Q13Q1IQ1OO1f8Q1GQ1OO1O3Q1cQ1IQ1OO1Q1GQ1OO1Q1IQ1OO1Q1dQ1}Q1fQ1;Q1;Q1dQ2MQ1dQ2NQ13Q10fFfFO3O2O2pB0125O2O2pB0127Q1|Q2;Q1fQ1;Q1;Q1dQ13Q1bQ2<Q1xO3Q1dQ13Q1;f0f>O3Q13Q10fEfEO3O2O2pB0125S2OO2Q2Dg00Z\S2PQ1;Q2Of=Q1|Q13Q1bQ1Ff=Q1JQ1KQ1KQ1GQ1LO1Q1MO6S2QQ2QO3Q1dQ13Q1;f=f=O3S2RQ13Q10fDfDO3S2SO2Q1AQ1bQ2QO2Q1|Q2RQ2SQ1AQ1;f=O2Q1AQ10fDO2O4O4O4O4f9f0O6pB012:f9f0O6pB012:f1f0O2n2001000010121000000pB012:f6f0O6pB012:f1f0O2n2101000010121000000pB012:O4Q1sQ1wO1S2Tg00[6S2Uf4Q1JQ1KO3O6Q1RQ1dQ1}Q1fQ1;Q1;Q1dQ13Q1bf3Q1gf0O1O3Q1~O2pB0125O2O2Q1dQ13Q1bf2Q2TO3Q22O2S2VO2eQ1@f;O1f3O6Q1Rg00\TS2WQ11f;f2f1f0O5Q2VO2epB0127pB0129pB0128f5f6O<pB0120pB0124f0O1Q13Q1<Q1@f5O1Q1>O3Q2PQ1;Q1;Q1dQ13Q1<g00]iS2Xf8O1Q1CO3Q1dQ1QQ10Q1IQ1OO1Q1SQ1Tp,4segsf;f3O3f:Q1\Q1Qf2f1f0O4S2YO3Q2WQ11f;Q1sf3O1f2f1O5S2ZpB1000pB1127pB1129i2;3effpB112;Q1dQ1bQ10Q1IQ1OO1Q2WQ11f:f2f1f0O5S2[Q1fQ1bQ1bQ1dQ13Q1bQ1sf0O1f4O3S2\Q1SQ1Tp,4segsf=f5O3f<Q1\Q1bf0f3f2O4S2]O3O2pB012;O2pB1000pB1127pB1129pB1128Q1dg00^oS2^Q1SQ1Tp,4segsf8f0O3f7g00_HS2_Q1QO1O3O1Q1bQ10Q1IQ1OO1Q2[Q1dQ1?Q12f2O1O2S2`pB1000pB1127pB1129pB1128S2aO2O2O2O2i2<2x8pB012<Q1EQ1|Q13Q1<Q2Xf7O1Q1BQ1;Q1EO2O3Q1dQ1QQ10Q1IQ1OO1Q1SQ1Uf9Q2YO3Q2WQ11f:Q1sf3O1f2f1O5pB1000pB1127pB1129pB112;Q1dQ1bQ10Q1IQ1OO1Q2WQ11f9f2f1f0O5S2bQ1fQ1bQ1bQ1dQ2\Q1SQ1Tp,4segsf<Q1EO3f;Q2]O3O2pB012;O2pB1000pB1127pB1129pB1128Q1dQ2^Q1SQ1Tp,4segsf7Q1EO3f6Q2_Q1QO1O3O1Q1bQ10Q1IQ1OO1Q2bQ2`pB1000pB1127pB1129pB1128O2O2O2f5Q1PQ1QO1Q1RQ1SQ1Tp,4segsf8Q1EO3S2cf7f0O3S2dQ1WQ2cf7f0O3O2Q1Xp-0Q1RQ1YQ1SQ1Tp,4segsf9Q1EO3S2ef8f1O3Q1WQ2ef8f1O3f0Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f2Q1\Q1QQ1xQ1qf0f9O2Q1GQ1OO1O4O3O2pB0125O2S2fQ2fQ1_p-0Q2fO2O9pB0121Q1`Q2cf7f0Q1aO4g00`@Q2cf7f0f1O4O2pB0122Q1PQ1QO1Q1RQ2dQ1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f1Q1\Q1QQ1xQ1qf0f8O2Q1GQ1OO1O4O3O2pB0125O2O2pB1122Q1|Q1QQ10Q1IQ1OO1Q1SQ1Zf:Q2YO3S2gQ2ZpB1000pB1127pB1129pB112;Q1dQ1bQ10Q1IQ1OO1Q2[Q1fQ1bQ1bQ1dQ2\Q1SQ1Tp,4segsf=Q1EO3S2hf<Q2]O3O2pB012;O2pB1000pB1127pB1129pB1128S2iQ1dQ2^Q1SQ2cf7Q2_Q1QO1O3S2jO1S2kQ2aO2S2lO2Q1QQ10Q1IQ1OO1Q2gQ1PQ1QO1Q1dQ1SQ2hf<f0O3Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f2Q1\Q1QQ1xQ1qf0f>O2Q1GQ1OO1O4S2mO3O2pB0125O2pB1000S2nQ1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f1Q1\Q1QQ1xQ1rQ1GQ1OO1O4S2oO3O2pB0125O2Q1SQ1Tp,4segsf>Q1EO3f=f1O3S2ppB1000Q2pQ1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f3Q1\Q1QQ1xQ1qf0f?O2Q1GQ1OO1O4O3O2pB0125O2pB1000f5f0O1f1n2111000010120000000pB0122Q1PQ1QO1Q2npB1122f0Q1\Q1Qf4f3f2O4f1O2Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1Q1\Q1Qf5f4f3O4Q2oO3O2pB0125O2Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1Q1\Q1Qf6f5f4O4Q2mO3O2pB0125Q2WQ11f>Q1sf6O1f5f4O5f0Q1;Q1dQ1pQ13Q1PQ1QO1Q1\Q1Qf8f7f6O4Q1\Q1QQ1xQ1qf0f@O2S2qQ1GQ1OO1O4O3O2Q1dQ1dQ1kQ1lQ1mQ1:f1O2S2rO2Q1kQ2rQ1oO2O2S2sQ13Q1PQ1QO1Q1\Q1Qf9f8f7O4Q1\Q1QQ1NQ1qf1fAO2Q1GQ1OO1O4O3Q2WQ11fBQ1sf:O1f9f8O5f0Q1dQ1kQ1lQ1mQ1:f3O2S2tO2Q1kQ2tQ1oO2O2S2uQ13Q1PQ1QO1Q1\Q1Qf<f;f:O4Q1\Q1QQ1wQ1qf4fDO2Q1GQ1OO1O4O3g00agQ1Qf=Q1tf<Q1qf5fEO2S2vf;Q1GQ1OO1f0O8Q1dQ13Q1Qf=Q1tO3Q1dQ13Q10f<Q2vO3Q13Q1IQ1OO1f;Q1GQ1OO1O3O2O2Q1dQ13Q1Qf>Q24O3Q1dQ13Q10f=Q1qf6fFO2O3Q13Q1IQ1OO1f<Q1GQ1OO1O3O2Q2WQ11fGQ1sf?O1f>f=O5f0Q13Q1Qf@Q2EO3Q1cQ1QQ1Ff9Q1JQ1KQ1KQ1GQ1LO1Q1MO6S2wQ1QQ1dQ13Q10fAQ1qf:fJO2O3S2xQ13Q1IQ1OO1f@Q1GQ1OO1O3S2yO2Q2WQ11fKQ1sf1O1fBfAO5pB1000pB012;Q1dQ13Q10f@Q1qf9fIO2O3Q13Q1IQ1OO1f?Q1GQ1OO1O3O2Q1dQ2xQ2yQ2WQ11fKQ1sQ2KO1fBfAO5f0Q13Q10fCQ1qf<fLO2O3Q1cQ10Q1qf=fMO2Q10Q13Q1IQ1OO1fDQ1GQ1OO1O3Q2WQ11fOQ1sQ2LO1S2zf1fEO5pB1000pB0129Q13Q1IQ1OO1fCQ1GQ1OO1O3Q1cQ1IQ1OO1Q1GQ1OO1Q1IQ1OO1Q2WQ11fOQ2zQ1qf?fOO2S2{f0O5pB0127Q1cQ1<Q1>Q1<Q1dQ2;Q1fQ1;Q1;Q1dQ13Q1bQ1sQ1Ff@Q1JQ1KQ1KQ1GQ1LO1Q1MO6O1Q1gf0O1O3Q14Q1;p-0f1Q1dQ1iQ13Q10Q1qfAfQO2fQO3O2Q1dQ1pQ13Q10Q1qf@fPO2Q1qf0fPO2O3O2n10112300021012400O2pB0125O2O2pB0122Q1|Q2;Q1fQ1;Q1;Q1dQ13Q1bQ2zQ1gf0O1O3Q1dQ1pQ13Q10Q2{Q1qf0fOO2S2|O3O2O2pB0125S2}O2Q2DQ2PQ1;Q2}f>Q1cQ1bQ2<Q1bQ1dQ13Q1bf0Q1gf?O1O3Q1dQ1dQ1kQ1lQ1mQ1:f?O2S2~O2Q1kQ2~Q1oO2O2Q13Q10Q2{Q2{O3O2O2pB0126Q1|Q13Q1bQ2<Q2<O3Q1dQ1dQ1kQ1lQ1mQ1:f>O2S30O2Q1kQ30Q1oO2O2S31Q13Q10Q1qf>fNO2S32Q32O3S33O2S34Q1AQ1bQ2<O2Q1|Q31Q33f:Q1AQ10Q32O2O4O4Q1dQ13Q1bQ2<Q1gf>O1O3Q34O2eQ1sQ2<O1S35Q2Uf>Q1JQ1KO3O6O4O4Q1@fNO1fHO6Q2WQ11fNQ35Q32Q1GQ1OO1O5efDf0O6pB012:fDf0O6pB012:f1f0O2n2001000010121000000pB012:fAf0O6pB012:f1f0O2n2101000000121000000i2=3HsppB212=pB012=i2>2HtpB012>f1f0O2n2011000000121000000pB012:pB0125f1f0O2n2011000000121123000pB212=pB212:pB012=pB0127pB0129pB012;Q1|Q2iQ2lQ1bQ10Q1IQ1OO1Q2[g00c?S36Q1<Q1@f;O1Q1<Q1dQ25Q1fQ1;Q1;Q1dQ13Q1bf5Q1gf0O1O3S37Q14Q1;p-0f1Q1dQ1iQ13Q10f5f>O3O2Q1dQ1pQ13Q10f4Q1rO3O2S38n10112300021012400O2pB0125O2O2pB0122f0Q1>f5O6S39Q1dQ1eQ1fQ1;Q1;Q1dQ1hQ1dQ1pQ13Q10f3Q1qf0f<O2S3:O3O2O2pB0125O2O2S3;Q1dQ25Q1fQ1;Q1;Q1dQ37Q38O2pB0125O2S3<Q1fQ1bQ1bQ1dQ13Q1bQ1sf0O1f6O3Q1SQ1Tp,4segsf?Q1EO3f>Q1\Q1bf0f5f4O4O3O2pB012;O2f0Q2JQ1cQ1IQ1OO1Q1GQ1OO1Q1IQ1OO1Q1fQ1;Q1;Q1dQ13Q1bf9Q1gf0O1O3Q1dQ1pQ13Q10f8Q1qf0fAO2O3O2O2pB0125S3=O2Q1fQ1bQ1bQ1dQ13Q1bQ1sf0O1f:O3S3>Q1SQ1Tp,4segsfCQ1EO3S3?fBQ1\Q1bf0f9f2O4O3O2pB012;O2pB1000pB0127Q1fQ1;Q1;Q1dQ13Q1bf8Q1gf0O1O3Q1dQ1pQ13Q10f7Q2qO3O2O2pB0125O2S3@Q1fQ1;Q3=Q1fQ1bQ1bQ1dQ3>Q1SQ3?fBQ1\Q1bf0f9Q1GQ1OO1O4O3O2pB012;O2f0Q1;Q1dQ13Q1bf;Q1gf0O1O3Q1dQ1pQ13Q10f:Q1qf0fCO2O3O2O2S3AQ1dQ13Q1bf<Q1gf1O1O3S3BQ1dQ2sQ13Q10f;Q1qf1fDO2O3O2S3CQ1fQ1bQ1bQ1dQ13Q1bQ1sf0O1f>O3Q1SQ1Tp,4segsfGQ1EO3fFQ1\Q1bf0f=Q1GQ1OO1O4O3O2pB012;O2f0Q13Q1bf>Q1gf3O1O3S3DQ1cQ1bQ1gf4O1Q1bQ1dQ1dQ1kQ1lQ1mQ1:f5O2S3EO2Q1kQ3EQ1oO2O2S3FQ13Q10f?Q1qf5fHO2O3S3GO2Q1fQ1bQ1bQ1dQ13Q1bQ1sf0O1f2O3Q1SQ1Tp,4segsfKQ1EO3fJQ1\Q1bf0fAQ1GQ1OO1O4O3S3HO2pB012;O2pB1000pB0128Q1dQ1dQ1kQ1lQ1mQ1:f4O2S3IO2Q1kQ3IQ1oO2O2Q13Q10f>Q1qf4fGO2O3O2S3JQ1dQ3FQ3GQ1fQ1bQ1bQ1dQ13Q1bQ1sf0O1Q1gf7O1O3Q3HO2pB012;O2f0Q1dQ1kQ1lQ1mQ1:f7O2S3KO2Q1kQ3KQ1oO2O2S3LQ13Q10fBQ1qf8fKO2O3S3MQ1cQ10Q1qf9fLO2S3NQ10Q1fQ1bQ1bQ1dQ13Q1bQ1sf0O1Q1gf;O1O3Q1SQ1Tp,4segsfOQ1EO3S3OfNQ1\Q1bf0f1Q1GQ1OO1O4O3O2pB012;O2pB0129Q2PQ1bQ1bQ1dQ13Q1bQ1sf0O1Q1gf:O1O3Q1SQ1Tp,4segsfNQ1EO3S3PfMQ1\Q1bf0Q1qf:fMO2S3QQ1GQ1OO1O4O3O2pB012;Q2wQ1|Q13Q1bQ1sQ2wO1Q1gf9O1O3Q1SQ1Tp,4segsfMQ1EO3fLQ1\Q1bQ2wQ3NQ1GQ1OO1O4O3Q1AQ1bQ1gf9O1O2Q1PQ1QO1Q1dQ1SQ3PfMf0O3Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f2Q1\Q1QQ1xQ2|Q1GQ1OO1O4O3O2pB0125O2S3RpB1000Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f1Q1\Q1QQ1xQ1qf0fNO2Q1GQ1OO1O4S3SO3O2pB0125O2Q1SQ3OfNf1O3pB1000S3TQ3RQ1SQ1Tp,4segsfPQ1EO3fOf2O3pB1000fFf0O1f0n2111000010120000000pB0122Q1PQ1QO1Q3TpB1122f0Q1\Q1bQ28Q3QQ1GQ1OO1O4S3UQ2PQ1;Q1;Q1dQ1pQ13Q1PQ1QO1Q1\Q1bQ2KQ1qf;fNO2Q1GQ1OO1O4Q3SO3O2pB0125f:Q1|Q1dQ1kQ1lQ1mQ1:f:O2S3VO2Q1kQ3VQ1oO2O2Q13Q1PQ1QO1Q3UQ1\Q1QQ28Q3QQ1GQ1OO1O4S3WO3f2Q1AQ1PQ1QO1Q3WO2O4O4O2pB212:O4O4fCf0O6pB012:pB012>f1f0O2n2001000000121000000pB012:f?f0O6pB012:f1f0O2n2001000000121000000pB012:pB0125f1f0O2n2011000000121123000pB012:f5f0O6pB012:f1f0O2n2011000000121000000i2?2HnpB212?pB012?pB0127pB0129pB0128Q1|Q2kQ2aQ2jQ1PQ1QO1Q1dQ1VQ1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f2Q1\Q1QQ1xQ1qf0f;O2Q1GQ1OO1O4S3XO3O2pB0125O2pB1000S3YQ1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f1Q1\Q1QQ1xQ1qf0f:O2Q1GQ1OO1O4S3ZO3O2pB0125O2Q1[pB1000Q1[Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f3Q1\Q1QQ1xQ3:Q1GQ1OO1O4O3O2pB0125O2pB1000f2f0O1f1n2111000010120000000pB0122Q1PQ1QO1Q3YpB1122f0Q2_Q1QO1f1O2Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1Q2_Q1QO1Q3ZO3O2pB0125O2Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1Q2_Q1QO1Q3XO3O2pB0125g00c[S3[f0Q1;Q1dQ1pQ13Q1PQ1QO1Q2_Q1QO1Q2oO3O2Q1dQ2sQ13Q1PQ1QO1Q2_Q1QO1Q1\Q1QQ1NQ1qf1f>O2Q1GQ1OO1O4O3Q3[f0Q2uQ13Q1PQ1QO1Q2_Q1QO1Q1\Q1QQ1wQ1qf4fAO2Q1GQ1OO1O4O3Q36Q1PQ1QO1Q2_Q1QO1Q1PQ1QO1Q1PQ1Qp-0f0Q3[g00d8i2@1mn10112200023012312@12700i2A1epB012Ag00dTQ1\Q1QQ1tQ1qf5fBO2Q1GQ1OO1O4f0O6Q3[g00e0Q3[f0O2pB212:pB012=i2B2_HpB012Bf1f0O2n2011000000121000000pB012:pB0125f1f0O2n2011000000121123000pB212=pB212:pB012=Q2keQ1bQ10Q1IQ1OO1Q2[Q39Q3;Q1dQ25Q3<Q1dQ13Q1<Q1=f4O1Q1>O3Q12f4O1O2f0Q2JQ3@Q1fQ1;Q3=Q1dQ13Q1<Q1=f8O1Q1>O3Q12f8O1O2f0Q1;Q3AQ1dQ3BQ3CQ1dQ13Q1<Q1=f<O1Q1>O3Q12f<O1O2f0Q3DQ3JQ1dQ3FQ3GQ1dQ13Q1<Q1=f@O1Q1>O3Q12f@O1O2f0Q3LQ3MQ1cQ10Q3NQ10Q1dQ13Q1<Q1=f0O1Q1>O3Q12f0O1O2pB0129Q1|Q13Q1<Q1=Q3NO1Q1>O3Q12Q3NO1fIg00eOfLf9fJf1O4O4fCf0O6pB012:pB012>f1f0O2n2001000000121000000pB012:pB012:f1f0O2n2001000000121000000pB012:pB0125f1f0O2n2011000000121123000pB012:pB012:f1f0O2n2011000000121000000pB212?pB012?pB0127pB0129pB0128O4O4O4i2C5HcharpB212CO4O4pB0120i2D1bn10112200021112D01f0O1pB2120pB2122i2E2HhpB012Ei2F5HminvpB012Fi2G4HsvcpB012Gi2H2mopB012Hi2I2mspB012Io").
Qed.

Lemma exit_char : forall ms mo c x8,
  at_node segs (NExit c) ms -> ms_svc_pending ms = Some x8 ->
  forall o, syscall_spec (sys_input segs ms x8) mo o <->
    o = Ok (eff0 (Z_to_bv 64 0)) (with_halted (bv_and (Z_to_bv 64 c) (Z_to_bv 64 255)) mo) [].
Proof.
  intros ms mo c x8 [Hsvc Ha0] Hx8 o.
  destruct Hsvc as [Hsvc|Hsvc]; rewrite Hsvc in Hx8; inversion Hx8; subst.
  - rewrite syscall_spec_93 by reflexivity. rewrite in_a0_si, Ha0. apply exit_outcome.
  - rewrite syscall_spec_94 by reflexivity. rewrite in_a0_si, Ha0. apply exit_outcome.
Qed.

End PerNode.

Section PerNode2.
Variable segs : list Segment.

Lemma facts_open_out : forall ms mo n x8 R ent,
  ms_svc_pending ms = Some x8 ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <->
             open_out R mo (fun fd => with_fds (fd_insert (m_fds mo) fd ent) mo) o) ->
  (forall rsp mo' evs, nstep n mo rsp mo' evs <-> (evs = [] /\ open_result mo ent rsp mo')) ->
  m_halted mo = None -> minv mo ->
  match ent with FdDir => True | FdFile p _ => fs_lookup (m_fs mo) p <> None | _ => False end ->
  node_facts segs ms mo n.
Proof.
  intros ms mo n x8 R ent Hsvc Hchar Hn Hh Hminv Hent. exists x8. split; [exact Hsvc|].
  split; [|split; [|split]].
  - intros eff mo' evs Hsp. apply Hchar in Hsp. apply Hn.
    destruct Hsp as [(e & He & Hsp) | (Hfree & Hsp)]; apply Ok_inj in Hsp as (-> & -> & ->);
      rewrite strip_with_copyins, strip_mkEffect; split; [reflexivity| |reflexivity|].
    + left. exists e. unfold efferr, eff0. auto.
    + right. unfold eff0. auto.
  - intros rsp mo' evs Hns. apply Hn in Hns as [-> [(e & He & -> & ->) | (Hfree & -> & ->)]].
    + exists (with_copyins R (mkEffect (errno_ret e) [] [])). split; [reflexivity|]. apply Hchar. left. exists e. auto.
    + exists (with_copyins R (mkEffect (alloc_fd (m_fds mo)) [] [])). split; [reflexivity|]. apply Hchar. right. auto.
  - intros Hsp. apply Hchar in Hsp. destruct Hsp as [(e & _ & Hsp) | (_ & Hsp)]; discriminate Hsp.
  - intros rsp mo' evs Hns. apply Hn in Hns as [-> [(e & He & -> & ->) | (Hfree & -> & ->)]].
    + auto.
    + split; [exact Hh|]. apply minv_open_insert; assumption.
Qed.

Lemma AT_FDCWD32_eq : fd32 (Z_to_bv 64 (-100)) = AT_FDCWD32.
Proof. reflexivity. Qed.

Lemma open_facts : forall ms mo path,
  at_node segs (NOpen path) ms -> minv mo -> m_halted mo = None -> nsafe (NOpen path) mo ->
  node_facts segs ms mo (NOpen path).
Proof.
  intros ms mo path (Hsvc & Ha0 & Hfl & Hnz & Hrom & Hp & Hlo) Hminv Hh [Hsl Hdd].
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  set (i := sys_input segs ms (Z_to_bv 64 56)).
  assert (Hmf : modeled_open_flags (areg ms 12) = true) by (apply modeled_open_flags_rd; exact Hfl).
  assert (Hsp : forall o, syscall_spec i mo o <-> openat_spec AT_FDCWD32 (areg ms 11) (areg ms 12) i mo o).
  { intros o. subst i. rewrite syscall_spec_56 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0.
    rewrite AT_FDCWD32_eq. reflexivity. }
  assert (Hmem : in_mem i = ms_read_byte ms) by reflexivity.
  rewrite <- (wa_unsigned_id (areg ms 11)) in Hsp.
  destruct (Nat.leb_spec0 path_max (length path)) as [Hlong|Hshort].
  -
    assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrTooLong).
    { unfold read_cstr. rewrite Hmem. apply (read_cstr_aux_toolong_bytes_in path_max path); [exact Hlong|exact Hnz|intros _; unfold TASK_SIZE; lia|].
      apply bytes_in_app in Hin as [Hin _]. exact Hin. }
    apply (facts_det segs ms mo _ (Z_to_bv 64 56)
             (with_copyins (open_reads i (wa (bv_unsigned (areg ms 11)))) (mkEffect (errno_ret ENAMETOOLONG) [] [])) mo []);
      [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. fold i. rewrite Hsp. apply (openat_toolong_outcome _ _ _ _ _ Hmf _ Hc).
    + intros rsp mo' evs. cbn [nstep]. replace (path_max <=? length path)%nat with true by (symmetry; apply Nat.leb_le; lia).
      rewrite strip_with_copyins, strip_mkEffect. unfold efferr, eff0. tauto.
  - assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrOk path).
    { unfold read_cstr. rewrite Hmem. apply (read_cstr_aux_bytes_in path path_max); [lia|exact Hnz|unfold TASK_SIZE; lia|exact Hin]. }
    assert (Hcase : forall rsp mo' evs, nstep (NOpen path) mo rsp mo' evs <->
              (evs = [] /\ match path with
                           | [] => rsp = efferr ENOENT /\ mo' = mo
                           | _ => if path_eqb path dot_path then open_result mo FdDir rsp mo'
                                  else match fs_lookup (m_fs mo) path with
                                       | None => rsp = efferr ENOENT /\ mo' = mo
                                       | Some _ => open_result mo (FdFile path (Z_to_bv 64 0)) rsp mo'
                                       end
                           end)).
    { intros rsp mo' evs. cbn [nstep]. replace (path_max <=? length path)%nat with false by (symmetry; apply Nat.leb_gt; lia).
      reflexivity. }
    destruct path as [|c path'].
    +
      apply (facts_det segs ms mo _ (Z_to_bv 64 56)
               (with_copyins (open_reads i (wa (bv_unsigned (areg ms 11)))) (mkEffect (errno_ret ENOENT) [] [])) mo []);
        [exact Hsvc | | | exact Hh | exact Hminv].
      * intros o. fold i. rewrite Hsp. apply (openat_empty_outcome _ _ _ _ _ Hmf _ Hc).
      * intros rsp mo' evs. rewrite Hcase. rewrite strip_with_copyins, strip_mkEffect. unfold efferr, eff0. tauto.
    + assert (Hne : c :: path' <> []) by discriminate.
      destruct (path_eqb (c :: path') dot_path) eqn:Hdot.
      *
        apply path_eqb_eq in Hdot.
        apply (facts_open_out ms mo _ (Z_to_bv 64 56) (open_reads i (wa (bv_unsigned (areg ms 11)))) FdDir);
          [exact Hsvc | | | exact Hh | exact Hminv | exact I].
        -- intros o. fold i. rewrite Hsp. apply (openat_dot_outcome _ _ _ _ _ Hmf eq_refl Hfl). rewrite Hc, Hdot. reflexivity.
        -- intros rsp mo' evs. rewrite Hcase. reflexivity.
      * assert (Hnd : path_is_dirref (c :: path') = false).
        { unfold path_is_dirref. rewrite Hdot, Hdd. reflexivity. }
        destruct (fs_lookup (m_fs mo) (c :: path')) as [d|] eqn:Hfs.
        -- apply (facts_open_out ms mo _ (Z_to_bv 64 56) (open_reads i (wa (bv_unsigned (areg ms 11)))) (FdFile (c :: path') (Z_to_bv 64 0)));
             [exact Hsvc | | | exact Hh | exact Hminv | cbn; congruence].
           ++ intros o. fold i. rewrite Hsp. apply (openat_file_outcome _ _ _ _ _ Hmf eq_refl Hfl _ d); assumption.
           ++ intros rsp mo' evs. rewrite Hcase. reflexivity.
        -- apply (facts_det segs ms mo _ (Z_to_bv 64 56)
                   (with_copyins (open_reads i (wa (bv_unsigned (areg ms 11)))) (mkEffect (errno_ret ENOENT) [] [])) mo []);
             [exact Hsvc | | | exact Hh | exact Hminv].
           ++ intros o. fold i. rewrite Hsp. apply (openat_absent_outcome _ _ _ _ _ Hmf eq_refl Hfl (c :: path')); assumption.
           ++ intros rsp mo' evs. rewrite Hcase. rewrite strip_with_copyins, strip_mkEffect. unfold efferr, eff0. tauto.
Qed.

Lemma wr_at_read_bytes_map : forall ms a n (len : word),
  wr_at segs (ms_mem ms) a n -> bv_unsigned len <= n ->
  exists w, read_bytes_map (ms_writable_byte segs ms) (Z_to_bv 64 a) len = Some w.
Proof.
  intros ms a n len W Hlen. rewrite read_bytes_map_eq. unfold ms_writable_byte.
  pose proof (bv_unsigned_in_range 64 len).
  destruct (read_bytes_aux_wr_at segs (ms_mem ms) a n (word_to_nat len) W ltac:(unfold word_to_nat; lia)) as [w Hw].
  exists w. exact Hw.
Qed.

Lemma access_okb_wr : forall buf count,
  0 <= buf -> 0 < count -> buf + count <= TASK_SIZE ->
  access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true.
Proof.
  intros buf count Hb Hc Hbc. unfold TASK_SIZE in *. apply access_okb_of_le; rewrite ?unsigned_lit; unfold TASK_SIZE; lia.
Qed.

Lemma read_facts : forall ms mo fd buf count,
  at_node segs (NRead fd buf count) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NRead fd buf count).
Proof.
  intros ms mo fd buf count (Hsvc & Hfd & Ha0 & Ha1 & Ha2 & Hcnt & Hbuf & W) Hminv Hh.
  pose proof W as (Hb0 & Hc0 & _).
  set (i := sys_input segs ms (Z_to_bv 64 63)).
  assert (Hsp : forall o, syscall_spec i mo o <-> read_spec (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 count) i mo o).
  { intros o. subst i. rewrite syscall_spec_63 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true).
  { apply access_okb_wr; unfold TASK_SIZE; lia. }
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hlk.
  - destruct (minv_fd_cases mo _ _ Hminv Hlk) as [(c & -> & Hk) | [-> | (p & off & d & -> & Hfs)]].
    + exfalso. rewrite unsigned_lit in Hk by lia. lia.
    +
      apply (facts_det segs ms mo _ (Z_to_bv 64 63) (mkEffect (errno_ret EISDIR) [] []) mo []);
        [exact Hsvc | | | exact Hh | exact Hminv].
      * intros o. fold i. rewrite Hsp. apply (read_dir_outcome _ _ _ _ _ _ Hlk Hacc).
      * intros rsp mo' evs. cbn [nstep]. rewrite Hlk. rewrite strip_mkEffect. unfold efferr, eff0. tauto.
    +
      set (bs := file_read d off (Z_to_bv 64 count)).
      assert (Hcl : Z_to_bv 64 (rw_count_clamp (Z_to_bv 64 count)) = Z_to_bv 64 count).
      { rewrite rw_count_clamp_small by (unfold MAX_RW_COUNT; rewrite unsigned_lit; lia).
        apply Z_to_bv_bv_unsigned. }
      assert (Hlen : Z.of_nat (length bs) <= count).
      { subst bs. rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia. }
      destruct (wr_at_read_bytes_map ms buf count (len_word bs) W) as [w Hw].
      { unfold len_word. rewrite unsigned_lit; lia. }
      apply (facts_det segs ms mo _ (Z_to_bv 64 63) (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) [])
               (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo) []);
        [exact Hsvc | | | exact Hh | eapply minv_update_file; eassumption].
      * intros o. fold i. rewrite Hsp.
        pose proof (read_file_outcome (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 count) i mo o p off d w Hlk Hacc Hfs) as R.
        rewrite Hcl in R. apply R. subst i. rewrite in_wmem_si. exact Hw.
      * intros rsp mo' evs. cbn [nstep]. rewrite Hlk, Hfs. rewrite strip_mkEffect. fold bs. tauto.
  -
    apply (facts_det segs ms mo _ (Z_to_bv 64 63) (mkEffect (errno_ret EBADF) [] []) mo []);
      [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. fold i. rewrite Hsp. apply (read_ebadf_outcome _ _ _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. rewrite Hlk. rewrite strip_mkEffect. unfold efferr, eff0. tauto.
Qed.

End PerNode2.

Section PerNode3.
Variable segs : list Segment.

Lemma iovs_ok_of_at : forall ms iovs bufs,
  ms_rom ms = seg_rom segs ->
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                         bytes_at segs (ms_mem ms) (bv_unsigned (fst iov)) bs) iovs bufs ->
  Z.of_nat (length (concat bufs)) < 2^63 ->
  Forall2 (iov_ok (ms_read_byte ms)) iovs bufs /\
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63 /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= TASK_SIZE) iovs bufs.
Proof.
  intros ms iovs bufs Hrom H. induction H as [|iov bs iovs bufs (Hl & Htop & Hb) _ IH]; intros Hlen; [split; constructor|].
  cbn [concat] in Hlen. rewrite length_app in Hlen.
  destruct IH as [IH1 IH2]; [lia|]. split; constructor.
  - split; [exact Hl|]. split; [lia|]. eapply bytes_at_in; eassumption.
  - exact IH1.
  - split; [exact Hl|]. split; [lia| unfold TASK_SIZE; exact Htop].
  - exact IH2.
Qed.

Lemma writev_facts : forall ms mo fd bufs,
  at_node segs (NWritev fd bufs) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NWritev fd bufs).
Proof.
  ltac2:(KReplay.run1 (kr_t_Nodes ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g0017S10g00OJS11g00B`S12Q12g006jS13g007MS14g007kS15Q15Q15g008PS16O1O1S17O1S18O1O1S19O1S1:O1g001mp,4segsg00g4S1;f1f0O2f3O3g00S?S1<g005nS1=g006HS1>Q13Q14Q15Q15Q15Q18O1S1?O1S1@O1S1AO1S1BO1S1CO1S1Dg00]iS1Ef4O1g00=6S1FQ1Cg00?9S1GQ1Bg00?_S1HQ15g00@=S1IQ1?O1O1O1S1JO2S1KO2S1LO3Q1<g00hJS1MQ1=Q11f2Q1HQ16O1O3Q1=Q11f2Q1HQ15Q16O1O1S1NO3O2Q1<Q1=Q1Cg00hdS1Of4g00j8S1PQ14Q1IQ15Q16O1O1S1QO1S1RQ1HQ15Q1QO1O1g00dTS1SO3S1TO2Q1GQ1Bf2O2O3Q1<Q1=Q1CQ1Of4Q1PQ1RQ1HQ15Q15Q1IQ16O1O1S1UO1O1Q1SO3S1VO2Q1GQ1Bg00j[S1Wg00k;S1XQ1:f1O2S1YO1S1ZO2O3Q1<Q1<g00k[S1[g00l5S1\g00lTS1]O1Q1YO2Q1[Q1YQ1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1]O1O1S1^O1S1_O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1`O2O2Q1<g00m3S1aQ1WQ1XQ19g00mOS1bQ19f1O2O2O1g00mjS1cO2Q1<Q1=Q1CQ1>Q19O1pB1000S1dg00neS1ef4O1g00ocS1fp,4segsO1O3Q1<Q1ag011@S1gg00VBS1hQ1BQ1Of4Q1PQ1RQ1HQ1IQ1QO1O1S1iQ1SO3S1jO2O2g011]S1kQ1HQ1?O1S1lQ1ZO2O2Q1HQ15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q1AO1O1O1O1S1mO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1nO2g00SZS1oQ12g00B@S1pQ1CQ1CO2S1qO1S1rQ1rQ1<g012:S1sp,4segsg013PS1tf5O1Q1hQ1BQ1Of5Q1jO2O2g014NS1uf0O1O4g015iS1vQ1qQ1:Q1qQ1:Q1<Q1=Q1Cg016GQ1CQ1Cf1O3Q1GQ1BQ1WQ1XQ19f0O2O1S1wO2O3S1xQ1<Q1aQ1gQ1hQ1Bg016dQ1CQ1Cf1O3O2S1yQ1wO2S1zQ1nO2S1{Q1sp,4segsQ1tf7O1Q1yf0O4O2O2i202bspB0120i213iovpB0121f0f2O5O2i224iovspB0122O2O2O2O2O2O2O2O2g004ZS1|f4O1Q1=Q1Dg0095S1}f5O1g009lS1~Q1CO1S20O3g00;\S21p,4segsf7f6Q1;f5f4O2O4pB1000pB1000f0Q1=Q1DQ1Ef6O1Q1LO3Q1<Q1MQ1=Q11f5Q1HQ16O1O3Q1=Q11f5Q1NO3O2Q1<Q1=Q1CQ1Of7Q1TO2Q1GQ1Bf5O2O3Q1<Q1=Q1CQ1Of7Q1VO2Q1GQ1BQ1WQ1XQ1:f4O2S22O1S23O2O3Q1<Q1<Q1[Q1\Q1]O1Q22O2Q1[Q22Q1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19f4O2O2O1Q1cO2Q1<Q1=Q1dQ1ef7O1Q1fp,4segsO1O3Q1<Q1aQ1gQ1hQ1BQ1Of7Q1jO2O2Q1kQ1lQ23O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tf8O1Q1hQ1BQ1Of8Q1jO2O2S24Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tf:O1Q1yf0O4O2O2pB0120pB0121f0f5O5O2pB0122O2O2O2O2O2O2O2O2Q1<Q1MQ1=Q11f6Q1HQ16O1O3Q1=Q11f6Q1NO3O2Q1<Q1=Q1CQ1Of8Q1TO2Q1GQ1Bf6O2O3Q1<Q1=Q1CQ1Of8Q1VO2Q1GQ1BQ1WQ1XQ1:f5O2S25O1S26O2O3Q1<Q1<Q1[Q1\Q1]O1Q25O2Q1[Q25Q1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19f5O2O2O1Q1cO2Q1<Q1=Q1dQ1ef8O1Q1fp,4segsO1O3Q1<Q1aQ1gQ24Q1kQ1lQ26O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tf9O1Q1hQ1BQ1Of9Q1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tf;O1Q1yf0O4O2O2pB0120pB0121f0f6O5O2pB0122O2O2O2O2O2O2O2Q1|f8O1Q1=Q1DQ1}f9O1Q20O3Q21p,4segsf;f:Q1;f9f8O2O4pB1000pB1000f0Q1MQ1=Q11f8Q1HQ16O1O3Q1=Q11f8Q1NO3O2Q1<Q1=Q1CQ1Of;Q1TO2Q1GQ1Bf9O2O3Q1<Q1=Q1CQ1Of;Q1VO2Q1GQ1BQ1WQ1XQ1:f8O2S27O1S28O2O3Q1<Q1<Q1[Q1\Q1]O1Q27O2Q1[Q27Q1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19f8O2O2O1Q1cO2Q1<Q1=Q1dQ1ef;O1Q1fp,4segsO1O3Q1<Q1aQ1gQ1hQ1BQ1Of;Q1jO2O2Q1kQ1lQ28O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tf<O1Q1hQ1BQ1Of<Q1jO2O2S29Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tf>O1Q1yf0O4O2O2pB0120pB0121f0f9O5O2pB0122O2O2O2O2O2O2O2Q1<Q1=Q1CQ1Of<Q1TO2Q1GQ1Bf:O2O3Q1<Q1=Q1CQ1Of<Q1VO2Q1GQ1BQ1WQ1XQ1:f9O2S2:O1S2;O2O3Q1<Q1<Q1[Q1\Q1]O1Q2:O2Q1[Q2:Q1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19f9O2O2O1Q1cO2Q1<Q1=Q1dQ1ef<O1Q1fp,4segsO1O3Q1<Q1aQ1gQ29Q1kQ1lQ2;O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tf=O1Q1hQ1BQ1Of=Q1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tf?O1Q1yf0O4O2O2pB0120pB0121f0f:O5O2pB0122O2O2O2O2O2O2Q1|f<O1Q1=Q1DQ1}f=O1Q20O3Q21p,4segsf?f>Q1;f=f<O2O4pB1000pB1000f0Q1=Q1CQ1Of>Q1TO2Q1GQ1Bf<O2O3Q1<Q1=Q1CQ1Of?Q1VO2Q1GQ1BQ1WQ1XQ1:f<O2S2<O1S2=O2O3Q1<Q1<Q1[Q1\Q1]O1Q2<O2Q1[Q2<Q1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19f<O2O2O1Q1cO2Q1<Q1=Q1dQ1ef?O1Q1fp,4segsO1O3Q1<Q1aQ1gQ1hQ1BQ1Of?Q1jO2O2Q1kQ1lQ2=O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tf@O1Q1hQ1BQ1Of@Q1jO2O2S2>Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfBO1Q1yf0O4O2O2pB0120pB0121f0f=O5O2pB0122O2O2O2O2O2O2Q1<Q1=Q1CQ1Of@Q1VO2Q1GQ1BQ1WQ1XQ1:f=O2S2?O1S2@O2O3Q1<Q1<Q1[Q1\Q1]O1Q2?O2Q1[Q2?Q1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19f=O2O2O1Q1cO2Q1<Q1=Q1dQ1ef@O1Q1fp,4segsO1O3Q1<Q1aQ1gQ2>Q1kQ1lQ2@O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfAO1Q1hQ1BQ1OfAQ1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfCO1Q1yf0O4O2O2pB0120pB0121f0f>O5O2pB0122O2O2O2O2O2Q1|f@O1Q1=Q1DQ1}fAO1Q20O3Q21p,4segsfCfBQ1;fAf@O2O4pB1000pB1000f0Q1=Q1CQ1OfBQ1VO2Q1GQ1BQ1WQ1XQ1:f?O2O1O2O3Q1<Q1<Q1[Q1\Q1]O1Q1XQ1:f@O2S2AO2Q1[Q2AQ1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19f@O2O2O1Q1cO2Q1<Q1=Q1dQ1efCO1Q1fp,4segsO1O3Q1<Q1aQ1gQ1hQ1BQ1OfCQ1jO2O2Q1kQ1lQ1WQ2AO1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfDO1Q1hQ1BQ1OfDQ1jO2O2S2BQ1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfFO1Q1yf0O4O2O2pB0120pB0121f0fAO5O2pB0122O2O2O2O2O2Q1<Q1<Q1[Q1\Q1]O1Q1XQ1:fAO2S2CO2Q1[Q2CQ1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19fAO2O2O1Q1cO2Q1<Q1=Q1dQ1efDO1Q1fp,4segsO1O3Q1<Q1aQ1gQ2BQ1kQ1lQ1WQ2CO1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfEO1Q1hQ1BQ1OfEQ1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfGO1Q1yf0O4O2O2pB0120pB0121f0fBO5O2pB0122O2O2O2O2Q1|fDO1Q1=Q1DQ1}fEO1Q20O3Q21p,4segsfGfFQ1;fEfDO2O4pB1000pB1000f0Q1<Q1[Q1\Q1]O1Q1XQ1:fCO2S2DO2Q1[Q2DQ1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19fDO2O2O1Q1cO2Q1<Q1=Q1dQ1efGO1Q1fp,4segsO1O3Q1<Q1aQ1gQ1hQ1BQ1OfGQ1jO2O2Q1kQ1lQ1WQ1XQ1:fDO2O1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfHO1Q1hQ1BQ1OfHQ1jO2O2S2EQ1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfJO1Q1yf0O4O2O2pB0120pB0121f0fEO5O2pB0122O2O2O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19fEO2O2O1Q1cO2Q1<Q1=Q1dQ1efHO1Q1fp,4segsO1O3Q1<Q1aQ1gQ2EQ1kQ1lQ1WQ1XQ1:fEO2O1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfIO1Q1hQ1BQ1OfIQ1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfKO1Q1yf0O4O2O2pB0120pB0121f0fFO5O2pB0122O2O2O2Q1|fHO1Q1=Q1DQ1}fIO1Q20O3Q21p,4segsfKfJQ1;fIfHO2O4pB1000pB1000f0Q1aQ1WQ1XQ19Q1bQ19fGO2O2O1Q1cO2Q1<Q1=Q1dQ1efKO1Q1fp,4segsO1O3Q1<Q1aQ1gQ1hQ1BQ1OfKQ1jO2O2Q1kQ1lQ1WQ1XQ1:fHO2O1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfLO1Q1hQ1BQ1OfLQ1jO2O2S2FQ1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfNO1Q1yf0O4O2O2pB0120pB0121f0fIO5O2pB0122O2O2O2Q1<Q1=Q1dQ1efLO1Q1fp,4segsO1O3Q1<Q1aQ1gQ2FQ1kQ1lQ1WQ1XQ1:fIO2O1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfMO1Q1hQ1BQ1OfMQ1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfOO1Q1yf0O4O2O2pB0120pB0121f0fJO5O2pB0122O2O2Q1|fLO1Q1=Q1DQ1}fMO1Q20O3Q21p,4segsfOfNQ1;fMfLO2O4pB1000pB1000f0Q1=Q1dQ1efNO1Q1fp,4segsO1O3Q1<Q1aQ1gQ1hQ1BQ1OfOQ1jO2O2Q1kQ1lQ1WQ1XQ1:fLO2O1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfPO1Q1hQ1BQ1OfPQ1jO2O2S2GQ1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfRO1Q1yf0O4O2O2pB0120pB0121f0fMO5O2pB0122O2O2Q1<Q1aQ1gQ2GQ1kQ1lQ1WQ1XQ1:fMO2O1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfQO1Q1hQ1BQ1OfQQ1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfSO1Q1yf0O4O2O2pB0120pB0121f0fNO5O2pB0122O2Q1|fPO1Q1=Q1DQ1}fQO1Q20O3Q21p,4segsfSfRQ1;fQfPO2O4pB1000pB1000f0Q1aQ1gQ1hQ1BQ1OfRQ1jO2O2Q1kQ1lQ1WQ1XQ1:fOO2O1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfTO1Q1hQ1BQ1OfTQ1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfVO1Q1yf0O4O2O2pB0120pB0121f0fQO5O2pB0122O2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfUO1Q1hQ1BQ1OfUQ1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfWO1Q1yf0O4O2O2pB0120pB0121f0fRO5O2pB0122Q1|fTO1Q1=Q1DQ1}fUO1Q20O3Q21p,4segsfWfVQ1;fUfTO2O4pB1000pB1000f0Q1rQ1<Q1sp,4segsQ1tfWO1Q1hQ1BQ1OfWQ1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfYO1Q1yf0O4O2O2pB0120pB0121f0fTO5O2Q1<Q1sp,4segsQ1tfXO1Q1hQ1BQ1OfXQ1jO2O2Q1uf1O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfZO1Q1yf0O4O2O2pB0120pB0121f1fUO5Q1|fXO1Q1=Q1DQ1}fYO1Q20O3Q21p,4segsf[fZQ1;fYfXO2O4pB1000pB1000f0Q1sp,4segsQ1tfZO1Q1hQ1BQ1OfZQ1jO2O2Q1uf3O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tf]O1Q1yf0O4O2O2pB0120pB0121f4fXO5Q1|f[O1Q1=Q1DQ1}f\O1Q20O3g017Af^f7f[f?f2g018gS2HQ1<Q1[Q1\Q1]O1Q1XQ1:f[O2S2IO2S2JQ1[Q2IQ1`O2S2KO2Q1<Q1aQ1HQ16O1Q1WQ2IO1S2LO2S2MQ1aQ2LQ1HQ1mO1S2NO2S2OO2S2Pg019NS2QQ2JQ2KQ2MQ2Og01:7S2Rg00D8S2SQ11Q1[Q1WQ1ag01:\S2TQ1\Q1]O1Q1HQ16O1g00;BS2UQ11Q1HQ16O1O2S2VQ2IQ2LQ2UQ11Q2LO2S2WO<Q2RQ2SQ11Q1[Q1WQ1aQ2TQ2IQ2LQ2WQ1`Q2NQ2UQ11Q2NO2S2XO<O6fGO4Q2Pg01;>S2YQ1XQ19Q1bQ19f\O2O2S2ZO1Q1ag00UdS2[Q1WQ2ZO1O2Q2YQ1XQ1:f]O2S2\O1Q1aQ2[Q1WQ2\O1O2g01;cS2]Q1NQ1HQ1IQ1IQ1IQ1IQ1IQ16O1O1O1O1O1S2^O1S2_O2g00UHS2`Q2[Q1NO2S2aQ1aQ2[Q2_O2Q2`Q2[g01<KS2bQ1NQ2_O2S2cO2pB1000S2dpB1000Q1aQ2[Q1NO2S2eg00d8S2fg01<hS2gQ1NQ2_f1O3pB0000i232HapB0123Q2eQ2fQ1aQ2[Q2cO2pB1000pB1123f1Q2Ug01=Lg01>2Q2[Q1NO2O2Q2aeO1S2hQ2dQ11g00A`S2ig01>SS2jO1Q12Q2jO1g01??S2kQ11f1O2S2lg01?]S2mQ11O1g01@;S2ng01@_S2oQ11O1g01AJS2pg01AiS2qQ2qg01BIS2rg01BiS2sQ2oQ11O1Q2pQ2qQ2qQ2rg01CMS2tQ11g01D8S2uQ11Q16O2S2vg01D[S2wg01EBS2xQ11Q1HQ15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ2^O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S2yO2O4g01EeS2zO7S2{Q1~Q2qO1Q2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2vg01FES2|g01FlS2}Q11Q2xQ11Q1NO2S2~Q14Q2^O1O3O4Q2zO7O8g01GOQ2oQ11O1Q2rO2S30g01H1f0f2Q2Ug01HcS31g01ICS32O2Q1=Q31g01Icf0f2O2Q32O3dg01JOQ11Q2[f1O3O4S33i244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127Q11Q1af0Q2yO2S34Q2`f1Q2cO2pB1000pB1127f0Q1WQ1XQ19Q1bQ19fbO2O2O1fJO2i287__arithpB2128i296__sat4pB2129i2:6__sat3pB212:pB2129i2;5cstr0pB212;i2<4cstrpB212<i2=5Hcnt0pB212=O6Q1<Q1vQ1qQ1:g01JnS35g01LDS36f^O1O1f7f[O5Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q2`Q1wQ2cO2Q1aQ1zg01MHS37O2O2O2pB0120pB0121S38f7f[O5O2Q1<Q1vQ1qQ1:Q35Q36f_O1O1f8f\O5Q1vQ1qQ1:Q38f8f\O5Q21p,4segsf`f_Q1;f^f]O2O4f0Q1vQ1qQ1:Q35Q36faO1O1f:f^O5Q1vQ1qQ1:Q38f;f_O5g01N@Q1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfeO1Q1yf0O4O2O2pB0120pB0121f<f`f7O6Q1=Q2SQ1XQ1qf<O2Q1XQ1:f`O2O3g01Ncfcfbf7fYO4Q1<Q1=Q1>g01P;S39O1g01Q3S3:g01QkS3;fcO1Q1GQ1BfbO2S3<O2Q1FQ39g01R_S3=Q3<O1O2O3Q1=Q31g01SWS3>Q3<O1g01TQS3?O3O2Q1<Q1=Q1>Q39O1Q3:Q3;fdO1Q1GQ1BfcO2S3@O2Q1FQ39Q3=Q3@O1O2O3Q1=Q31Q3>Q3@O1Q3?O3Q21p,4segsfffeQ1;fdfcO2O4f0Q1=Q1>Q39O1Q3:Q3;ffO1Q1GQ1BfeO2S3AO2Q1FQ39Q3=Q3AO1O2O3Q1=Q31Q3>Q1GQ1BffO2O1Q3?O3g00HWS3Bp,4segsfiQ1KO3g01U1Q1bQ19fgO2Q1:g00EMS3Cg00FES3DO1g00GCS3Eg00G\S3FQ3Bp,4segsflQ1KO3S3Gfkf0O3g01UnS3Hg01W3S3Ig01WlS3JQ3GQ1]O2S3KO1Q3JQ3GQ1\Q1]O1O2S3LQ3JQ3GQ1^O2S3MQ3Gfkf0O6O2g00JZS3Np-0Q3Eg00KTS3OQ3FQ3Bp,4segsfmQ1KO3S3Pflf1O3Q3HQ3IQ3JQ3PQ1]O2O1Q3JQ3PQ1\Q1]O1O2S3QQ3JQ3PQ1^O2S3RQ3Pflf1O6f0Q3HQ1GQ1BfkO2S3SQ1OfmQ1jO2S3TQ1GQ1BQ1WQ1XQ1qfFO2O1O2S3UQ3Pflf1O6S3VQ3Vg00M=S3Wp-0Q3VO2O9i2>5lemmapB012>g01XaQ3Gfkf0Q2UQ11Q1JO2O4g00RaS3XQ1CQ1OflQ1TO2S3YQ1CQ3EQ3HQ3If0O1Q3QQ3RQ3Pflf1O6Q3VO2i2?1bpB012?Q3XQ1CQ1OflQ1jO2S3ZQ1CQ3EQ3HQ3IQ1OfmQ1TO2O1S3[f0Q3RQ3Pflf1O6Q3VO2pB012?Q3XQ1CQ1OflQ1VO2S3\Q1CQ3EQ3HQ3[Q3Tf0Q3Pflf1O6Q3VO2pB012?Q3XQ1CQ1GQ1BfjO2S3]Q1CQ3EQ3HQ3If0O1Q3TQ1OfmQ1VO2Q3Pflf1O6Q3VO2pB012?Q3XQ1CQ1GQ1BQ1WQ1XQ1:fiO2S3^O1S3_O2S3`Q1CQ3EQ3HQ3IQ3SO1S3aQ3Tf0Q3Pflf1O6Q3VO2pB012?Q3XQ2SQ3^Q2SQ3EQ3HQ3aQ3TQ1GQ1BQ1WQ1XQ1:fjO2S3bO1S3cO2S3dQ3Pflf1O6Q3HQ3SQ3TQ1GQ1BQ1Wf0O1O2S3eQ3Pflf1O6O2i2@1npB012@Q3XQ1CQ3]Q1CQ3EQ3Hf0Q3TQ3dQ3Pflf1O6Q3HQ3SQ3TQ3dQ3Pflf1O6O2pB012?g01ZBp-0Q3Eg01[0Q3HQ3]Q3ZQ3`Q3Gfkf0O6O4Q3IQ3]O1g01[`Q3]Q3XQ11fjQ11Q2`f0Q2bQ1NQ1HQ1@O1S3fO2S3gO2i2A1zpB012AQ2HQ1=Q2SQ1XQ1qfEO2S3hQ3^O3Q1=Q11Q1WQ3hO1S3iQ3_O3S3jQ2RQ2SQ11Q1=Q2SO1Q1WQ1=Q11O1Q2SQ2Sg01\\Q1=Q11Q1Wf1O1Q1Wf0O1O3Q1=Q2Sf1f0O3g01]9f1f0O2O3i2B1ypB012Bi2C1xpB012CS3kQ3hQ3iQ2UQ11Q3iO2Q3^Q3_Q2UQ11Q3_O2O<f8O4S3lQ3jQ2HQ1<Q1[Q1\Q1]O1Q3bO2S3mQ1[Q3bQ1`O2S3nO2Q1<Q1aQ1HQ16O1Q3cO2S3oQ1aQ3cQ2NO2S3pO2S3qQ2QQ3mQ3nQ3oQ3pQ2RQ2SQ11Q1[Q1WQ1aQ2TQ1\Q1]O1Q1HQ16O1Q2VQ3bQ3cQ2UQ11Q3cO2S3rO<Q2RQ2SQ11Q1[Q1WQ1aQ2TQ3bQ3cQ3rQ1`Q2NQ2XO<O6fVO4S3sQ3qQ2YQ1XQ19Q1bQ19fkO2O2S3tO1S3uQ1aQ2[Q1WQ3tO1S3vO2S3wQ2YQ1XQ1:flO2S3xO1S3yQ1aQ2[Q1WQ3xO1S3zO2S3{Q2YQ1XQ1qfIO2S3|O1S3}Q1aQ2[Q1WQ3|O1S3~O2S40Q2]Q1NQ3fO2S41Q2aQ1aQ2[Q3fO2Q2`Q2[Q3gO2pB1000S42pB1000S43Q2eQ2fQ2gQ1NQ3ff1O3pB0000pB0123S44Q2eQ2fQ1aQ2[Q3gO2pB1000pB1123S45Q2hQ42Q11Q2iQ2jO1Q12Q2jO1Q2lQ2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rg01]\Q2oQ11O1Q2pQ2qQ2qQ2rQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2vg01^@S46Q2xQ11Q1HQ16O1O2S47O4Q2zO7Q2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2vQ46Q2~O4Q2zO7O7S48Q1~Q2qO1Q2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2vQ2|Q2}Q11Q2~Q14Q1@O1O3O4Q2zO7S49O8Q30Q33pB2124pB2125pB2126pB0127Q11Q1MQ1=Q11f0Q1HQ16O1O3Q1=Q11f0Q1NO3O2S4:Q2`f1Q3gO2pB1000pB1127f0fsfjO2S4;pB2128pB2129pB212:pB2129i2D5cstr1pB212DpB212;pB212<pB212=i2E5Hleq0pB212EQ1hQ1BQ3]O2g01^gS4<fjQ3lQ3jQ3sQ3qQ3uQ3wQ3yQ3{Q3}Q40Q2]Q1NQ1HQ1AO1S4=O2S4>Q2aQ1aQ2[Q4=O2Q2`Q2[Q2bQ1NQ4=O2S4?O2pB1000S4@pB1000S4AQ2eQ2fQ2gQ1NQ4=f1O3pB0000pB0123S4BQ2eQ2fQ1aQ2[Q4?O2pB1000pB1123S4CQ2hQ4@Q11g01`DS4DQ2jg01`dS4Eg01aPS4FQ11g01b9Q11g01bbQ11g01cCQ16O1O2g01caS4GQ11Q1\Q1]O1O2S4HO3Q4GQ11Q1]O2S4IO3S4Jg01dJS4KO2S4LQ4DQ2jQ4LQ2iQ2jO1O3O3Q12Q2jO1Q2lQ2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ48Q1~Q2qO1g01e6S4MQ2oQ11O1Q2pQ2qQ2qQ2rQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2xQ11Q2[O2S4NQ2wQ2vO4Q2zO7S4OQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2vQ2|Q2}Q11Q2~Q1BO3O4Q2zO7O7S4PO8Q30Q33pB2124pB2125pB2126pB0127Q11Q4:Q1<Q1aQ2[f1O2Q2`f1Q4?O2O2pB1000pB1127Q4;pB2128pB2129pB212:pB2129pB212DpB212;pB212<pB212=pB212EO2O6O2O6Q3hf8O6Q3\fYO6Q3Yf]O6Q3Mg01eZp,4segsflQ1KO3O6Q3Lg01g2p,4segsflQ1KO3O6Q3Kg01hJp,4segsflQ1KO3O6O2i2F1opB012FQ3CQ3DO1Q3EQ3Ff2fkf0O3Q3HQ3]Q1OflQ1PQ1RQ1iQ1Sg01ibQ1RQ1iO2dO3S4QO2Q1GQ1BQ3iO2S4Rf2fkf0O6O2pB112FQ3XQ11Q3iQ11Q1=Q1CQ1GQ1Bg01jES4Sf0Q3gO2O2Q3UO3pB012AQ3XQ11Q3iQ11Q1=Q1CQ1GQ1Bf0O2Q3UO3pB012AQ2UQ1CQ4RO2Q4SQ3iQ3gO2g01jeQ3iQ3gQ3lQ3jQ3sQ3qQ3uQ3wQ2YQ1XQ1qfHO2S4TO1S4UQ1aQ2[Q1WQ4TO1O2S4VQ2YQ1XQ1:fmO2S4WO1S4XQ1aQ2[Q1WQ4WO1O2S4YQ41Q43Q44Q45Q2hQ42p-0Q11Q11Q4DQ2jQ4EQ4FQ11Q4GQ11Q1^O2S4ZQ4FQ11Q4HQ4IO3S4[O3Q4KO2Q2iQ2jO1O3S4\Q12Q2jO1g01kHS4]Q11Q4]Q11Q2kQ11f2O2f2g01kfS4^Q11O1O4f1Q4^Q11O1O4S4_Q2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4OQ1~Q2qO1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4MQ2oQ11O1Q2pQ2qQ2qQ2rg01lDS4`Q2oQ11O1Q2pQ2qQ2qQ2rf4O6Q2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2uQ11Q17O2S4aQ2wQ2xQ11Q2NO2S4bO4Q2zO7S4cO7S4dQ1~Q2qO1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2vQ46Q4aO4Q2zO7S4eQ1~Q2qO1Q4MQ2oQ11O1Q2pQ2qQ2qQ2rQ4OQ49O7O8O8O8Q30Q33pB2124pB2125pB2126pB0127i2G4__x2pB012Gi2H4__p1pB012Hp-0Q11Q11Q1aQ2[f0O2S4fQ1<f3Q1af2Q2NO2S4gO2S4hQ1=Q11f2f3O3S4iQ1<Q1aQ2[f3O2S4jQ2`f3Q3gO2O2pB1000pB1000pB1000pB1127pB112GpB112Hf0Q1aQ1HQ16O1Q1WQ1XQ1:frO2O1S4kO2Q4kQ1WQ1XQ1qfNO2O1f5f7f8O6S4lpB2128pB2129pB212:pB2129pB212DpB212;pB212<pB212=pB212EO3O6Q1hQ1BQ4RO2Q4<Q3iQ3lQ3jQ3sQ3qQ3uQ3wQ4UQ4VQ4XQ4YQ4>Q4AQ4BQ4CQ2hQ4@p-0Q11Q11Q4\Q12Q2jO1Q4_Q2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4OQ1~Q2qO1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4dQ1~Q2qO1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4eQ1~Q2qO1Q4PO8O8O8Q30Q33pB2124pB2125pB2126pB0127pB012GpB012Hp-0Q11Q11Q4fQ4hQ4iQ1<Q4jQ2`f3Q4?O2O2pB1000pB1000pB1000pB1127pB112GpB112HQ4lpB2128pB2129pB212:pB2129pB212DpB212;pB212<pB212=pB212EO2O6Q1=Q1Cg01lhS4mQ4RO1Q4RO3S4neQ4nQ3XQ1CQ3UQ1CQ1=g01mjS4og01neS4pg01oaS4qf4O1Q1OfnQ1jO2S4rf0O3g020VS4sfGO1O3pB012?Q3XQ1dQ36fmO1Q1dQ1=Q4oQ4pf0Q4rQ1GQ1BQ1WQ1XQ1qfGO2S4tO1S4uO2S4vO3Q4sfGO1O3pB012Fg00c?S4wQ1Cg021QQ1hQ1BQ3TO2S4xO1Q1CQ1=Q4oQ4pQ36fnO1f0Q4vO3Q4sfGO1O3pB012?g022ap,4segsfmQ4xQ1ufFO1fNfBO6g024<Q36fmO1Q4xQ1ufFO1O3g025TfGfkQ36fnO1Q1hQ1BQ4rO2S4yf0f;g027:S4zQ1<Q1[Q1\Q1]O1Q4tO2S4{Q1[Q4tQ1`O2S4|O2Q1<Q1aQ1HQ16O1Q4uO2S4}Q1aQ4uQ2NO2S4~O2Q2QQ4{Q4|Q4}Q4~Q2RQ2SQ11Q1[Q1WQ1aQ2TQ1\Q1]O1Q1HQ16O1Q2VQ4tQ4uQ2UQ11Q4uO2S50O<Q2RQ2SQ11Q1[Q1WQ1aQ2TQ4tQ4uQ50Q1`Q2NQ2XO<O6Q2HQ1=Q2SQ4tQ1XQ1:fkO2S51O3Q1=Q11Q4uQ1WQ51O1S52O3S53Q2RQ2SQ11Q1=Q2SO1Q1WQ1=Q11O1Q3kQ4tQ4uQ50Q51Q52Q2UQ11Q52O2O<f:O4S54Q53Q2HQ1<Q1[Q1\Q1]O1Q3xO2S55Q1[Q3xQ1`O2S56O2Q1<Q1aQ1HQ16O1Q3zO2S57Q1aQ3zQ2NO2S58O2S59Q2QQ55Q56Q57Q58Q2RQ2SQ11Q1[Q1WQ1aQ2TQ1\Q1]O1Q1HQ16O1Q2VQ3xQ3zQ2UQ11Q3zO2S5:O<Q2RQ2SQ11Q1[Q1WQ1aQ2TQ3xQ3zQ5:Q1`Q2NQ2XO<O6fXO4S5;Q59Q2YQ1XQ19Q1bQ19fmO2S5<O2S5=O1S5>Q1aQ2[Q1WQ5=O1O2S5?Q2YQ1XQ1qfJO2S5@O1S5AQ1aQ2[Q1WQ5@O1O2S5BQ2YQ1XQ1:foO2S5CO1S5DQ1aQ2[Q1WQ5CO1O2S5EQ11Q11Q4DQ2jQ4EQ4FQ11Q4GQ11Q1_O2Q4JO3Q4KO2Q4\O3Q12Q2jO1Q4_Q2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4MQ2oQ11O1Q2pQ2qQ2qQ2rQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q47Q2wQ4aO4Q2zO7Q4cO7Q1~Q2qO1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4eQ1~Q2qO1Q4MQ2oQ11O1Q2pQ2qQ2qQ2rQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q47Q2wQ2vO4Q2zO7Q2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2vQ2wQ4bO4Q2zO7O7O8O8Q30Q33pB2124pB2125pB2126pB0127pB012GQ11Q11Q1<Q1aQ1HQ16O1f1O2Q1af1Q2NO2O2Q1=Q11f1f2O3S5FQ1<Q1aQ1HQ16O1f2O2Q4gO2pB1000pB1000pB1127pB112Gf0Q1WQ1XQ1:fqO2O1S5GQ1WQ1XQ1qfMO2O1S5Hf4f5O4pB2128pB212DpB212;pB212<pB212=pB212EO4Q54Q53Q5;Q59Q5>Q5?Q5AQ5BQ5DQ5EQ11Q11Q11Q4DQ2jQ4EQ4FQ11g027eQ11g028NQ11Q1lO2Q4ZO3Q4[O3Q4KO2Q2iQ2jO1O3Q12Q2jO1Q4]Q11Q4]Q11Q2kQ11f3O2f2Q4^Q11O1O4f1Q4^Q11O1O4Q2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2uQ11Q15Q16O1O2S5IQ46Q4aO4Q2zO7Q1~Q2qO1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11g0297S5JQ11Q2vg029ZS5KQ11Q2xQ11Q1lO2S5LQ4aO3O3Q2wQ2xQ11Q1nO2S5MO4Q2zO7Q1~Q2qO1Q2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q5JQ11Q2vQ5KQ11Q5LQ5IO3O3Q2wQ5MO4Q2zO7O8O8Q30Q33pB2124pB2125pB2126pB0127pB012Gi2I4__x3pB012IQ11Q11Q11Q5FQ1aQ1gf1Q1kQ1lf3O2S5NO2Q1nO2Q1aQ1gf2Q5NO2Q1nO2pB1000pB1000pB1127pB112GpB112If0Q5GQ5HQ1hQ1BQ1OftQ1jO2O2f5fQO5pB2128pB212DpB212;pB212<pB212=pB212EQ1aQ1gQ4yQ1kQ1lQ4uO2O2Q37O2eQ54Q53Q5;Q59Q5>Q5?Q5AQ5BQ5DQ5EQ11Q2iQ2jO1Q12Q2jO1Q2lQ2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ2{Q1~Q2qO1Q2{O8Q30Q33pB2124pB2125pB2126pB0127S5OQ11Q34Q1af1Q2yO2pB1000pB1127S5Pf0Q1WQ1XQ19Q1bQ19fqO2O2O1fYO2pB2128pB212DpB212;pB212<pB212=pB212EQ1aQ3vQ1cO2eO9i2J3HinpB212JQ3Tg02:=Q3TO1O6Q4qQ3PO1g02;[S5Qp,4segsfmQ1KO3O6Q4mQ3UO1S5Rf0O6Q1=Q4oQ4pQ4qf3O1Q1OfmQ4QO2Q5RO3Q4sfFO1O3g02=4Q36fnO1fGfkf<O4Q1=Q11g02>QS5SfGO1Q1WQ1XQ19f3O2O1O3Q3XQ1dQ36foO1Q1dQ1=Q1>Q1:O1S5Tg02?JS5Uf0fIO2Q1FQ1:Q5<O2O3pB012Fg02@FQ36foO1fHflf=O4Q4qQ3Bp,4segsfoQ1KO3O1Q5Qp,4segsfoQ1KO3O6Q1=Q5TQ5UQ4qf5O1fHO2Q1FQ1:f4O2O3g02AfQ4qf6O1Q1OfpQ4QO2Q4mQ1GQ1BQ3~O2O1O3Q12Q1pQ1CQ2SO2S5VO1f6Q1:Q2UQ1:f0O2Q1=Q1:f7f0O3Q12Q19Q1=Q1:f9f0O3Q1=Q11Q5SfNO1Q1WQ1XQ19f1O2S5WO1O3Q1=Q5TQ5UQ4qf<O1fOO2Q1FQ1:f2O2O3Q21p,4segsfwfvQ1;fuftO2O4i2K2HgpB112Ki2L6HtotalpB112Li2M3EbspB112Mf1Q1=Q1:f8Q2iQ19O1S5XO3Q1=Q11Q5SfMO1Q1WQ1XQ19Q5XO2S5YO1S5ZO3Q1=Q5TQ5UQ4qf;O1fNO2Q1FQ1:Q5XO2O3g02Bkp,4segsfvfuQ1;ftfsO2Q1Kg02DDS5[f5g00@bS5\Q1GQ1BQ2[O2S5]Q2iQ1pQ1CQ1:O2O1S5^Q2iQ1qO1S5_Q5_Q2ig00C@S5`O1Q2iQ5VO1S5aO6S5bO2fuQ2ig00DWS5cO1foQ3CQ3DO1Q3EQ3Ff=fvf0O3Q3HQ1GQ1BfuO2S5dQ1OfwQ4QO2Q1GQ1BQ1WQ1XQ1qfPO2O1O2S5ef=fvf0O6O2Q3Np-0Q3EQ3OQ3Ff>fwf1O3Q3HQ1GQ1BfvO2Q1OfxQ1jO2Q1GQ1BQ1WQ1XQ1qfQO2O1O2f>fwf1O6f0Q1=Q3CQ3DO1f1g00LES5fQ3DQ5[f7Q5bO2fwQ2iQ5cO1O4O3S5gQ5gQ3Wp-0Q5gO2O9pB012>f;f0O1g02E?Q5dQ1OfwQ1jO2Q5ef=fvf0Q5dfPf?f>f9Q3XQ11Q5ZQ11Q1=Q11f0Q2[O3pB012AQ2UQ11Q2[O2S5hQ5SfPO1f2O6O<O2Q3EQ3FQ3Bp,4segsfwQ1KO3fvf0O3Q1=Q3CQ3DO1f0Q5fQ3DQ5[f6Q5bO2fvQ2iQ5cO1O4O3O2epB012Fg00QMS5iQ10Q12Q5cO1Q3XQ1:Q5XQ1:Q3EQ1<Q1=Q10f2fyO3S5jQ1MQ1<Q1=Q1:f0Q5XO3S5kQ1<Q1=Q5if3g00T4S5lQ5]O1S5mO3Q1=Q12Q5cO1f1Q2iQ5cO1O3S5nO2S5oO2Q1oQ2SQ2SQ1<Q1<Q1[Q1\Q1]O1f0O2S5pQ1[f0Q5WO2O2S5qQ1<Q1=Q5if4Q5lQ3eO1S5rO3S5sQ1=Q12Q5cO1f2g02FiS5tQ19Q5cg02GES5uQ1GQ1BfyO2O1S5vg02H;S5wQ19f0f1O3S5xO4O3O2O2i2N1kpB012NO2O2O2Q1<Q1=Q5if3g00XlS5yQ5[f9Q5bO2O1O3Q1<Q5jQ5nO2S5zO2O2pB0120Q3XQ5iQ5yQ5bO1S5{Q5iQ3EQ1<Q5jQ1MQ1<Q1=Q1:Q5XQ5XO3S5|Q5oO2Q1oQ2SQ2SQ1<Q1<Q5pQ1[f0Q5YO2O2S5}Q1<Q5sQ1=Q12Q5cO1f2Q5tQ19Q5cQ5vQ5wQ19f0Q5XO3S5~O4O3S60O2O2pB012NO2O2O2Q1<Q1=Q5if3f0O3Q5zO2O2i2O1rpB012OS61Q3XQ5iQ5bQ61g00ZAS62Q1<Q1=Q10f1fxO3S63Q1MQ1<Q5|Q1<Q1=Q5if2Q5bO3S64Q1=Q12Q5cO1f0Q2iQ5cO1O3S65O2O2Q1oQ2SQ2SQ1<Q5}Q1<Q1=Q5if3Q5\Q3eQ5^Q5_Q5_Q2iQ5`O1Q5aO6S66O3Q1=Q12Q5cO1f1Q5tQ19Q5cQ5uQ1GQ1BfxO2O1S67Q5~O4O3S68O2O2pB012NO2O2O2S69Q1<Q1=Q5if3Q5bO3S6:Q5zO2pB1000Q1<Q64Q1<Q63Q65O2S6;O2S6<Q1<Q5jQ1MQ1<Q5|Q1<Q6:Q5nO2O2Q1oQ2SQ2SQ1<Q5}Q1<Q1=Q5if4Q66O3Q60O2O2pB012NO2O2S6=O2pB1000Q69Q1<Q5jQ6=Q1<Q1=Q5if4Q5bO3S6>Q1<Q1=Q10f3fzO3S6?Q1=Q12Q5cO1f2Q2iQ5cO1O3S6@O2O2f0Q1=Q10f4f{O3Q3XQ10f|Q10Q1MQ1<Q5|Q1<Q1=Q5if7Q5bO3Q1=Q12Q5cO1f5Q2iQ5cO1O3S6AO2O2S6BQ1oQ2SQ2SQ1<Q5}Q1<Q1=Q5if8Q66O3Q1=Q12Q5cO1f6Q5tQ19Q5cQ5uQ1GQ1Bf}O2S6CO1S6DQ5~O4O3O2O2pB012NO2S6EO2Q1<Q1=Q5if8Q5bO3S6FQ1<Q1=Q10f1f~O3Q1=Q12Q5cO1f6Q2iQ5cO1O3S6GO2O2pB1000i2P3mo'pB012PQ1MQ1<Q5|Q1<Q1=Q5if6Q5bO3Q1=Q12Q5cO1f4Q2iQ5cO1O3S6HO2O2Q1oQ2SQ2SQ1<Q5}Q1<Q1=Q5if7Q66O3Q1=Q12Q5cO1f5Q5tQ19Q5cQ5uQ1GQ1Bf|O2S6IO1Q5~O4O3O2O2pB012NO2O2Q1MQ6BQ6EQ1<Q6FQ1<Q1=Q10f~f~O3Q6GO2O2f0Q1<Q5|Q1<Q6FQ6GO2O2Q1<Q5|Q1<Q1=Q5if9Q5bO3Q1=Q12Q5cO1f7Q2iQ5cO1O3S6JO2Q1<Q1=Q5if:Q5bO3Q1<Q1=Q10p+01Ap+01AO3Q1=Q12Q5cO1f8Q2iQ5cO1O3S6KO2O2S6Lf0Q5|Q1<Q1=Q5if<Q5bO3Q1=Q12Q5cO1f:Q2iQ5cO1O3S6MO2Q1<Q1=Q5if=Q5bO3Q1=Q12Q5cO1f;Q2iQ5cO1O3Q1<Q1=Q5if>Q5bO3Q1<Q1=Q10p+01Ep+01EO3Q1=Q12Q5cO1f<Q2iQ5cO1O3O2O2S6Nf0Q1=Q5if?Q5bO3Q3XQ5iQ5bQ5iQ1=Q12Q5cO1f?Q2iQ5cO1O3Q1<Q1=Q5if1Q5bO3S6OQ1<Q1=Q10p+01Ip+01IO3S6PQ1=Q12Q5cO1f@Q2iQ5cO1O3O2O2pB1000i2Q3rsppB012QQ1=Q12Q5cO1f>Q2iQ5cO1O3Q3XQ12Q5cO1Q2iQ5cO1Q12Q5cO1Q1<Q1=Q5iQ5bQ5bO3S6QQ1<Q6PQ65O2O2i2R3evspB012RQ62Q6QQ1<Q1=Q10p+01Hp+01HO3S6RQ1=Q12Q5cO1Q2iQ5cO1Q2iQ5cO1O3S6SO2Q2UQ5iQ5bO2S6TQ62Q6RQ6SQ2UQ10p+01HO2Q2UQ12Q5cO1Q2iQ5cO1O2S6UO4O4f?f0O6i2S1HpB012Sf@f0O6pB012Sf1f0O2n2101000010121000000pB012Si2T2_HpB012Tf1f0O2n2011000010121000000pB012Sf0O1Q1oQ2SQ2SQ1<Q5}Q1<Q1=Q5if9Q66O3Q1=Q12Q5cO1f7Q5tQ19Q5cQ5uQ1GQ1Bf~O2O1S6VQ5~O4O3S6WO2O2pB012NO2Q1oQ2SQ2SQ1<Q5}Q1<Q1=Q5if:Q66O3Q1=Q12Q5cO1f8Q5tQ19Q5cQ5uQ1GQ1Bp+01@O2O1S6XQ5~O4O3O2O2pB012NQ6Lf0Q2SQ1<Q5}Q1<Q1=Q5if<Q66O3Q1=Q12Q5cO1f:Q5tQ19Q5cQ5uQ1GQ1Bp+01BO2O1S6YQ5~O4S6ZO3O2O2Q1<Q1<Q1[Q1\Q1]O1f1O2S6[Q1[f1Q5YO2O2Q1<Q1=Q5if=Q5\Q1GQ1BQ1Wf1O1O2S6\Q5^Q5_Q5_Q2iQ5`O1Q5aO6O3Q1=Q12Q5cO1f;Q5tQ19Q5cQ5uQ1GQ1Bp+01CO2O1S6]Q5wQ19f1Q5XO3O4O3O2Q6Nf0Q1<Q1[Q1\Q1]O1f3O2S6^Q1[f3Q5YO2O2Q1<Q1=Q5if@Q5\Q1GQ1BQ1Wf4O1O2S6_Q5^Q5_Q5_Q2iQ5`O1Q5aO6O3Q1=Q12Q5cO1f>Q5tQ19Q5cQ5uQ1GQ1Bp+01FO2O1S6`Q5wQ19f4Q5XO3O4O3O2Q2HQ1<Q1[Q1\Q1]O1f5O2S6aQ1[f5Q1]O2S6bO2Q1<Q1aQ1HQ16O1Q1Wf5O1O2S6cQ1aQ1Wf5O1Q2[O2S6dO2S6eQ2QQ6aQ6bQ6cQ6dQ2RQ2SQ11Q1[Q1WQ1aQ2TQ1\Q1]O1Q1HQ16O1Q2Vf5Q1Wf5O1Q2UQ11Q1Wf5O1O2S6fO<Q2RQ2SQ11Q1[Q1WQ1aQ2Tf5Q1Wf5O1Q6fQ1]Q2[Q5hO<O6f1O4Q6eQ2HQ1=Q2SQ1XQ1qfbO2S6gQ1XQ1:p+01GO2S6hO3Q1=Q11Q1WQ6gO1S6iQ1WQ6hO1S6jO3S6kQ2RQ2SQ11Q1=Q2SO1Q1WQ1=Q11O1Q3kQ6gQ6iQ2UQ11Q6iO2Q6hQ6jQ2UQ11Q6jO2O<fUO4Q6kQ2HQ1<Q1[Q1\Q1]O1Q1XQ1:p+01HO2S6lO2S6mQ1[Q6lQ1`O2S6nO2Q1<Q1aQ1HQ16O1Q1WQ6lO1S6oO2S6pQ1aQ6oQ2NO2S6qO2S6rQ2QQ6mQ6nQ6pQ6qQ2RQ2SQ11Q1[Q1WQ1aQ2TQ1\Q1]O1Q1HQ16O1Q2VQ6lQ6oQ2UQ11Q6oO2S6sO<Q2RQ2SQ11Q1[Q1WQ1aQ2TQ6lQ6oQ6sQ1`Q2NQ2XO<O6fsO4Q6rQ2YQ1XQ19Q1bQ19p+01IO2S6tO2S6uO1Q1aQ2[Q1WQ6uO1O2Q2YQ1XQ1qfeO2S6vO1Q1aQ2[Q1WQ6vO1O2Q2Yf:O1Q1aQ2[Q1Wf:O1O2Q2YQ1XQ1:p+01LO2S6wO1Q1aQ2[Q1WQ6wO1O2Q2YQ5YO1Q1aQ2[Q5ZO2p-0Q11Q2iQ2jO1Q12Q2jO1Q4]Q11Q4]Q11Q4^Q11O1f1Q2lO4f1Q4^Q11O1O4Q2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4MQ2oQ11O1Q2pQ2qQ2qQ2rQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q47Q2wQ2uQ11Q1UO2S6xO4Q2zO7Q2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q6xQ2wQ4NO4Q2zO7O7Q1~Q2qO1Q4`Q2oQ11O1Q2pQ2qQ2qQ2rf3O6O8Q30Q33pB2124pB2125pB2126pB0127pB012Hp-0Q11Q1<Q1aQ1HQ16O1f0O2Q1af0Q2[O2O2f2pB1000pB1127pB112Hf0Q1<Q1=Q5ifJQ5bO3Q1<Q1=Q10p+01Qp+01QO3Q1=Q12Q5cO1fHQ2iQ5cO1O3O2O2Q1Wf>O1f8O3pB2128i2U5cstr3pB212Ui2V5cstr2pB212VpB212DpB212;pB212<pB212=pB212Ei2W3Hk0pB212WpB012Ti2X2HkpB012Xf1f0O2n2011000010121000000pB012SpB012Nf1f0O2n201100001012112C000pB012Sf0O1n211100001021100011000pB012Sf5f0O6pB012Sf1f0O2n2011000010121000000pB012SQ6<Q1<Q6:Q5zQ1<Q6?Q1MQ1<Q5|Q1<Q6>Q6@O2O2Q1oQ2SQ2SQ1<Q5}Q1<Q1=Q5if5Q66O3Q1=Q12Q5cO1f3Q5tQ19Q5cQ5uQ1GQ1BfzO2O1Q5~O4O3O2O2pB012NO2O2O2f0Q1=Q5if5Q5bO3Q3XQ5iQ5bQ5iQ1<Q1=Q10f6f}O3S6yQ6AO2Q1<Q1=Q10f7f~O3S6zQ1MQ1<Q5|Q1<Q6OQ6GO2O2Q1oQ2SQ2SQ1<Q5}Q1<Q1=Q5if2Q66O3Q6WO2O2pB012NO2O2O2pB1000pB012QQ1<Q1=Q10f5f|O3Q6HO2Q1<Q6yQ6AQ1<Q6zQ1MQ1<Q5|Q1<Q6QQ6GO2O2Q1oQ2SQ2SQ1<Q5}Q1<Q1=Q5iQ5bQ66O3S6{Q6WO2O2pB012NO2O2O2f0Q1=Q10f8p+01@O3Q3XQ10p+01AQ10Q1=Q12Q5cO1f9Q2iQ5cO1O3Q1<Q1=Q10f1p+01CO3Q1MQ1<Q5|Q1<Q6QQ6MO2O2Q1oQ2SQ2SQ1<Q5}Q1<Q6{Q1=Q12Q5cO1f;Q5tQ19Q5cQ6]Q5~O4S6|O3O2O2pB012NO2O2O2pB1000pB012PQ6KQ3XQ12Q5cO1Q2iQ5cO1Q12Q5cO1Q1<Q1=Q10p+01Cp+01CO3Q1MQ1<Q5|Q1<Q6QQ65O2O2Q1oQ2SQ2SQ1<Q5}Q1<Q6{Q1=Q12Q5cO1f1Q6|O3O2O2pB012NO2O2O2pB012RQ62Q1=Q10p+01Bp+01BO3Q1MQ1<Q5|Q1<Q6QQ6SO2S6}O2S6~Q1oQ2SQ2SQ1<Q5}Q1<Q6{Q1=Q12Q5cO1Q2iQ5cO1Q6ZO3O2O2pB012NO2S70O2Q2UQ10p+01BO2g02HZQ6~Q70Q62Q5|Q6}Q2UQ1:Q5XO2Q62Q6QQ6SQ6TQ6UO4O4O3O4f9f0O6pB012Sf9f0O6pB012Sf1f0O2n2001000010121000000pB012Sf6f0O6pB012Sf1f0O2n2101000010121000000pB012SO4Q3EQ1<Q63Q1MQ1<Q5|Q1<Q1=Q5if2Q5mO3Q65O2S71O2Q1oQ2SQ2SQ1<Q5}Q1<Q1=Q5if3Q5rO3S72Q68O2O2pB012NO2O2O2Q6<O2eQ5{g00[6Q5]Q5^Q5_O3O6Q5yQ5[f8Q5bO2O1S73g02I4f8Q5bO2O6f>f5O6Q3EQ1<Q63Q1MQ1<Q1=Q1:Q1bQ19fvO2Q5XO3Q71O2Q1oQ2SQ2SQ1<Q1<Q5pQ1[f0Q1XQ19Q1bQ19fwO2S74O2O2O2Q1<Q72Q1=Q12Q5cO1f1Q5tQ19Q5cQ67Q5wQ19f0Q74O3O4O3O2O2pB012NO2O2O2Q1<Q1=Q5if2Q73O3Q6;O2S75O2eQ3Eg00\TS76Q1;fwfvO2fxf2f1f0O5Q75O2epB012RpB012PpB012QfHfIO=pB012KpB012LpB012MQ19Q1:Q1=Q1:f<Q4DQ19f1f0O3O3Q1=Q11Q5SfQO1Q1WQ1XQ19Q4DQ19f2f1O3O2O1O3Q1=Q5TQ5UQ4qf?O1fRO2Q1FQ1:Q4DQ19f3f2O3O2O3Q3XQ1:Q4DQ19f4f3O3Q1:Q1=Q5TQ5UQ4qfAO1fTO2Q1FQ1:f0O2O3i2Y1lpB012Yf0f?f2O6Q1=Q5TQ5UQ4qf@O1fSO2Q1FQ1:f?O2O3Q3XQ1:Q4DQ19f5f4O3Q1:Q1=Q11Q5SfUO1Q1wO3pB012Yf2f@f3O6Q1=Q11Q5SfTO1Q1WQ1XQ19f@O2O1O3Q3XQ1:Q4DQ19f6f5O3S77Q1:Q1aQ1HQ16O1Q1wO2pB0120Q4zQ1aQ1HQ16O1Q1WQ1\Q1XQ19f5O2S78O1S79O1S7:O2Q1aQ1HQ16O1Q1gQ1WQ78O1S7;Q1HQ16O1O2S7<O2Q2RQ11Q11Q1aQ11f0pB012CQ1aQ11Q11g02JVQ1af1f0O2O1pB012BpB012CQ1HQ16O1Q1HQ16O1Q2VQ7:Q7<g02K4S7=Q2SQ11Q11Q11Q1WQ1WQ11f0pB012CQ11f0pB012CQ2SQ2UQ11Q1Wf0O1O2pB012CQ79Q7<Q7=Q2SQ2SQ11Q11Q1\Q1WQ1WQ11Q1gf0Q1HQ16O1O2pB012Cg02KYQ78Q7;Q2UQ11Q7;O2O<O<O<Q2HQ1=Q2SQ1XQ1qfUO2S7>Q1XQ1:fyO2S7?O3Q1=Q11Q1WQ7>O1S7@Q1WQ7?O1S7AO3S7BQ2RQ2SQ11Q1=Q2SO1Q1WQ1=Q11O1Q3kQ7>Q7@Q2UQ11Q7@O2Q7?Q7AQ2UQ11Q7AO2O<fHO4Q7BQ2HQ1<Q1[Q1\Q1]O1Q1XQ1:fzO2S7CO2S7DQ1[Q7CQ1`O2S7EO2Q1<Q1aQ1HQ16O1Q1WQ7CO1S7FO2S7GQ1aQ7FQ2NO2S7HO2S7IQ2QQ7DQ7EQ7GQ7HQ2RQ2SQ11Q1[Q1WQ1aQ2TQ1\Q1]O1Q1HQ16O1Q2VQ7CQ7FQ2UQ11Q7FO2S7JO<Q2RQ2SQ11Q1[Q1WQ1aQ2TQ7CQ7FQ7JQ1`Q2NQ2XO<O6ffO4Q7IQ2YQ1XQ19Q1bQ19f{O2O2S7KO1Q1aQ2[Q1WQ7KO1O2Q2YQ1XQ1qfXO2S7LO1Q1aQ2[Q1WQ7LO1S7MO2Q2YQ1XQ19fEO2S7NO1Q1aQ2[Q1WQ7NO1O2Q2YQ1XQ1:f~O2S7OO1Q1aQ2[Q1WQ7OO1O2Q2YQ1XQ19f;O2S7PO1Q1aQ2[Q1WQ7PO1O2Q11Q2iQ2jO1Q12Q2jO1Q2lQ2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4OQ1~Q2qO1Q2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q47Q2wQ5JQ11Q2vQ47O3O4Q2zO7O8Q30Q33pB2124pB2125pB2126pB0127Q11Q4fQ1aQ1HQ16O1Q1gf1Q1HQ16O1O2O2pB1000pB1127f0Q1WQ1XQ19f=O2O1f1O2pB2128pB212UpB212VpB212DpB212;pB212<pB212=pB212EO4Q1aQ1HQ16O1Q1WQ1XQ19Q77O2O1O2efAf4O6Q1aQ1HQ16O1Q1WQ1XQ19fAO2O1O2Q3CQ3DO1Q3EQ3FfDf}f0O3S7QQ3HQ6IQ1Of~Q4QO2Q1GQ1BQ1WQ1XQ1qfWO2S7RO1S7SO2S7TfDf}f0O6O2Q3Np-0Q3EQ3OQ3FfEf~f1O3Q3HQ6CQ1Op+01@Q1jO2Q1GQ1BQ7MO2fEf~f1O6f0Q1oQ2SQ2SQ1<Q1<Q5pQ1[f0Q7NO2O2Q1=Q3CQ3DO1f2Q5fQ3DQ5\Q3eQ5^Q5_Q5_Q2iQ5`O1g02L=S7UQ5Vf?g02LZS7VfYf0O2O3O6p+01@Q5tQ19Q5cQ6VQ5wQ19f0fEO3O4O4O3O2pB012NO2S7WQ7WQ3Wp-0Q7WO2O9pB012>fBf0O1g02M\Q6IQ1Of~Q1jO2Q7TfDf}f0Q6IfWfCfFfEg02OAf}fQO2f@Q3XQ11Q1WQ1XQ19fCO2O1S7XQ11Q1af0Q1cO2pB012AQ2HQ1=Q2SQ7RQ1XQ1:f{O2S7YO3Q1=Q11Q7SQ1WQ7YO1S7ZO3S7[Q2RQ2SQ11Q1=Q2SO1Q1WQ1=Q11O1Q3kQ7RQ7SQ2UQ11Q7SO2Q7YQ7ZQ2UQ11Q7ZO2O<fJO4Q7[Q2HQ1<Q1[Q1\Q1]O1Q1XQ1:f|O2S7\O2S7]Q1[Q7\Q1`O2S7^O2Q1<Q1aQ1HQ16O1Q1WQ7\O1S7_O2S7`Q1aQ7_Q2NO2S7aO2S7bQ2QQ7]Q7^Q7`Q7aQ2RQ2SQ11Q1[Q1WQ1aQ2TQ1\Q1]O1Q1HQ16O1Q2VQ7\Q7_Q2UQ11Q7_O2S7cO<Q2RQ2SQ11Q1[Q1WQ1aQ2TQ7\Q7_Q7cQ1`Q2NQ2XO<O6fhO4Q7bQ2YQ1XQ19Q1bQ19f}O2O2S7dO1Q1aQ2[Q1WQ7dO1O2Q2YQ1XQ1qfZO2S7eO1Q1aQ2[Q1WQ7eO1O2Q2YQ1XQ1:p+01@O2S7fO1Q1aQ2[Q1WQ7fO1O2Q5OQ5Pf0Q1WQ1XQ19Q1bQ19p+01BO2O2O1fiO2pB2128pB212DpB212;pB212<pB212=pB212EQ1aQ7XQ1cO2eQ5SfWO1f2O6f3f1O@O2pB012FQ3CQ3DO1Q3EQ7QQ1oQ2SQ2SQ1<Q1<Q5pQ1[f0Q1XQ19fDO2O2O2Q1=Q3CQ3DO1f1Q5fQ3DQ5\Q3eQ5^Q5_Q5_Q2iQ5`O1Q7UQ5Vf>Q7VfXf0O2O3O6f~Q5tQ19Q5cQ6DQ5wQ19f0fDO3O4O4O3O2pB012NO2O2pB112Fg00Z\S7gQ1CQ1CQ1<Q1=Q1DQ1Ep+01@O1Q1FQ1Cf0O2O3Q1<Q3DQ10Q12Q5cO1Q3FQ3Bp,4segsp+01Cf3O3p+01BQ5fQ3Df2f1f0O4S7hO3Q76Q1;p+01Bp+01AO2p+01CQ5yf3O1f2f1O5pB1000pB112RpB112Pi2Z3effpB112ZQ1<Q5iQ10Q12Q5cO1Q76Q1;p+01Ap+01@O2S7ip+01Bf2f1f0O5S7jQ1oQ5iQ5iQ1<Q1=Q5iQ5yf0O1f4O3S7kQ3FQ3Bp,4segsp+01Ef5O3p+01DQ5fQ5if0f3f2O4S7lO3O2pB012ZO2pB1000pB112RpB112PpB112QQ1<g00^oS7mQ3FQ3Bp,4segsp+01@f0O3f~g00_HS7nQ3DO1O3O1Q5iQ10Q12Q5cO1Q7jQ1<Q1=Q1DQ1}f2O1Q20O3Q1|f2O1O2S7opB1000pB112RpB112PpB112QO2O2O2O2i2[2x8pB012[Q1KQ62Q1=Q1DQ1Ef~O1Q1LO3Q1<Q3DQ10Q12Q5cO1Q3FQ3Bp,4segsp+01BQ1KO3p+01AQ7hO3S7pQ76Q7ip+01BQ5yf3O1f2f1O5pB1000pB112RpB112PpB112ZS7qQ1<Q5iQ10Q12Q5cO1Q76Q1;p+01@f~O2p+01Af2f1f0O5S7rQ1oQ5iQ5iQ1<Q7kQ3FQ3Bp,4segsp+01DQ1KO3p+01CQ7lO3O2pB012ZO2pB1000pB112RpB112PpB112QS7sQ1<Q7mQ3FQ3Bp,4segsf~Q1KO3f}Q7nQ3DO1O3S7tO1S7uQ5iQ10Q12Q5cO1Q7rQ7opB1000pB112RpB112PpB112QS7vO2S7wO2S7xO2fwQ62Q7qQ7xQ3DQ10Q12Q5cO1Q7pQ3CQ3DO1Q1<Q3FfIp+01Cf0O3Q1oQ2SQ2SQ1<Q1<Q5pQ1[f0Q1XQ19fJO2S7yO2O2S7zQ1=Q3CQ3DO1f2Q5fQ3DQ5\Q3eQ5^Q5_Q5_Q2iQ5`O1Q7UQ5VfDQ7Vf^f0O2O3O6p+01EQ5tQ19Q5cQ5uQ1GQ1Bp+01DO2O1S7{Q5wQ19f0fJO3O4O4S7|O3O2pB012NO2pB1000S7}Q1oQ2SQ2SQ1<Q1<Q5pQ1[f0Q1XQ19fIO2O2O2S7~Q1=Q3CQ3DO1f1Q5fQ3DQ5\Q3eQ5^Q5_Q5_Q2iQ5`O1Q7UQ5VfCQ7Vf]f0O2O3O6p+01DQ5tQ19Q5cQ6]Q5wQ19f0fIO3O4O4S80O3O2pB012NO2Q3FfJp+01Df1O3S81pB1000Q81Q1oQ2SQ2SQ1<Q1<Q5pQ1[f0Q1XQ19fKO2O2O2Q1=Q3CQ3DO1f3Q5fQ3DQ5\Q3eQ5^Q5_Q5_Q2iQ5`O1Q7UQ5VfEQ7Vf_f0O2O3O6p+01FQ5tQ19Q5cQ5uQ1GQ1Bp+01EO2O1Q5wQ19f0fKO3O4O4O3O2pB012NO2pB1000f5f0O1f1n2111000010120000000pB012FQ3CQ3DO1Q7}pB112Ff0Q5fQ3Df4f3f2O4f1O2Q1oQ2SQ2SQ1<Q7~Q1=Q3CQ3DO1Q5fQ3Df5f4f3O4Q80O3O2pB012NO2Q1oQ2SQ2SQ1<Q7zQ1=Q3CQ3DO1Q5fQ3Df6f5f4O4Q7|O3O2pB012NQ76Q1;p+01Dp+01CO2p+01EQ5yf6O1f5f4O5f0Q2SQ1<Q1<Q5pQ1[f0Q1XQ19fLO2S82O2O2Q1=Q3CQ3DO1Q5fQ3Df8f7f6O4Q5fQ3DQ5\Q3eQ5^Q5_Q5_Q2iQ5`O1Q7UQ5VfFQ7Vf`f0O2O3O6p+01GQ5tQ19Q5cQ6`Q5wQ19f0fLO3O4O4O3O2Q1<Q1<Q6[Q1[f1Q1XQ19fMO2O2O2Q1=Q3CQ3DO1Q5fQ3Df9f8f7O4Q5fQ3DQ5\Q6\Q5^Q5_Q5_Q2iQ5`O1Q7UQ5VfGQ7Vfaf1O2O3O6p+01HQ5tQ19Q5cQ5uQ1GQ1Bp+01GO2O1S83Q5wQ19f1fMO3O4O4O3Q76Q1;p+01Hp+01GO2p+01IQ5yf:O1f9f8O5f0Q1<Q6^Q1[f3Q1XQ19fOO2O2O2Q1=Q3CQ3DO1Q5fQ3Df<f;f:O4Q5fQ3DQ5\Q6_Q5^Q5_Q5_Q2iQ5`O1Q7UQ5VfJQ7Vfdf4O2O3O6p+01KQ5tQ19Q5cQ5uQ1GQ1Bp+01JO2O1S84Q5wQ19f4fPO3O4O4O3g00agQ3Df=Q5\Q1GQ1BQ1Wf5O1O2S85Q5^Q5_Q5_Q2iQ5`O1Q7UQ5VfKQ7Vfef5O2O3O6S86f<p+01Lf;Q5tQ19Q5cQ5uQ1GQ1Bp+01KO2O1S87Q5wQ19f5fQO3O4S88f0O8Q1<Q1=Q3Df=Q86O3Q1<Q1=Q10f<p+01LO3Q1=Q12Q5cO1f;Q88O3O2O2Q1<Q1=Q3Df>Q5\Q1GQ1BQ1Wf6O1O2Q5^Q5_Q5_Q2iQ5`O1Q7UQ5VfLQ7Vfff6O2O3O6O3Q1<Q1=Q10f=p+01MO3Q1=Q12Q5cO1f<Q5tQ19Q5cQ5uQ1GQ1Bp+01LO2O1Q5wQ19f6fRO3O4O3O2Q76Q1;p+01Mp+01LO2p+01NQ5yf?O1f>f=O5f0Q1=Q3Df@Q5\Q1GQ1BQ1Wf8O1O2S89Q5^Q5_Q5_Q2iQ5`O1Q7UQ5VfNQ7Vfhf8O2O3O6O3Q3XQ3DQ5\Q1GQ1BQ1Wf9O1O2S8:Q5^Q5_Q5_Q2iQ5`O1Q7UQ5VfOQ7Vfif9O2O3O6Q3DQ1<Q1=Q10fAp+01QO3S8;Q1=Q12Q5cO1f@Q5tQ19Q5cQ5uQ1GQ1Bp+01PO2O1Q5wQ19f:fVO3O4O3S8<O2Q76Q1;p+01Qp+01PO2S8=p+01RQ5yf1O1fBfAO5pB1000pB012ZQ1<Q1=Q10f@p+01PO3Q1=Q12Q5cO1f?Q5tQ19Q5cQ5uQ1GQ1Bp+01OO2O1S8>Q5wQ19f9fUO3O4O3O2Q1<Q8;Q8<Q76Q8=p+01RQ5yQ5\Q1GQ1BQ1Wf;O1O2S8?Q5^Q5_Q5_Q2iQ5`O1Q7UQ5VfQQ7Vfkf;O2O3O6O1fBfAO5f0Q1=Q10fCp+01SO3Q3XQ10p+01TQ10Q1=Q12Q5cO1fDQ5tQ19Q5cQ5uQ1GQ1Bp+01TO2O1S8@Q5wQ19f>fZO3O4S8AO3Q76Q1;p+01Up+01TO2S8Bp+01VQ5yQ5\Q1GQ1BQ1Wf?O1O2Q5^Q5_Q5_Q2iQ5`O1Q7UQ5VfUQ7Vfof?O2O3O6O1S8Cf1fEO5pB1000pB012PQ1=Q12Q5cO1fCQ5tQ19Q5cQ5uQ1GQ1Bp+01SO2O1S8DQ5wQ19f=fYO3O4O3Q3XQ12Q5cO1Q8AQ12Q5cO1Q76Q8Bp+01VQ8Cp+01Vf0O5pB012RQ62Q1=Q10p+01Up+01UO3S8EQ1MQ1<Q1=Q1:fZQ5XO3Q1<Q1=Q5iQ5yQ5\Q1GQ1BQ1Wf>O1O2S8FQ5^Q5_Q5_Q2iQ5`O1Q7UQ5VfTQ7Vfnf>O2O3O6O1S8GQ5mO3Q1=Q12Q5cO1Q8AQ2iQ5cO1O3O2S8HO2S8IQ1oQ2SQ2SQ1<Q1<Q5pQ1[f0Q1XQ19f[O2O2O2S8JQ1<Q1=Q5iQ8CQ5rO3S8KQ1=Q12Q5cO1Q5tQ19Q5cQ5uQ1GQ1Bp+01UO2O1S8LQ5wQ19f?f[O3O4S8MQ5tQ19Q5cQ8LQ5wQ19f0f[O3O4S8NO3O2O2pB012NS8OO2S8PO2Q2UQ10p+01UO2g02P\Q8IQ8PQ7gQ2SQ8Of>Q62Q1<Q1[Q1\Q1]O1f>O2Q1[f>Q1XQ19fZO2S8QO2O2Q1<Q1=Q5iQ8GQ5lQ8FO1S8RO3S8SQ1=Q12Q5cO1Q8AQ8AO3S8TO2f:Q62Q8SQ8TQ2UQ5iQ8RO2Q2UQ12Q5cO1Q8AO2O4O4O4O3O4Q1<Q8EQ1MQ1<Q1=Q1:Q1bQ19p+01SO2S8UQ5XO3Q8HO2Q1oQ2SQ2SQ1<Q1<Q5pQ1[f0Q1XQ19Q1bQ19p+01TO2S8VO2O2O2Q1<Q8KQ1=Q12Q5cO1Q8MQ5tQ19Q5cQ8LQ5wQ19f0Q8VO3O4O3O2O2pB012NO2O2O2eQ76Q1;p+01Tp+01SO2p+01UQ8Gp+01UQ8AO5efDf0O6pB012SfDf0O6pB012Sf1f0O2n2001000010121000000pB012SfAf0O6pB012Sf1f0O2n2101000000121000000i2\2HspB212\pB012\pB012Xf1f0O2n2011000000121000000pB012SpB012Nf1f0O2n201100000012112C000pB212\pB212SpB012\pB012RpB012PpB012ZQ62Q7sQ7wQ5iQ10Q12Q5cO1Q7rQ1<Q1=Q10f2p+01BO3S8WQ1bQ19p+01@O2Q1:Q1MQ1<Q5kQ1<Q1=Q5if4Q5mO3Q6@O2O2Q1oQ2SQ2SQ1<Q5qQ1<Q1=Q5if5Q5rO3Q1=Q12Q5cO1f3Q5tQ19Q5cQ6]Q5xO4O3O2O2pB012NO2O2pB2120S8XQ1oQ5iQ5iQ1<Q1=Q5iQ5yf0O1f5O3Q3FQ3Bp,4segsp+01EQ1KO3p+01DQ5fQ5if0f4f3O4O3O2pB012ZO2f0Q1=Q10f4p+01DO3S8YQ3XQ10p+01EQ10Q1bQ19p+01DO2S8ZQ1:Q1MQ1<Q5kQ1<Q1=Q5if8Q5mO3Q6GO2S8[O2Q1oQ2SQ2SQ1<Q5qQ1<Q1=Q5if9Q5rO3S8\Q1=Q12Q5cO1f7Q5tQ19Q5cQ83Q5xO4O3O2O2pB012NO2O2pB2120S8]Q1oQ5iQ5iQ1<Q1=Q5iQ5yf0O1f9O3S8^Q3FQ3Bp,4segsp+01IQ1KO3S8_p+01HQ5fQ5if0f2f7O4O3O2pB012ZO2pB1000pB012PQ1bQ19p+01CO2Q1:Q1MQ1<Q5kQ1<Q1=Q5if7Q5mO3Q6AO2S8`O2Q1oQ2SQ2SQ1<Q5qQ1<Q1=Q5if8Q5rO3S8aQ1=Q12Q5cO1f6Q5tQ19Q5cQ6`Q5xO4O3O2O2pB012NO2O2pB2120S8bQ1MQ1<Q1=Q1:Q8ZQ5XO3Q8`O2Q1oQ2SQ2SQ1<Q1<Q5pQ1[f0Q1XQ19Q1bQ19p+01EO2S8cO2O2O2Q1<Q8aQ1=Q12Q5cO1f6Q5tQ19Q5cQ6`Q5wQ19f0Q8cO3O4O3O2O2pB012NO2Q1oQ5iQ5iQ1<Q8^Q3FQ8_p+01HQ5fQ5if0p+01Hf7O4O3O2pB012ZO2f0Q1<Q1=Q1:Q8cQ5XO3Q8[O2Q1<Q1=Q1:Q1bQ19p+01FO2S8dQ5XO3Q1<Q1=Q5if9Q5mO3Q6JO2Q1oQ5iQ5iQ1<Q1=Q5iQ5yf0O1f;O3Q3FQ3Bp,4segsp+01KQ1KO3p+01JQ5fQ5if0p+01Jf9O4O3O2pB012ZO2S8ef0Q1=Q1:Q1bQ19p+01HO2Q5XO3Q1<Q1=Q5if<Q5mO3Q6MO2g00e0S8fQ1oQ5iQ5iQ1<Q1=Q5iQ5yf0O1f>O3Q3FQ3Bp,4segsp+01NQ1KO3p+01MQ5fQ5if0p+01Mf<O4O3O2pB012ZO2Q4wQ1:fQQ1:Q5kpB0120f1Q4DQ19fFfEO3S8gfDO6Q1=Q1:Q8gQ5XO3Q4wQ1:Q4DQ19fGfFO3Q1:Q12Q19p-0f0g00c[S8hQ2fn10112Y00020020000000i2]1epB012]Q1SQ5Xf0O6Q8hQ8fQ8hf0O2S8ipB212Si2^4HnilpB212^O2pB012TpB012^f1f0O2n2001000000121000000pB012Sf0O1Q1oQ2SQ2SQ1<Q1<Q5pQ1[f0Q1XQ19Q8dO2O2O2Q1<Q8\Q1=Q12Q5cO1f7Q5tQ19Q5cQ83Q5wQ19f0Q8dO3O4O3O2O2pB012NO2Q1oQ2SQ2SQ1<Q1<Q5pQ1[f0Q1XQ19Q1bQ19p+01GO2S8jO2O2O2Q1<Q1=Q5if:Q5rO3Q1=Q12Q5cO1f8Q5tQ19Q5cQ5uQ1GQ1Bp+01HO2O1S8kQ5wQ19f0Q8jO3O4O3O2O2pB012NQ8ef0Q2SQ1<Q1<Q5pQ1[f0Q6uO2O2Q1<Q1=Q5if<Q5rO3Q1=Q12Q5cO1f:Q5tQ19Q5cQ84Q5wQ19f0Q6tO3O4O3O2O2Q1<Q1<Q6[Q1[f1Q1XQ19Q1bQ19p+01JO2S8lO2O2O2Q1<Q1=Q5if=Q5lQ6\O1O3Q1=Q12Q5cO1f;Q5tQ19Q5cQ87Q5wQ19f1Q8lO3O4O3O2Q1oQ5iQ5iQ1<Q1=Q5iQ5yf0O1f?O3Q3FQ3Bp,4segsp+01OQ1KO3p+01NQ5fQ5if0p+01Nf=O4O3O2pB012ZO2f0Q1<Q6^Q1[f3Q1XQ19Q1bQ19p+01LO2O2O2O2Q1<Q1=Q5if@Q5lQ6_O1O3Q1=Q12Q5cO1f>Q5tQ19Q5cQ5uQ1GQ1Bp+01NO2O1Q5wQ19f4Q1bQ19p+01MO2O3O4O3O2Q1<Q1=Q5ifAQ5lQ85O1O3Q1=Q12Q5cO1f?Q5tQ19Q5cQ8>Q5wQ19f5Q1bQ19p+01NO2O3O4O3Q1oQ5iQ5iQ1<Q1=Q5iQ5yf0O1fCO3Q3FQ3Bp,4segsp+01SQ1KO3p+01RQ5fQ5if0p+01RfAO4O3O2pB012ZO2f0Q1=Q5ifCQ5lQ1GQ1BQ1Wf7O1O2O1O3Q3XQ5iQ5lQ89O1Q5iQ1=Q12Q5cO1fCQ5tQ19Q5cQ8DQ5wQ19f9Q1bQ19p+01RO2O3O4S8mO3Q1oQ5iQ5iQ1<Q1=Q5iQ5yf0O1f2O3Q3FQ3Bp,4segsp+01WQ1KO3S8np+01VQ5fQ5if0p+01VfEO4O3O2pB012ZO2pB1000pB012QQ1=Q12Q5cO1fBQ5tQ19Q5cQ5uQ1GQ1Bp+01RO2O1Q5wQ19f8Q1bQ19p+01QO2O3O4O3Q3XQ12Q5cO1Q8mQ12Q5cO1Q1oQ5iQ5iQ1<Q1=Q5iQ5yf0O1Q5lQ8?O1O3Q3FQ8np+01VQ5fQ5if0p+01Vf1O4O3O2pB012ZO2pB012RQ7gQ5iQ5iQ1<Q1=Q5iQ5yf0O1Q5lQ1GQ1BQ1Wf:O1O2S8oO1O3Q3FQ3Bp,4segsp+01VQ1KO3p+01UQ5fQ5if0p+01UQ5tQ19Q5cQ8@Q5wQ19f:Q8UO3O4S8pO4O3O2pB012ZQ5\Q8:Q5^Q5_Q5_Q2iQ5`O1Q7UQ5VfSQ7Vfmf9O2O3O6S8qQ62Q1=Q5iQ5yQ8qO1Q5lQ8:O1S8rO3Q3FQ3Bp,4segsp+01UQ1KO3p+01TQ5fQ5iQ8qp+01TQ8mO4O3Q2UQ5iQ8rO2Q3CQ3DO1Q1<Q3Ff[p+01Uf0O3Q1oQ2SQ2SQ1<Q1<Q5pQ1[f0Q1XQ19f\O2O2O2Q1=Q3CQ3DO1f2Q5fQ3DQ5\Q3eQ5^Q5_Q5_Q2iQ5`O1Q7UQ5VfVQ7Vfpf0O2O3O6p+01WQ5tQ19Q5cQ5uQ1GQ1Bp+01VO2O1Q5wQ19f0f\O3O4O4O3O2pB012NO2S8spB1000Q1oQ2SQ2SQ1<Q8JQ1=Q3CQ3DO1f1Q5fQ3DQ5\Q3eQ5^Q5_Q5_Q2iQ5`O1Q7UQ5VfUQ7Vfof0O2O3O6p+01VQ8NO4S8tO3O2pB012NO2Q3Ff\p+01Vf1O3pB1000S8uQ8sQ3Ff]p+01Wf2O3pB1000fGf0O1f0n2111000010120000000pB012FQ3CQ3DO1Q8upB112Ff0Q5fQ5iQ5\Q8oQ5^Q5_Q5_Q2iQ5`O1Q7UQ5VfTQ7Vfnf:O2O3O6S8vp+01UQ8pO4S8wQ7gQ2SQ2SQ1<Q8JQ1=Q3CQ3DO1Q5fQ5iQ5\Q8?Q5^Q5_Q5_Q2iQ5`O1Q7UQ5VfUQ7Vfof;O2O3O6p+01VQ5tQ19Q5cQ8LQ5wQ19f;Q8VO3O4O4Q8tO3O2pB012Nf:Q62Q1<Q1[Q1\Q1]O1f:O2Q1[f:Q8QO2O2Q1=Q3CQ3DO1Q8wQ5fQ3DQ8vp+01UQ5tQ19Q5cQ8@Q5wQ19f:fZO3O4O4S8xO3f6Q2UQ3CQ3DO1Q8xO2O4O4O2pB212SO4O4fCf0O6pB012SfDf0O6pB012Sf1f0O2n2011000000121000000pB012SpB012Xf1f0O2n2011000000121000000pB012SpB012Nf1f0O2n201100000012112C000pB012Sf0O1n211100000021100011000pB012Sf5f0O6pB012Sf1f0O2n2011000000121000000pB012SpB012RpB012PpB012QQ62Q7uQ7vQ7tQ3CQ3DO1Q1<Q3FfFp+01@f0O3Q1oQ2SQ2SQ1<Q1<Q5pQ1[f0Q1XQ19fGO2O2O2S8yQ1=Q3CQ3DO1f2Q5fQ3DQ5\Q3eQ5^Q5_Q5_Q2iQ5`O1Q7UQ5VfAQ7Vf[f0O2O3O6p+01BQ5tQ19Q5cQ5uQ1GQ1Bp+01AO2O1Q5wQ19f0fGO3O4O4S8zO3O2pB012NO2pB1000S8{Q1oQ2SQ2SQ1<Q1<Q5pQ1[f0Q1XQ19fFO2O2O2S8|Q1=Q3CQ3DO1f1Q5fQ3DQ5\Q3eQ5^Q5_Q5_Q2iQ5`O1Q7UQ5Vf@Q7VfZf0O2O3O6p+01AQ5tQ19Q5cQ6XQ5wQ19f0fFO3O4O4S8}O3O2pB012NO2Q3FfGp+01Af1O3S8~pB1000Q8~Q1oQ2SQ2SQ1<Q1<Q5pQ1[f0Q1XQ19fHO2O2O2Q1=Q3CQ3DO1f3Q5fQ3DQ5\Q3eQ5^Q5_Q5_Q2iQ5`O1Q7UQ5VfBQ7Vf\f0O2O3O6p+01CQ5tQ19Q5cQ6YQ5wQ19f0fHO3O4O4O3O2pB012NO2pB1000f2f0O1f1n2111000010120000000pB012FQ3CQ3DO1Q8{pB112Ff0Q7nQ3DO1f1O2Q1oQ2SQ2SQ1<Q8|Q1=Q3CQ3DO1Q7nQ3DO1Q8}O3O2pB012NO2Q1oQ2SQ2SQ1<Q8yQ1=Q3CQ3DO1Q7nQ3DO1Q8zO3O2pB012NQ8hf0Q2SQ1<Q7~Q1=Q3CQ3DO1Q7nQ3DO1Q80O3O2Q1<Q1<Q6[Q1[f1Q7yO2O2Q1=Q3CQ3DO1Q7nQ3DO1Q5fQ3DQ5\Q6\Q5^Q5_Q5_Q2iQ5`O1Q7UQ5VfDQ7Vf^f1O2O3O6p+01EQ5tQ19Q5cQ7{Q5wQ19f1fJO3O4O4O3Q8hf0Q1<Q6^Q1[f3Q82O2O2Q1=Q3CQ3DO1Q7nQ3DO1Q5fQ3DQ5\Q6_Q5^Q5_Q5_Q2iQ5`O1Q7UQ5VfGQ7Vfaf4O2O3O6p+01HQ5tQ19Q5cQ83Q5wQ19f4fMO3O4O4O3Q4wQ3CQ3DO1Q7nQ3DO1Q3CQ3DO1Q3CQ3Dp-0f0Q8hQ2fi2_1mn10112F00023012C12_12R00pB012]Q1SQ5fQ3DQ5\Q85Q5^Q5_Q5_Q2iQ5`O1Q7UQ5VfHQ7Vfbf5O2O3O6p+01IQ5tQ19Q5cQ8kQ5wQ19f5fNO3O4O4f0O6Q8hQ8ipB212SpB012\pB012Tf1f0O2n2011000000121000000pB012SpB012Nf1f0O2n201100000012112C000pB212\pB212SpB012\Q7ueQ5iQ10Q12Q5cO1Q7rQ1<Q8WQ8XQ1<Q1=Q1DQ1}f3O1Q20O3Q1|f3O1O2f0Q8YQ3XQ10p+01EQ10Q8]Q1<Q1=Q1DQ1}f1O1Q20O3Q1|f1O1O2pB1000pB012PQ8bQ62Q1=Q1DQ1}p+01FO1Q20O3Q1|p+01FO1fXfYO4pB012Tf5f0O6pB012Sf1f0O2n2011000000121000000pB012SpB012RpB012PpB012QO4O4O4O4O4i2`5HcharpB212`i2a4Hbs1pB212apB212LpB212KpB012KpB012LpB012Mi2b3bs'pB012bi2c2b0pB012cf1f0O2n10112Y0102012112?12Yf0f4f3O3pB212MpB212Yi2d2CApB212dpB212KpB212Li2e4HimppB212ei2f6Hcnt32pB212fi2g3HsppB212gpB2120i2h1ipB212hi2i2HwpB012ii2j4HfdlpB012jf1f0O2n2001000000121000000i2k1apB212ki2l4HleqpB212li2m5HlenTpB012mi2n3HokpB012nf1f0O2n2011000000121000000pB212ki2o2HhpB012oi2p5HminvpB012pi2q5HbufspB012qi2r4HiovpB012rf1f0O2n2011000000121000000pB012SpB0122f1f0O2n201100000012112C000pB012Si2s6HiotoppB012sf1f0O2n2111000000121000000pB012Si2t4HrompB012tf1f0O2n2011000000121000000pB012Si2u4HtotpB012uf1f0O2n2011000000121000000pB012Si2v4HcntpB012vf1f0O2n2111000000121000000pB012Si2w3Ha2pB012wf1f0O2n2111000000121000000pB012Si2x3Ha0pB012xf1f0O2n2011000000121000000pB012Si2y3HfdpB012yf1f0O2n2011000000121000000pB012Si2z4HsvcpB012zf1f0O2n2111000000121000000pB012Si2{4bufspB012{i2|2fdpB012|i2}2mopB012}i2~2mspB012~o").
Qed.

End PerNode3.

Section PerNode4.
Variable segs : list Segment.

Definition vm_only (m m' : Model) : Prop :=
  m_fds m' = m_fds m /\ m_fs m' = m_fs m /\ m_halted m' = m_halted m /\
  m_tid m' = m_tid m /\ m_stdin m' = m_stdin m /\ (m_vm_lazy m = [] -> m_vm_lazy m' = [])
  /\ (m_vm_materialized m = [] -> m_vm_materialized m' = [])
  /\ alloc_top (m_vmmaps m') = alloc_top (m_vmmaps m)
  
  /\ m_channel_reader m' = m_channel_reader m
  
  /\ m_kernel m' = m_kernel m /\ vm_mmap_base (m_vmmaps m') = vm_mmap_base (m_vmmaps m).

Lemma vm_only_refl : forall m, vm_only m m.
Proof. intros m. repeat split; auto. Qed.

Lemma vm_only_trans : forall a b c, vm_only a b -> vm_only b c -> vm_only a c.
Proof.
  intros a b c (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11) (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  unfold vm_only. rewrite B1, B2, B3, B4, B5, B8, B9, B10, B11. repeat split; auto.
Qed.

Lemma vm_only_alloc_top : forall m m', vm_only m m' -> alloc_top (m_vmmaps m') = alloc_top (m_vmmaps m).
Proof. intros m m' H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))). Qed.


Lemma vm_only_vdso : forall m m', vm_only m m' ->
  m_kernel m' = m_kernel m /\ vdso_top (m_vmmaps m') = vdso_top (m_vmmaps m).
Proof.
  intros m m' (_ & _ & _ & _ & _ & _ & _ & HA & _ & HK & HB). split; [exact HK|].
  unfold vdso_top, mmap_top. rewrite HA, HB. reflexivity.
Qed.

Lemma vm_only_with_vmmaps : forall h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) -> vm_only m (with_vmmaps h m).
Proof. intros h m H Hb. repeat split; auto. unfold alloc_top. rewrite m_vmmaps_with_vmmaps, H. reflexivity. Qed.

Lemma maps_subtract_nil : forall lo hi, maps_subtract [] lo hi = [].
Proof. reflexivity. Qed.

Lemma vm_only_vm_forget_range : forall lo hi m, vm_only m (vm_forget_range lo hi m).
Proof.
  intros lo hi m. unfold vm_only, vm_forget_range, with_vm_backing.
  cbn [m_fds m_fs m_halted m_tid m_stdin m_vm_lazy m_vm_materialized m_fd m_fsys m_proc m_io m_vm fdst_table vmst_lazy vmst_materialized].
  repeat split; try reflexivity.
  - intros H. change (vmst_lazy (m_vm m)) with (m_vm_lazy m). rewrite H. reflexivity.
  - intros H. change (vmst_materialized (m_vm m)) with (m_vm_materialized m). rewrite H. reflexivity.
Qed.

Lemma vm_only_forget_vm_ranges : forall rs m, vm_only m (forget_vm_ranges rs m).
Proof.
  induction rs as [|[a n] rs IH]; intros m; cbn [forget_vm_ranges].
  - apply vm_only_refl.
  - eapply vm_only_trans; [apply vm_only_vm_forget_range| apply IH].
Qed.

Lemma vm_only_with_brk_next : forall m req r, vm_only m (with_brk_next m req r).
Proof.
  intros m req r. unfold with_brk_next. eapply vm_only_trans; [apply vm_only_with_vmmaps| apply vm_only_forget_vm_ranges]. all: reflexivity.
Qed.

Lemma vm_only_with_mmap_backing : forall flags a n m,
  mmap_noreserve_b flags = false -> vm_only m (with_mmap_backing flags a n m).
Proof. intros flags a n m H. unfold with_mmap_backing. rewrite H. apply vm_only_refl. Qed.

Lemma vm_only_with_mmap_replacement : forall flags a n m,
  mmap_noreserve_b flags = false -> vm_only m (with_mmap_replacement flags a n m).
Proof.
  intros flags a n m H. unfold with_mmap_replacement.
  eapply vm_only_trans; [apply vm_only_vm_forget_range| apply vm_only_with_mmap_backing; exact H].
Qed.

Lemma vm_only_with_mmap_destroyed : forall a n h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) ->
  vm_only m (with_mmap_destroyed a n h m).
Proof.
  intros a n h m H Hb. unfold with_mmap_destroyed.
  eapply vm_only_trans; [apply vm_only_with_vmmaps; [exact H| exact Hb]| apply vm_only_vm_forget_range].
Qed.

Lemma vm_only_mprotect_model_next : forall m a n, vm_only m (mprotect_model_next m a n).
Proof. intros m a n. unfold mprotect_model_next. apply vm_only_with_vmmaps; reflexivity. Qed.

Lemma minv_vm_only : forall mo mo', vm_only mo mo' -> minv mo -> minv mo'.
Proof.
  intros mo mo' (Hf & Hs & _ & Ht & _ & Hl & Hm & _ & Hrd & _ & _)
    (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & MRd).
  unfold minv. rewrite Hf, Hs, Ht, Hrd.
  split; [exact M0|]. split; [exact M1|]. split; [exact M2|]. split; [exact MC|]. split; [exact MF|].
  split; [exact MW|]. split; [exact MA|]. split; [exact MR|]. split; [exact MT|]. split; [exact MS|]. split; [exact MP|]. split; [exact MN|]. split; [exact MU| split; [exact (Hl ML)| split; [exact (Hm MM)|
    split; [exact MSt| split; [exact MEv| split; [exact MDg| split; [exact MAn| exact MRd]]]]]]].
Qed.

Ltac crush_check H :=
  repeat (cbv zeta beta iota in H;
          lazymatch type of H with
          | CheckReject = _ => discriminate H
          | CheckUnmodeled = _ => discriminate H
          | CheckOk _ _ = CheckOk _ _ => fail
          | check_ret_only _ _ _ _ = CheckOk _ _ => apply check_ret_only_ok_iff in H as (? & ? & ?); subst
          | (match ?x with _ => _ end) = _ => destruct x eqn:?
          end);
  try (lazymatch goal with G : CheckOk _ _ = CheckOk _ _ |- _ => injection G as <- <- end).

Lemma vmo_with_vmmaps : forall m0 h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) ->
  vm_only m0 m -> vm_only m0 (with_vmmaps h m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_vmmaps; assumption]. Qed.
Lemma vmo_vm_forget_range : forall m0 lo hi m, vm_only m0 m -> vm_only m0 (vm_forget_range lo hi m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_vm_forget_range]. Qed.
Lemma vmo_forget_vm_ranges : forall m0 rs m, vm_only m0 m -> vm_only m0 (forget_vm_ranges rs m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_forget_vm_ranges]. Qed.
Lemma vmo_with_brk_next : forall m0 m req r, vm_only m0 m -> vm_only m0 (with_brk_next m req r).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_brk_next]. Qed.
Lemma vmo_with_mmap_backing : forall m0 flags a n m,
  mmap_noreserve_b flags = false -> vm_only m0 m -> vm_only m0 (with_mmap_backing flags a n m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_mmap_backing; assumption]. Qed.
Lemma vmo_with_mmap_replacement : forall m0 flags a n m,
  mmap_noreserve_b flags = false -> vm_only m0 m -> vm_only m0 (with_mmap_replacement flags a n m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_mmap_replacement; assumption]. Qed.
Lemma vmo_with_mmap_destroyed : forall m0 a n h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) ->
  vm_only m0 m -> vm_only m0 (with_mmap_destroyed a n h m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_mmap_destroyed; assumption]. Qed.
Lemma vmo_mprotect_model_next : forall m0 m a n, vm_only m0 m -> vm_only m0 (mprotect_model_next m a n).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_mprotect_model_next]. Qed.


Ltac vmo_sp :=
  cbv beta delta [mmap_fixed_destroyed_next mmap_fixed_noaccess_span_next mmap_fixed_rw_next
                  mmap_fixed_rw_span_next brk_model_next];
  cbn [vm_init_sp vm_mmap_base];
  first [ reflexivity
        | rewrite ?m_vmmaps_with_vmmaps; cbn [vm_init_sp vm_mmap_base]; reflexivity ].

Ltac vmo :=
  lazymatch goal with
  | |- vm_only ?m ?m => apply vm_only_refl
  | |- vm_only _ (with_vmmaps _ _) => apply vmo_with_vmmaps; [vmo_sp| vmo_sp| vmo]
  | |- vm_only _ (vm_forget_range _ _ _) => apply vmo_vm_forget_range; vmo
  | |- vm_only _ (forget_vm_ranges _ _) => apply vmo_forget_vm_ranges; vmo
  | |- vm_only _ (with_brk_next _ _ _) => apply vmo_with_brk_next; vmo
  | |- vm_only _ (with_mmap_backing _ _ _ _) => apply vmo_with_mmap_backing; [assumption| vmo]
  | |- vm_only _ (with_mmap_replacement _ _ _ _) => apply vmo_with_mmap_replacement; [assumption| vmo]
  | |- vm_only _ (with_mmap_destroyed _ _ _ _) => apply vmo_with_mmap_destroyed; [vmo_sp| vmo_sp| vmo]
  | |- vm_only _ (mprotect_model_next _ _ _) => apply vmo_mprotect_model_next; vmo
  | |- vm_only _ _ => apply vm_only_refl
  end.

Ltac vm_only_done := split; [ vmo | split; reflexivity ].

Lemma check_brk_shape : forall req eff m m' evs,
  check_brk req eff m = CheckOk m' evs -> vm_only m m' /\ evs = [] /\ eff_copyins eff = [].
Proof. intros req eff m m' evs H. unfold check_brk in H. crush_check H; vm_only_done. Qed.

Lemma check_mmap_shape : forall addr len prot flags fd off eff m m' evs,
  mmap_noreserve_b flags = false ->
  check_mmap addr len prot flags fd off eff m = CheckOk m' evs -> vm_only m m' /\ evs = [] /\ eff_copyins eff = [].
Proof. intros until evs; intros Hnr H. unfold check_mmap, check_mmap_fixed_overflow in H. crush_check H; vm_only_done. Qed.

Lemma check_munmap_shape : forall addr len eff m m' evs,
  check_munmap addr len eff m = CheckOk m' evs -> vm_only m m' /\ evs = [] /\ eff_copyins eff = [].
Proof. intros until evs; intros H. unfold check_munmap in H. crush_check H; vm_only_done. Qed.

Lemma check_mprotect_shape : forall addr len prot eff m m' evs,
  check_mprotect addr len prot eff m = CheckOk m' evs -> vm_only m m' /\ evs = [] /\ eff_copyins eff = [].
Proof. intros until evs; intros H. unfold check_mprotect in H. crush_check H; vm_only_done. Qed.

End PerNode4.

Ltac dispatch L :=
  rewrite L by reflexivity;
  rewrite ?in_a0_si, ?in_a1_si, ?in_a2_si, ?in_a3_si, ?in_a4_si, ?in_a5_si.

Ltac dispatch_pure L :=
  rewrite L by reflexivity; cbn [in_arg in_args nth pure_input].

Section PerNode5.
Variable segs : list Segment.

Ltac no_unm :=
  repeat first [ apply check_ret_only_no_unmodeled
               | discriminate
               | match goal with |- (match ?x with _ => _ end) <> _ => destruct x end
               | progress cbv zeta beta iota ].

Lemma munmap_safe_no_unmodeled : forall addr len eff m,
  munmap_safe_b addr len (m_vmmaps m) = true -> check_munmap addr len eff m <> CheckUnmodeled.
Proof.
  intros addr len eff m. unfold munmap_safe_b, check_munmap.
  destruct (negb _ || w_is0 len); [intros _; apply check_ret_only_no_unmodeled|]. cbv zeta.
  destruct (TASK_SIZE <? _); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (map_has _ _ _); [intros _; no_unm|]. cbn [orb]. intros ->. apply check_ret_only_no_unmodeled.
Qed.

Lemma mprotect_safe_no_unmodeled : forall addr len prot eff m,
  mprotect_safe_b addr len prot (m_vmmaps m) = true ->
  
  region_free (vdso_reserved (m_kernel m) (vdso_top (m_vmmaps m))) addr (Z_to_bv 64 (page_round_up_Z (bv_unsigned len))) = true ->
  check_mprotect addr len prot eff m <> CheckUnmodeled.
Proof.
  intros addr len prot eff m Hs Hv. revert Hs. unfold mprotect_safe_b, check_mprotect.
  destruct (mprotect_grows_conflict_b prot); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (negb (bv_unsigned addr mod page_size =? 0)); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (w_is0 len); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (two_pow_64 <=? _); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (mprotect_modeled_b prot); [|discriminate]. cbn [negb]. cbv zeta.
  rewrite Hv. cbn [negb].
  destruct (map_contains (vm_noaccess _) _ _ && map_contains _ _ _); [intros _; no_unm|].
  cbn [orb]. intros ->. no_unm.
Qed.

Lemma mmap_safe_no_unmodeled : forall addr len prot flags fd off eff m,
  
  (mmap_modeled_b prot flags off = true \/ mmap_noaccess_b prot flags off = true ->
   place_declined_b (m_kernel m) (m_vmmaps m) addr (page_round_up_Z (bv_unsigned len)) = false) ->
  mmap_safe_b addr len prot flags fd off (m_vmmaps m) = true ->
  check_mmap addr len prot flags fd off eff m <> CheckUnmodeled.
Proof.
  intros addr len prot flags fd off eff m Hdecl. unfold mmap_safe_b, check_mmap.
  destruct (mmap_noreserve_b flags); [discriminate|]. cbn [negb andb].
  destruct (mmap_off_aligned_b off); cbn [negb].
  2:{ intros _. apply check_ret_only_no_unmodeled. }
  destruct (mmap_anon_b flags); cbn [negb]; [|discriminate].
  destruct (w_is0 len).
  { intros ->. apply check_ret_only_no_unmodeled. }
  destruct (mmap_modeled_b prot flags off) eqn:Emod;
    [rewrite (Hdecl (or_introl eq_refl)); cbv iota beta; intros _; no_unm|].
  destruct (mmap_noaccess_b prot flags off) eqn:Enoa;
    [rewrite (Hdecl (or_intror eq_refl)); cbv iota beta; intros _; no_unm|].
  assert (Hfixed : forall X Y Z : check_result,
    X <> CheckUnmodeled -> Y <> CheckUnmodeled -> Z <> CheckUnmodeled ->
    (let nZ := page_round_up_Z (bv_unsigned len) in
     let n := Z_to_bv 64 nZ in
     if two_pow_64 <=? bv_unsigned addr + nZ then true
     else if negb (bv_unsigned addr + nZ <=? alloc_top (m_vmmaps m)) then false
     else if negb (bv_unsigned addr mod page_size =? 0) then true
     else if negb (0 <? bv_unsigned addr) then false
     else region_free (vm_reserved (m_vmmaps m)) addr n && map_contains (vm_maps (m_vmmaps m)) addr n
          || region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) addr n
          || region_free (vm_reserved (m_vmmaps m)) addr n) = true ->
    (let nZ := page_round_up_Z (bv_unsigned len) in
     if two_pow_64 <=? bv_unsigned addr + nZ then check_mmap_fixed_overflow addr nZ eff m
     else if negb (bv_unsigned addr + nZ <=? alloc_top (m_vmmaps m)) then CheckUnmodeled
     else if negb (bv_unsigned addr mod page_size =? 0) then check_ret_only eff (errno_ret EINVAL) m []
     else if negb (0 <? bv_unsigned addr) then CheckUnmodeled
     else let n := Z_to_bv 64 nZ in
          if region_free (vm_reserved (m_vmmaps m)) addr n && map_contains (vm_maps (m_vmmaps m)) addr n then X
          else if region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) addr n then Y
          else if region_free (vm_reserved (m_vmmaps m)) addr n then Z
          else CheckUnmodeled) <> CheckUnmodeled).
  { intros X Y Z HX HY HZ. cbv zeta.
    destruct (two_pow_64 <=? _); [intros _; apply check_mmap_fixed_overflow_no_unmodeled|].
    destruct (negb (_ <=? alloc_top _)); [discriminate|].
    destruct (negb (bv_unsigned addr mod page_size =? 0)); [intros _; apply check_ret_only_no_unmodeled|].
    destruct (negb (0 <? bv_unsigned addr)); [discriminate|].
    destruct (region_free (vm_reserved (m_vmmaps m)) addr _ && map_contains _ _ _); [intros _; exact HX|].
    destruct (region_free (vm_reserved (m_vmmaps m) ++ _) addr _); [intros _; exact HY|].
    cbn [orb]. intros ->. exact HZ. }
  destruct (mmap_fixed_noaccess_b prot flags off); [|discriminate].
  apply Hfixed; no_unm.
Qed.

Lemma mmap_safe_noreserve : forall addr len prot flags fd off h,
  mmap_safe_b addr len prot flags fd off h = true -> mmap_noreserve_b flags = false.
Proof.
  intros. unfold mmap_safe_b in H. destruct (mmap_noreserve_b flags); [discriminate|reflexivity].
Qed.

Lemma strip_id : forall eff, eff_copyins eff = [] -> strip eff = eff.
Proof. intros [r ws zs us cs ci] H. cbn in H. subst. reflexivity. Qed.

Lemma mm_facts : forall ms mo n i x8 (chk : resp -> check_result),
  node_input n = Some i ->
  (forall eff mo' evs, nstep n mo eff mo' evs <->
     (evs = [] /\ (syscall_spec i mo (Ok eff mo' evs) /\ ~ spurious_refusal_cfg alloc_forced_cfg i mo eff))) ->
  ms_svc_pending ms = Some x8 -> minv mo -> m_halted mo = None ->
  in_sysno (sys_input segs ms x8) = in_sysno i -> in_arg (sys_input segs ms x8) 0 = in_arg i 0 ->
  (forall eff, check_syscall (sys_input segs ms x8) eff mo = chk eff) ->
  (forall eff, check_syscall i eff mo = chk eff) ->
  (forall eff, chk eff <> CheckUnmodeled) ->
  (forall eff mo' evs, chk eff = CheckOk mo' evs -> vm_only mo mo' /\ evs = [] /\ eff_copyins eff = []) ->
  node_facts_fo segs ms mo n.
Proof.
  intros ms mo n i x8 chk Hi Hn Hsvc Hminv Hh Hno Ha0 Hc1 Hc2 Hnu Hshape.
  assert (Hsp : forall eff, spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff
                            <-> spurious_refusal_cfg alloc_forced_cfg i mo eff).
  { intros eff. apply spurious_iff_of_checks; [exact Hno | exact Ha0 |]. intros e. rewrite Hc1, Hc2. reflexivity. }
  exists x8. split; [exact Hsvc|]. split; [|split; [|split; [|split]]].
  - intros eff mo' evs Hs0 Hns. apply check_syscall_ok_iff in Hs0. rewrite Hc1 in Hs0.
    destruct (Hshape _ _ _ Hs0) as (_ & -> & Hci). rewrite (strip_id _ Hci).
    apply Hn. split; [reflexivity|]. split.
    + apply check_syscall_ok_iff. rewrite Hc2. exact Hs0.
    + intros Hs. apply Hns. apply Hsp. exact Hs.
  - intros rsp mo' evs Hns. apply Hn in Hns as [-> [Hs0 Hnsp]]. apply check_syscall_ok_iff in Hs0. rewrite Hc2 in Hs0.
    destruct (Hshape _ _ _ Hs0) as (_ & _ & Hci). exists rsp. split; [apply strip_id; exact Hci|]. split.
    + apply check_syscall_ok_iff. rewrite Hc1. exact Hs0.
    + intros Hs. apply Hnsp. apply Hsp. exact Hs.
  - intros Hs0. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hs0. rewrite Hc1 in Hs0.
    exact (Hnu _ Hs0).
  - intros eff mo' evs Hs0. apply check_syscall_ok_iff in Hs0. rewrite Hc1 in Hs0.
    destruct (Hshape _ _ _ Hs0) as (Hv & _ & _). destruct Hv as (_ & _ & -> & _). exact Hh.
  - intros rsp mo' evs Hns. apply Hn in Hns as [-> [Hs0 _]]. apply check_syscall_ok_iff in Hs0. rewrite Hc2 in Hs0.
    destruct (Hshape _ _ _ Hs0) as (Hv & _ & _). split.
    + destruct Hv as (_ & _ & -> & _). exact Hh.
    + eapply minv_vm_only; eassumption.
Qed.

Lemma brk_facts : forall ms mo req,
  at_node segs (NBrk req) ms -> minv mo -> m_halted mo = None -> nsafe (NBrk req) mo -> node_facts_fo segs ms mo (NBrk req).
Proof.
  intros ms mo req (Hsvc & Ha0) Hminv Hh _.
  eapply (mm_facts ms mo (NBrk req) _ _ (fun eff => check_brk (Z_to_bv 64 req) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh
    | reflexivity | rewrite in_a0_si; exact Ha0 | | | |].
  - intros eff. dispatch check_syscall_brk. rewrite Ha0. reflexivity.
  - intros eff. dispatch_pure check_syscall_brk. reflexivity.
  - intros [r ws zs us cs ci]. unfold check_brk. destruct ws; [|discriminate]. destruct cs; [|discriminate].
    destruct ci; [|discriminate]. destruct (_ && _); discriminate.
  - intros eff mo' evs. apply check_brk_shape.
Qed.

Lemma mmap_facts : forall ms mo addr len prot flags,
  at_node segs (NMmap addr len prot flags) ms -> minv mo -> m_halted mo = None -> nsafe (NMmap addr len prot flags) mo ->
  node_facts_fo segs ms mo (NMmap addr len prot flags).
Proof.
  intros ms mo addr len prot flags (Hsvc & Ha0 & Ha1 & Ha2 & Ha3 & Ha4 & Ha5) Hminv Hh Hsafe.
  pose proof (mmap_safe_noreserve _ _ _ _ _ _ _ (proj1 Hsafe)) as Hnr.
  eapply (mm_facts ms mo (NMmap addr len prot flags) _ _
            (fun eff => check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
                                   (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh
    | reflexivity | rewrite in_a0_si; exact Ha0 | | | |].
  - intros eff. dispatch check_syscall_mmap. rewrite Ha0, Ha1, Ha2, Ha3, Ha4, Ha5. reflexivity.
  - intros eff. dispatch_pure check_syscall_mmap. reflexivity.
  - intros eff. exact (mmap_safe_no_unmodeled _ _ _ _ _ _ eff mo (proj2 Hsafe) (proj1 Hsafe)).
  - intros eff mo' evs. apply check_mmap_shape. exact Hnr.
Qed.

Lemma munmap_facts : forall ms mo addr len,
  at_node segs (NMunmap addr len) ms -> minv mo -> m_halted mo = None -> nsafe (NMunmap addr len) mo ->
  node_facts_fo segs ms mo (NMunmap addr len).
Proof.
  intros ms mo addr len (Hsvc & Ha0 & Ha1) Hminv Hh Hsafe.
  eapply (mm_facts ms mo (NMunmap addr len) _ _
            (fun eff => check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh
    | reflexivity | rewrite in_a0_si; exact Ha0 | | | |].
  - intros eff. dispatch check_syscall_munmap. rewrite Ha0, Ha1. reflexivity.
  - intros eff. dispatch_pure check_syscall_munmap. reflexivity.
  - intros eff. apply munmap_safe_no_unmodeled. exact Hsafe.
  - intros eff mo' evs. apply check_munmap_shape.
Qed.

Lemma mprotect_facts : forall ms mo addr len prot,
  at_node segs (NMprotect addr len prot) ms -> minv mo -> m_halted mo = None -> nsafe (NMprotect addr len prot) mo ->
  node_facts_fo segs ms mo (NMprotect addr len prot).
Proof.
  intros ms mo addr len prot (Hsvc & Ha0 & Ha1 & Ha2) Hminv Hh [Hsafe Hv].
  eapply (mm_facts ms mo (NMprotect addr len prot) _ _
            (fun eff => check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh
    | reflexivity | rewrite in_a0_si; exact Ha0 | | | |].
  - intros eff. dispatch check_syscall_mprotect. rewrite Ha0, Ha1, Ha2. reflexivity.
  - intros eff. dispatch_pure check_syscall_mprotect. reflexivity.
  - intros eff. apply mprotect_safe_no_unmodeled; [exact Hsafe | exact Hv].
  - intros eff mo' evs. apply check_mprotect_shape.
Qed.

End PerNode5.


Lemma nstep_brk_iff : forall req mo eff mo' evs,
  nstep (NBrk req) mo eff mo' evs <->
  (check_brk (Z_to_bv 64 req) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg (pure_input 214 [Z_to_bv 64 req]) mo eff).
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_brk.
  split; [tauto|]. intros [H Hns]. split; [exact (proj1 (proj2 (check_brk_shape _ _ _ _ _ H)))| auto].
Qed.

Lemma nstep_mmap_iff : forall addr len prot flags mo eff mo' evs,
  mmap_noreserve_b (Z_to_bv 64 flags) = false ->
  nstep (NMmap addr len prot flags) mo eff mo' evs <->
  (check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
              (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg
          (pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags;
                           Z_to_bv 64 (-1); Z_to_bv 64 0]) mo eff).
Proof.
  intros until evs; intros Hnr. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_mmap.
  split; [tauto|]. intros [H Hns].
  split; [exact (proj1 (proj2 (check_mmap_shape _ _ _ _ _ _ _ _ _ _ Hnr H)))| auto].
Qed.

Lemma nstep_mmap_spec : forall addr len prot flags mo eff mo' evs,
  nstep (NMmap addr len prot flags) mo eff mo' evs <->
  (evs = [] /\ (mmap_spec (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
                          (Z_to_bv 64 (-1)) (Z_to_bv 64 0)
                          (pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags; Z_to_bv 64 (-1); Z_to_bv 64 0])
                          mo (Ok eff mo' evs)
                /\ ~ spurious_refusal_cfg alloc_forced_cfg
                       (pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags; Z_to_bv 64 (-1); Z_to_bv 64 0])
                       mo eff)).
Proof.
  intros. cbn [nstep node_input]. rewrite syscall_spec_222 by reflexivity. reflexivity.
Qed.

Lemma nstep_brk_spec : forall req mo eff mo' evs,
  nstep (NBrk req) mo eff mo' evs <->
  (evs = [] /\ (brk_spec (Z_to_bv 64 req) (pure_input 214 [Z_to_bv 64 req]) mo (Ok eff mo' evs)
                /\ ~ spurious_refusal_cfg alloc_forced_cfg (pure_input 214 [Z_to_bv 64 req]) mo eff)).
Proof.
  intros. cbn [nstep node_input]. rewrite syscall_spec_214 by reflexivity. reflexivity.
Qed.


Lemma nstep_munmap_iff : forall addr len mo eff mo' evs,
  nstep (NMunmap addr len) mo eff mo' evs <->
  (check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg (pure_input 215 [Z_to_bv 64 addr; Z_to_bv 64 len]) mo eff).
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_munmap.
  split; [tauto|]. intros [H Hns]. split; [exact (proj1 (proj2 (check_munmap_shape _ _ _ _ _ _ H)))| auto].
Qed.

Lemma nstep_munmap_spec : forall addr len mo eff mo' evs,
  nstep (NMunmap addr len) mo eff mo' evs <->
  (evs = [] /\ (munmap_spec (Z_to_bv 64 addr) (Z_to_bv 64 len) (pure_input 215 [Z_to_bv 64 addr; Z_to_bv 64 len]) mo (Ok eff mo' evs)
                /\ ~ spurious_refusal_cfg alloc_forced_cfg (pure_input 215 [Z_to_bv 64 addr; Z_to_bv 64 len]) mo eff)).
Proof.
  intros. cbn [nstep node_input]. rewrite syscall_spec_215 by reflexivity. reflexivity.
Qed.

Lemma nstep_mprotect_iff : forall addr len prot mo eff mo' evs,
  nstep (NMprotect addr len prot) mo eff mo' evs <->
  (check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg
          (pure_input 226 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot]) mo eff).
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_mprotect.
  split; [tauto|]. intros [H Hns]. split; [exact (proj1 (proj2 (check_mprotect_shape _ _ _ _ _ _ _ H)))| auto].
Qed.

Lemma nstep_mprotect_spec : forall addr len prot mo eff mo' evs,
  nstep (NMprotect addr len prot) mo eff mo' evs <->
  (evs = [] /\ (mprotect_spec (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot)
                              (pure_input 226 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot]) mo (Ok eff mo' evs)
                /\ ~ spurious_refusal_cfg alloc_forced_cfg
                       (pure_input 226 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot]) mo eff)).
Proof.
  intros. cbn [nstep node_input]. rewrite syscall_spec_226 by reflexivity. reflexivity.
Qed.

Lemma nstep_mm_vm_only : forall n mo eff mo' evs,
  match n with NBrk _ | NMunmap _ _ | NMprotect _ _ _ => True
             | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end ->
  nstep n mo eff mo' evs -> vm_only mo mo' /\ evs = [] /\ eff_copyins eff = [].
Proof.
  ltac2:(KReplay.run1 (kr_t_Nodes ()) [] "p%1p%2p'2g02Q6S10g0017S11g00QMS12Q11g00B`S13g00DWS14O1Q10p-0f4g00c[S15Q15Q15Q15Q15Q15Q15g00d8S16g005nS17g01HcS18g02RLS19g00?9S1:g007MS1;g007kS1<Q1<Q1<Q1<Q1<Q1<g008PS1=O1O1O1S1>O1O1O1O1S1?f0O2O1g01TQS1@O3S1AQ16Q16i201ni212fdi224bufsi234pathi243bufi255counti263reqi274codei284addri293leni2:4proti2;5flagsn01120000;20121122101233012112412510121201211260010127101264012812912:12;201281293012812912:g00\TS1Bf5f4f3f2f1O5Q10Q10p-0f0Q15Q15Q15Q15Q15Q15Q15Q16Q1AQ16Q16n01120000;20121122101233012112412510121201211260010127101264012812912:12;201281293012812912:Q1Bf1f7f6f5f4O5g00S?S1Cg02SQS1Df8f6O2Q1CQ17Q13Q14O1f5g00A`S1EQ14O1O3Q17Q13g00B@g006jS1FQ1?O1S1Gg00D8O2S1HO1S1Ig02ThS1Jf7O1Q1EQ1HO1S1KO3O2O2i2<1HpB112<i2=2HnpB112=f6g00OJS1LQ13Q13Q1FQ1;Q1>O1O1O1S1MO1Q15Q1Bg00g4f2f1O2f:f9f8f7O5g00e0S1NQ1CQ1Df;f9O2Q1CQ17Q13Q14O1f8Q1EQ14O1O3Q17Q1IQ1Jf:O1Q1KO3O2O2f1O2S1OpB012<pB012=pB0122pB0121f1f0O2Q1MQ15Q1Bg02Ubf1O1f8f7f6f5O5Q1NQ1CQ1Df9f7O2Q1CQ17Q13Q14O1f6Q1EQ14O1O3Q17Q1IQ1Jf8O1Q1KO3O2O2S1Pf1O2S1QpB012<pB012=pB0123f0O1Q1LQ1LQ1LQ15Q1Bg02W8f3f2f1O3f<f;f:f9O5Q1NQ1CQ1Df=f;O2Q1CQ17Q13Q14O1f:Q1EQ14O1O3Q17Q1IQ1Jf<O1Q1KO3O2O2f1O2pB012<pB012=pB0125pB0124pB0121f2f1f0O3Q1LQ15Q1Bg02XNf1O1f8f7f6f5O5Q1QpB012<pB012=pB0121f0O1Q1LQ1LQ15Q1Bg02Ydf2f1O2f:f9f8f7O5Q1OpB012<pB012=pB0126pB0121f1f0O2Q15Q1Bg003Df6f5f4f3O5Q1NQ1CQ1Df7f5O2Q1CQ17Q13Q14O1f4Q1EQ14O1O3Q17Q1IQ1Jf6O1Q1KO3O2O2f1O2pB012<pB012=Q1LQ15Q1Bg02[:f1O1f8f7f6f5O5Q1NQ1Pf0O2pB012<pB012=pB0127f0O1Q1LQ16Q1Bg02\PS1Rf1O1f8f7f6f5O5Q1LQ11Q12Q11Q13Q14O1Q1CQ1BQ1Rf4O1f3f2f1f0O5Q1CQ17g02]fS1Sg02_0S1TQ1:Q1?f5O2S1Uf3f4O3g02`5S1Vf2f1O2S1WO3g00^oS1Xg02a?S1Yg02b@S1Zg02c`S1[g00?_S1\Q1<g00@=S1]Q1]Q1<Q1]Q1<Q1]Q1=O1O1O1S1^O1O1O1S1_O1O1S1`g01`DS1aQ1GQ1UQ1EQ1GO1S1bO3S1cO2f4f3O4O1O2pB1000S1dQ1CQ17Q1SQ1TQ1:Q1?f4O2S1ef2f3O3Q1Vf1f0O2S1fO3Q1XQ1YQ1ZQ1[Q1`Q1aQ1GQ1eQ1bO3S1gO2S1hf3f2O4O1O2Q1BQ1Rf5O1f4f3f2f1O5S1ipB1000Q1iQ1CQ17Q1SQ1TQ1:Q1?f6O2S1jf4f5O3Q1Vf3f2O2S1kO3Q1XQ1YQ1ZQ1[Q1`Q1aQ1GQ1jQ1bO3S1lO2f5f4O4O1O2pB1000g02e:f4f3f2f1f0O5f1n2111000010120000000i2>3evspB012>i2?3mo'pB012?i2@3effpB012@i2A2mopB012ApB0126Q1LQ11Q12Q11Q13Q14O1Q1dpB112>pB112?pB112@pB112ApB1126f0f3f:f9f8f7f1O6Q1CQ17Q1SQ1TQ1:Q1?f3O2S1mf9f:O3Q1Vf8f7O2O3Q1XQ1YQ1ZQ1[Q1`Q1aQ1GQ1mQ1bO3S1nO2f:f9O4O1O2Q1CQ17Q1SQ1TQ1ef:f;O3Q1Vf9f8O2O3Q1XQ1YQ1ZQ1hf;f:O4O1Q1CQ1Df<f:O2Q1CQ17Q13Q14O1f9Q1EQ14O1O3Q17Q1IQ1Jf;O1Q1KO3O2O2f0Q17Q1SQ1TQ1jf<f=O3Q1Vf;f:O2S1oO3Q1XQ1YQ1ZQ1[Q1`Q1aQ1GQ1:Q1?f7O2S1pQ1bO3S1qO2f>f=O4O1g02fWQ1:Q1?f8O2S1rf>f?f=f<f1O6i2B2_HpB012BpB012<f1f0O2n2011000010121000000pB212<i2C2H0pB212CpB012<pB012=pB0126f0O1Q1LQ1LQ1LQ1LQ1AQ1Bg02h6S1sf4f3f2f1O4f>f=f<f;O5Q1LQ1LQ1LQ1LQ11Q12Q11Q13Q14O1Q17Q18Q19Q1eO1Q1@O3S1tQ1CQ1BQ1sf8f7f6f5O4f4f3f2f1O5Q1CQ17Q1Sg02iLS1uQ1:Q1?f9O2S1vQ1rQ1pQ1jQ1:Q1?g01cCQ1=O1O2S1wQ1:Q1?g00UdO2S1xf4f5O8Q1kO3Q1XQ1YQ1ZQ1[Q1\Q1<Q1]Q1]Q1]Q1^O1O1O1O1O1S1yQ1aQ1GQ1vQ1aQ1GQ1rQ1aQ1GQ1pQ1aQ1GQ1jQ1aQ1GQ1wQ1aQ1GQ1xQ1bO3O3S1zO3O3O3O3O2f5f4O4O1O2pB1000S1{Q1CQ17Q1SQ1uQ1rQ1pQ1jQ1UQ1wQ1xf3f4O8Q1WO3Q1XQ1YQ1ZQ1[Q1yQ1aQ1GQ1rQ1aQ1GQ1pQ1aQ1GQ1jQ1aQ1GQ1UQ1zO3O3O3O3O2f4f3O4O1O2Q1BQ1sf9f8f7f6O4f5f4f3f2O5S1|pB1000Q1|Q1CQ17Q1SQ1uQ1:Q1?f:O2S1}Q1vQ1rQ1pQ1wQ1xf5f6O8Q1Vf4f3O2O3Q1XQ1YQ1ZQ1[Q1yQ1aQ1GQ1}Q1aQ1GQ1vQ1aQ1GQ1rQ1aQ1GQ1pQ1zO3O3O3O3O2S1~f6f5O4O1O2pB1000g02jRf8f7f6f5f4f3f2f1f0O9f1n2111000010120000000pB0000pB012>pB012?pB012@pB012ApB012;pB012:pB0129pB0128Q1LQ1LQ1LQ1LQ11Q12Q11Q13Q14O1Q1tQ1{pB1000pB112>pB112?pB112@pB112ApB112;pB112:pB1129pB1128f0f6f5f4f3f@f?f>f=f2f1O:Q1CQ17Q1SQ1uQ1jQ1UQ1eQ1mQ1wQ1xf?f@O8Q1Vf>f=O2O3Q1XQ1YQ1ZQ1[Q1yQ1aQ1GQ1jQ1aQ1GQ1UQ1aQ1GQ1eQ1aQ1GQ1mQ1zO3O3O3O3O2f@f?O4O1O2Q1CQ17Q1SQ1uQ1pQ1jQ1UQ1eQ1wQ1xf@fAO8Q1Vf?f>O2S20O3Q1XQ1YQ1ZQ1[Q1yQ1aQ1GQ1pQ1aQ1GQ1jQ1aQ1GQ1UQ1aQ1GQ1eQ1zO3O3O3O3O2fAf@O4O1Q1CQ1DfBf@O2Q1CQ17Q13Q14O1f?Q1EQ14O1O3Q17Q1IQ1JfAO1Q1KO3O2O2f0Q17Q1SQ1uQ1vQ1rQ1pQ1jQ1wQ1xfBfCO8Q1VfAf@O2O3Q1XQ1YQ1ZQ1~fDfCO4O1g02l0Q1:Q1?f;O2Q1}Q1vQ1rQ1wQ1xfDfEfCfBf7f1O<pB012BpB012<f1f0O2n2111000010121000000pB212<pB212CpB012<pB012=pB012;pB012:pB0129pB0128f3f2f1f0O4Q1LQ1LQ16Q1Bg02mPS21f2f1O2f:f9f8f7O5Q1LQ1LQ11Q12Q11Q13Q14O1Q1CQ1BQ21f5f4O2f3f2f1f0O5Q1CQ17Q1Sg02nfS22Q1jQ1Uf3f4O4Q1WO3Q1XQ1YQ1ZQ1[Q1\Q1]Q1_O1O1S23Q1aQ1GQ1jQ1cO3S24O2f4f3O4O1O2pB1000S25Q1CQ17Q1SQ22Q1UQ1ef2f3O4Q1fO3Q1XQ1YQ1ZQ1[Q23Q1aQ1GQ1UQ1gO3S26O2S27f3f2O4O1O2Q1BQ21f6f5O2f4f3f2f1O5S28pB1000Q28Q1CQ17Q1SQ22Q1pQ1jf4f5O4Q1kO3Q1XQ1YQ1ZQ1[Q23Q1aQ1GQ1pQ1lO3S29O2f5f4O4O1O2pB1000g02onf5f4f3f2f1f0O6f1n2111000010120000000pB012>pB012?pB012@pB012ApB0129pB0128Q1LQ1LQ11Q12Q11Q13Q14O1Q25pB112>pB112?pB112@pB112ApB1129pB1128f0f4f3f<f;f:f9f1O7Q1CQ17Q1SQ22Q1eQ1mf;f<O4Q1Vf:f9O2O3Q1XQ1YQ1ZQ1[Q23Q1aQ1GQ1eQ1nO3S2:O2f<f;O4O1O2Q1CQ17Q1SQ22Q1UQ1ef<f=O4Q1oO3Q1XQ1YQ1ZQ27f=f<O4O1Q1CQ1Df>f<O2Q1CQ17Q13Q14O1f;Q1EQ14O1O3Q17Q1IQ1Jf=O1Q1KO3O2O2f0Q17Q1SQ22Q1pQ1jf>f?O4Q1Vf=f<O2S2;O3Q1XQ1YQ1ZQ1[Q23Q1aQ1GQ1rQ1qO3S2<O2f@f?O4O1g031NQ1vQ1rf@fAf?f>f1O7pB012BpB012<f1f0O2n2011000010121000000pB212<pB212CpB012<pB012=pB0129pB0128f1f0O2Q1LQ1LQ1LQ16Q1Bg0330S2=f3f2f1O3f<f;f:f9O5Q1LQ1LQ1LQ11Q12Q11Q13Q14O1Q1CQ1BQ2=f6f5f4O3f3f2f1f0O5Q1CQ17Q1Sg034FS2>Q1pQ1jQ1Uf3f4O5Q1WO3Q1XQ1YQ1ZQ1[Q1\Q1<Q1]Q1<Q1<Q1<Q1]Q1]Q1=O1O1O1O1O1O1O1O1S2?Q1aQ1GQ1pQ24O3O2f4f3O4O1O2pB1000S2@Q1CQ17Q1SQ2>Q1jQ1UQ1ef2f3O5Q1fO3Q1XQ1YQ1ZQ1[Q2?Q1aQ1GQ1jQ26O3O2S2Af3f2O4O1O2Q1BQ2=f7f6f5O3f4f3f2f1O5S2BpB1000Q2BQ1CQ17Q1SQ2>Q1rQ1pQ1jf4f5O5Q1kO3Q1XQ1YQ1ZQ1[Q2?Q1aQ1GQ1rQ29O3O2f5f4O4O1O2pB1000g035Tf6f5f4f3f2f1f0O7f1n2111000010120000000pB012>pB012?pB012@pB012ApB012:pB0129pB0128Q1LQ1LQ1LQ11Q12Q11Q13Q14O1Q2@pB112>pB112?pB112@pB112ApB112:pB1129pB1128f0f5f4f3f>f=f<f;f1O8Q1CQ17Q1SQ2>Q1UQ1eQ1mf=f>O5Q1Vf<f;O2O3Q1XQ1YQ1ZQ1[Q2?Q1aQ1GQ1UQ2:O3O2f>f=O4O1O2Q1CQ17Q1SQ2>Q1jQ1UQ1ef>f?O5Q2;O3Q1XQ1YQ1ZQ2Af?f>O4O1Q1CQ1Df@f>O2Q1CQ17Q13Q14O1f=Q1EQ14O1O3Q17Q1IQ1Jf?O1Q1KO3O2O2f0Q17Q1SQ2>Q1rQ1pQ1jf@fAO5Q20O3Q1XQ1YQ1ZQ1[Q2?Q1aQ1GQ1vQ2<O3O2fBfAO4O1g0376Q1}Q1vQ1rfBfCfAf@f1O8pB012BpB012<f1f0O2n2111000010121000000pB212<pB212CpB012<pB012=pB012:pB0129pB0128f2f1f0O3n01120010;21121122111233112112412511121211211260111127111264112812912:12;211281293112812912:f1f0O2pB012<pB012=pB012>pB012?pB012@pB012ApB0120o").
Qed.

Lemma nstep_alloc_nonspurious : forall n i mo eff mo' evs,
  node_input n = Some i -> nstep n mo eff mo' evs -> ~ spurious_refusal_cfg alloc_forced_cfg i mo eff.
Proof.
  intros n i mo eff mo' evs Hi H.
  destruct n; cbn [node_input] in Hi; try discriminate Hi; injection Hi as <-; cbn [nstep node_input] in H;
    exact (proj2 (proj2 H)).
Qed.


Lemma nsafe_mmap_rw : forall addr len mo,
  place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr)
    (page_round_up_Z (bv_unsigned (Z_to_bv 64 len))) = false ->
  nsafe (NMmap addr len (PROT_READ + PROT_WRITE) (MAP_PRIVATE + MAP_ANONYMOUS)) mo.
Proof.
  intros addr len mo Hdecl. cbn [nsafe]. split; [|intros _; exact Hdecl].
  unfold mmap_safe_b. destruct (w_is0 (Z_to_bv 64 len)); reflexivity.
Qed.

Lemma nsafe_mmap_none : forall addr len mo,
  place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr)
    (page_round_up_Z (bv_unsigned (Z_to_bv 64 len))) = false ->
  nsafe (NMmap addr len PROT_NONE (MAP_PRIVATE + MAP_ANONYMOUS)) mo.
Proof.
  intros addr len mo Hdecl. cbn [nsafe]. split; [|intros _; exact Hdecl].
  unfold mmap_safe_b. destruct (w_is0 (Z_to_bv 64 len)); reflexivity.
Qed.


Lemma nsafe_mmap_rw_null : forall len mo,
  nsafe (NMmap 0 len (PROT_READ + PROT_WRITE) (MAP_PRIVATE + MAP_ANONYMOUS)) mo.
Proof. intros len mo. apply nsafe_mmap_rw. apply place_declined_b_null. Qed.

Lemma nsafe_mmap_none_null : forall len mo,
  nsafe (NMmap 0 len PROT_NONE (MAP_PRIVATE + MAP_ANONYMOUS)) mo.
Proof. intros len mo. apply nsafe_mmap_none. apply place_declined_b_null. Qed.

Lemma alloc_fd_range : forall mo,
  minv mo -> fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None ->
  3 <= bv_unsigned (alloc_fd (m_fds mo)) <= 4096.
Proof.
  intros mo (M0 & M1 & M2 & _) Hfree. pose proof (alloc_fd_le (m_fds mo)) as Hle.
  set (fd := alloc_fd (m_fds mo)) in *.
  assert (H : forall z e, fd_lookup (m_fds mo) (Z_to_bv 64 z) = Some e -> 0 <= z < 2^64 -> bv_unsigned fd <> z).
  { intros z e Hz Hr E. rewrite <- (Z_to_bv_bv_unsigned fd), E in Hfree. congruence. }
  pose proof (H 0 _ M0 ltac:(lia)). pose proof (H 1 _ M1 ltac:(lia)). pose proof (H 2 _ M2 ltac:(lia)).
  pose proof (bv_unsigned_in_range 64 fd). lia.
Qed.

Definition no_noreserve (n : node) : Prop :=
  match n with NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => True end.

Lemma minv_preserved_gen : forall n mo eff mo' evs,
  minv mo -> m_halted mo = None -> no_noreserve n -> nstep n mo eff mo' evs -> m_halted mo' = None /\ minv mo'.
Proof.
  intros n mo eff mo' evs Hminv Hh Hsafe H.
  assert (Hor : forall ent, open_result mo ent eff mo' ->
            match ent with FdDir => True | FdFile p _ => fs_lookup (m_fs mo) p <> None | _ => False end ->
            m_halted mo' = None /\ minv mo').
  { intros ent [(e & _ & _ & ->) | (Hlk & _ & ->)] Hent; [auto|].
    split; [exact Hh|]. apply minv_open_insert; assumption. }
  assert (Hmm : forall n', match n' with NBrk _ | NMunmap _ _ | NMprotect _ _ _ => True
                          | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end ->
                nstep n' mo eff mo' evs -> m_halted mo' = None /\ minv mo').
  { intros n' Hn' H'. destruct (nstep_mm_vm_only n' mo eff mo' evs Hn' H') as [Hv _].
    split; [destruct Hv as (_ & _ & -> & _); exact Hh | eapply minv_vm_only; eassumption]. }
  destruct n; cbn [nstep] in H.
  - destruct H as (-> & _); auto.
  - destruct H as [_ H].
    destruct (path_max <=? length path)%nat. { destruct H as [_ ->]; auto. }
    destruct path as [|c path']. { destruct H as [_ ->]; auto. }
    destruct (path_eqb (c :: path') dot_path). { exact (Hor FdDir H I). }
    destruct (fs_lookup (m_fs mo) (c :: path')) eqn:E.
    + apply (Hor _ H). cbn. congruence.
    + destruct H as [_ ->]; auto.
  - destruct H as [_ H].
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off| |s|pi pw|rd wr| |si sside sst|ectx|fam|ai aaf]|] eqn:Hlk; try contradiction.
    + destruct (fs_lookup (m_fs mo) p); [|contradiction]. destruct H as [_ ->].
      split; [exact Hh|]. eapply minv_update_file; eassumption.
    + destruct H as [_ ->]. auto.
    + destruct H as [_ ->]. auto.
  - destruct H as (_ & Hfd & H). destruct (fd_lookup _ _); destruct H as [_ ->]; [|auto].
    split; [exact Hh|]. apply minv_remove; assumption.
  - destruct H as (_ & _ & ->); auto.
  - destruct H as (_ & t & _ & Ht). destruct (m_tid mo); destruct Ht as [Hr ->]; auto.
    split; [exact Hh|]. apply minv_with_tid; assumption.
  - destruct H.
  - apply (Hmm (NBrk req) I). cbn [nstep]. exact H.
  - apply (Hmm (NMmap addr len prot flags)); [| cbn [nstep]; exact H]. exact Hsafe.
  - apply (Hmm (NMunmap addr len) I). cbn [nstep]. exact H.
  - apply (Hmm (NMprotect addr len prot) I). cbn [nstep]. exact H.
Qed.

Lemma nsafe_no_noreserve : forall n mo, nsafe n mo -> no_noreserve n.
Proof.
  intros n mo H. destruct n; try exact I. cbn [nsafe] in H. eapply mmap_safe_noreserve. exact (proj1 H).
Qed.

Lemma minv_preserved : forall n mo eff mo' evs,
  minv mo -> m_halted mo = None -> nsafe n mo -> nstep n mo eff mo' evs -> m_halted mo' = None /\ minv mo'.
Proof.
  intros n mo eff mo' evs Hminv Hh Hsafe H.
  exact (minv_preserved_gen n mo eff mo' evs Hminv Hh (nsafe_no_noreserve n mo Hsafe) H).
Qed.


Lemma nstep_kernel : forall n mo eff mo' evs,
  nsafe n mo -> nstep n mo eff mo' evs -> m_kernel mo' = m_kernel mo.
Proof.
  intros n mo eff mo' evs Hsafe H. pose proof (nsafe_no_noreserve n mo Hsafe) as Hnr.
  assert (Hor : forall ent, open_result mo ent eff mo' -> m_kernel mo' = m_kernel mo).
  { intros ent [(e & _ & _ & ->) | (Hlk & _ & ->)]; reflexivity. }
  assert (Hmm : forall n', match n' with NBrk _ | NMunmap _ _ | NMprotect _ _ _ => True
                          | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end ->
                nstep n' mo eff mo' evs -> m_kernel mo' = m_kernel mo).
  { intros n' Hn' H'. destruct (nstep_mm_vm_only n' mo eff mo' evs Hn' H') as [Hv _].
    exact (proj1 (vm_only_vdso _ _ Hv)). }
  destruct n; cbn [nstep] in H.
  - destruct H as (-> & _); reflexivity.
  - destruct H as [_ H].
    destruct (path_max <=? length path)%nat. { destruct H as [_ ->]; reflexivity. }
    destruct path as [|c path']. { destruct H as [_ ->]; reflexivity. }
    destruct (path_eqb (c :: path') dot_path). { exact (Hor FdDir H). }
    destruct (fs_lookup (m_fs mo) (c :: path')) eqn:E.
    + exact (Hor _ H).
    + destruct H as [_ ->]; reflexivity.
  - destruct H as [_ H].
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off| |s|pi pw|rd wr| |si sside sst|ectx|fam|ai aaf]|] eqn:Hlk; try contradiction.
    + destruct (fs_lookup (m_fs mo) p); [|contradiction]. destruct H as [_ ->]. reflexivity.
    + destruct H as [_ ->]. reflexivity.
    + destruct H as [_ ->]. reflexivity.
  - destruct H as (_ & Hfd & H). destruct (fd_lookup _ _); destruct H as [_ ->]; reflexivity.
  - destruct H as (_ & _ & ->); reflexivity.
  - destruct H as (_ & t & _ & Ht). destruct (m_tid mo); destruct Ht as [Hr ->]; reflexivity.
  - destruct H.
  - apply (Hmm (NBrk req) I). cbn [nstep]. exact H.
  - apply (Hmm (NMmap addr len prot flags)); [| cbn [nstep]; exact H]. exact Hnr.
  - apply (Hmm (NMunmap addr len) I). cbn [nstep]. exact H.
  - apply (Hmm (NMprotect addr len prot) I). cbn [nstep]. exact H.
Qed.


Lemma nonalloc_family_on : forall segs n ms x8,
  match n with NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ | NExit _ => False | _ => True end ->
  at_node segs n ms -> ms_svc_pending ms = Some x8 ->
  injected_family_off alloc_forced_cfg (sys_input segs ms x8) = false.
Proof.
  intros segs n ms x8 Hn Hat Hsvc. unfold injected_family_off. rewrite in_sysno_si.
  destruct n; try contradiction; cbn [at_node] in Hat;
    first [ rewrite (proj1 Hat) in Hsvc | rewrite Hat in Hsvc ]; injection Hsvc as <-; reflexivity.
Qed.

Lemma nonalloc_facts_fo : forall segs n ms mo,
  match n with NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ | NExit _ => False | _ => True end ->
  at_node segs n ms -> node_facts segs ms mo n -> node_facts_fo segs ms mo n.
Proof.
  intros segs n ms mo Hn Hat Hf. apply node_facts_fo_of_node_facts; [| exact Hf].
  intros x8 Hsvc. exact (nonalloc_family_on segs n ms x8 Hn Hat Hsvc).
Qed.

Lemma all_facts : forall segs n ms mo,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo -> node_facts_fo segs ms mo n.
Proof.
  intros segs n ms mo Hne Hat Hminv Hh Hsafe. destruct n; try contradiction.
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply writev_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply open_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply read_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply close_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply ioctl_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply set_tid_facts; assumption].
  - apply brk_facts; assumption.
  - apply mmap_facts; assumption.
  - apply munmap_facts; assumption.
  - apply mprotect_facts; assumption.
Qed.

Definition exit_code (c : Z) : word := bv_and (Z_to_bv 64 c) (Z_to_bv 64 255).

Lemma exit_node_facts : forall segs ms mo c,
  at_node segs (NExit c) ms -> m_halted mo = None ->
  (forall evs X, sstep segs (mkCfg ms mo) evs X ->
     X = SNext (mkCfg ms (with_halted (exit_code c) mo)) /\ evs = [ExitEv (exit_code c) (m_fs mo)])
  /\ sstep segs (mkCfg ms mo) [ExitEv (exit_code c) (m_fs mo)] (SNext (mkCfg ms (with_halted (exit_code c) mo))).
Proof.
  intros segs ms mo c Hat Hh.
  assert (Hx : exists x8, ms_svc_pending ms = Some x8).
  { destruct (proj1 Hat) as [H|H]; eexists; exact H. }
  destruct Hx as [x8 Hsvc].
  apply (exit_kit segs ms mo x8 (exit_code c) Hsvc Hh).
  exact (exit_char segs ms mo c x8 Hat Hsvc).
Qed.

Lemma exit_node_facts_fo : forall segs ms mo c,
  at_node segs (NExit c) ms -> m_halted mo = None ->
  (forall evs X, sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
     X = SNext (mkCfg ms (with_halted (exit_code c) mo)) /\ evs = [ExitEv (exit_code c) (m_fs mo)])
  /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) [ExitEv (exit_code c) (m_fs mo)]
       (SNext (mkCfg ms (with_halted (exit_code c) mo))).
Proof.
  intros segs ms mo c Hat Hh.
  assert (Hx : exists x8, ms_svc_pending ms = Some x8).
  { destruct (proj1 Hat) as [H|H]; eexists; exact H. }
  destruct Hx as [x8 Hsvc].
  apply (exit_kit_cfg segs alloc_forced_cfg ms mo x8 (exit_code c) Hsvc Hh).
  exact (exit_char segs ms mo c x8 Hat Hsvc).
Qed.

Lemma nonexit_node_facts : forall segs n ms mo,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo ->
  (forall evs X, sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
     exists eff mo', X = SNext (mkCfg (nret ms eff) mo') /\ nstep n mo eff mo' evs)
  /\ (forall eff mo' evs, nstep n mo eff mo' evs ->
        m_halted mo' = None /\ minv mo'
        /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms eff) mo')))
  /\ (exists eff mo' evs, nstep n mo eff mo' evs).
Proof.
  intros segs n ms mo Hne Hat Hminv Hh Hsafe.
  exact (node_kit_cfg segs ms mo n (all_facts segs n ms mo Hne Hat Hminv Hh Hsafe) Hh).
Qed.


Theorem nodes_sound_fo : forall segs,
  node_sound_cfg alloc_forced_cfg node segs (at_node segs) nstep nexit minv nsafe.
Proof.
  intros segs. constructor.
  -
    intros mo Hminv. exact (minv_lazy mo Hminv).
  -
    intros n ms Hat.
    assert (Hx : exists x8, ms_svc_pending ms = Some x8).
    { destruct n as [| | | | | |c| | | |]; cbn [at_node] in Hat;
        first [ destruct Hat as [[H|H] _]; eexists; exact H
              | destruct Hat as [H _]; eexists; exact H
              | eexists; exact Hat ]. }
    destruct Hx as [x8 ->]. discriminate.
  -
    intros n ms mo evs X Hat Hh Hminv Hsafe Hst.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + destruct (exit_node_facts_fo segs ms mo c Hat Hh) as [Hc _]. destruct (Hc _ _ Hst) as [-> ->].
      right. eexists _, _. split; [reflexivity|]. split; [split; reflexivity| reflexivity].
    + destruct (nonexit_node_facts segs n ms mo Hne Hat Hminv Hh Hsafe) as (Hc & _ & _). left. exact (Hc _ _ Hst).
  -
    intros n ms mo rsp mo' evs Hat Hh Hminv Hsafe HP.
    assert (Hne : match n with NExit _ => False | _ => True end) by (destruct n; first [exact I | destruct HP]).
    destruct (nonexit_node_facts segs n ms mo Hne Hat Hminv Hh Hsafe) as (_ & Hs & _). exact (Hs _ _ _ HP).
  -
    intros n ms mo code mo' Hat Hh Hminv Hsafe HX.
    destruct n as [| | | | | |c| | | |]; try contradiction. cbn [nexit] in HX. destruct HX as [-> ->].
    split; [reflexivity|]. exact (proj2 (exit_node_facts_fo segs ms mo c Hat Hh)).
  -
    intros n ms mo Hat Hh Hminv Hsafe.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + right. eexists _, _. split; reflexivity.
    + destruct (nonexit_node_facts segs n ms mo Hne Hat Hminv Hh Hsafe) as (_ & _ & Hp). left. exact Hp.
Qed.


Lemma nstep_refusal_no_grant : forall n i mo eff mo' evs eff2 mo2 evs2,
  node_input n = Some i -> nstep n mo eff mo' evs ->
  injected_family_off alloc_forced_cfg i = true ->
  refusal_b i mo (eff_ret eff) = true ->
  syscall_spec i mo (Ok eff2 mo2 evs2) -> refusal_b i mo (eff_ret eff2) = false -> False.
Proof.
  intros n i mo eff mo' evs eff2 mo2 evs2 Hi Hst Hoff Hr Hs2 Hnr2.
  destruct n; cbn [node_input] in Hi; try discriminate; injection Hi as <-; cbn [nstep node_input] in Hst;
    destruct Hst as (_ & _ & Hns);
    apply Hns; (split; [exact Hoff|]); (split; [exact Hr|]); exists eff2, mo2, evs2; split; assumption.
Qed.
