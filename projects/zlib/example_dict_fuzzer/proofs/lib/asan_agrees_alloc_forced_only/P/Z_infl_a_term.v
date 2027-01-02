(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_ikit Z_infl_defs.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_infl_a_term () := "I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState4ares00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState9irset_retK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState2iw01K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState4ares02K47Corelib4Init5Logic2eq01I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState=inflate_state00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5icall00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5iregs00I47Corelib4Init9Datatypes4unit00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface<Z_STREAM_ENDC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface<Z_DATA_ERRORK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState4ares03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface;Z_MEM_ERROR".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma arm_DONE_eq : forall s c r, arm_DONE (mkW s c r) = ALeave (mkW s c (irset_ret r Z_STREAM_END)).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_infl_a_term ()) [] "h01ch11rh21sp;1p;2p;3g0000j14Tg001Tj23Tg003;j30Tg004]j21Tg006Aj22Tg006[g008Hg009mg00;RR0#4f2f1f0g00<2'330,10'2W1W0W2o"). Qed.
Lemma arm_BAD_eq : forall s c r, arm_BAD (mkW s c r) = ALeave (mkW s c (irset_ret r Z_DATA_ERROR)).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_infl_a_term ()) [] "h01ch11rh21sp;1p;2p;3g0000j14Tg001Tj23Tg003;j30Tg004]j21Tg006Aj22Tg006[g008Hg009mg00;RR0#4f2f1f0g00=V'330,10'2W1W0W2o"). Qed.
Lemma arm_MEM_eq : forall s c r, arm_MEM (mkW s c r) = ARet Z_MEM_ERROR (mkW s c r).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_infl_a_term ()) [] "h01ch11rh21sp;1p;3p;2g0000j13Tg003;j32Tg00?:j30Tg006Aj21Tg006[g008Hg009mg00;RR0#3g00@^f2f1f032500'1W1W0W2o"). Qed.

