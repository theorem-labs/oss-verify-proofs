(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_dict_fuzzer_asan.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanAcctImages () := "K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct@wx_segs_nowrap_bI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcctCwx_segs_nowrap_of_bC69OSSVerify4zlibCexample_dict_fuzzer6images4AsanDAsan_loaded_segmentsI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition Asan_top : Z := 0x61b000%Z.
Lemma Asan_wx_nowrap : wx_segs_nowrap Tgt_example_dict_fuzzer_asan_loaded_segments.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanAcctImages ()) [] "p;2p;1p;3g0000j23Tg000Jj12Tg0025j30Tg002Oj21Tg004=R0g005CR1g005cR2'3%20=012d'1o"). Qed.

