(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: made from RT_freeA2.v: the replay data of the proof of segA_run, moved here so that each file is under 5 MiB. *)
(* Modified by Theorem Labs, 2026-11: its replay data moved to RT_freeA2_data1.v to RT_freeA2_data6.v, which this file requires, so that each file is under 1 MiB. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.A Require RT_freeA2_data1 RT_freeA2_data2 RT_freeA2_data3 RT_freeA2_data4 RT_freeA2_data5 RT_freeA2_data6.

Ltac2 kr_d_segA_run () := (String.concat "" [RT_freeA2_data1.kr_s1_1_RT_freeA2_data (); RT_freeA2_data2.kr_s1_2_RT_freeA2_data (); RT_freeA2_data3.kr_s1_3_RT_freeA2_data (); RT_freeA2_data4.kr_s1_4_RT_freeA2_data (); RT_freeA2_data5.kr_s1_5_RT_freeA2_data (); RT_freeA2_data6.kr_s1_6_RT_freeA2_data ()]).
