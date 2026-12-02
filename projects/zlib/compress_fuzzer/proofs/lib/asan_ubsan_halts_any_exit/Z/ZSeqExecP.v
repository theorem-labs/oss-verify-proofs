(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the argv strings are addressed from the stack top and the executable name (cat_string_base is the model's string_base_addr, with cat_string_off, cat_block_head and cat_string_base_offset relating it to the stack pointer under entry_launch_ok_va), the stack read lemmas read the launch's entry_stack_image, wrap_mem_below and argv_ptr_bounds take the launch premise, and tw_write_gen, tw_write_rec and tw_write_ret take the access_okb premise; the new text is as in LPS 727298f3's theories/Common/CatExec.v, SeqExec.v and FileSim.v. *)
(* Modified by Theorem Labs, 2026-11: made from projects/cjson/cjson_read_fuzzer/proofs/lib/AS/SymStepR.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 7 of its 10 lines of code are new or changed and 2267 lines of the source are left out. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From Stdlib Require Import FunctionalExtensionality.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Definition argv_layout_slack : Z := 4300000%Z.

