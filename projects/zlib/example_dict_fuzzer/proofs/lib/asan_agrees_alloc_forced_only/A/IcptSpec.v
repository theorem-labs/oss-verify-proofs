(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/openssl/bignum/lib/A/IcptSpec.v, with its module paths changed; 1 of its 38 lines of code is new or changed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/libreac/fuzz_boxreg/proofs/lib/A/Bz/A/IcptSpec.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 7 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/asan_halts_any_exit/A/IcptSpec.v, with its module paths changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import StrFun.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition memchr_chk (c n : Z) (buf : list byte) : Z :=
  match find_byte c (firstn (Z.to_nat n) buf) with Some i => Z.of_nat i + 1 | None => n end.

Definition strnlen_ok (s n : Z) (buf : list byte) : Prop := memchr_ok s 0 n buf.
Definition strnlen_chk (n : Z) (buf : list byte) : Z := memchr_chk 0 n buf.

Definition strnlen_known (k : Z) (buf : list byte) : Prop := Z.min (strnlen_res k buf + 1) k <= Z.of_nat (length buf).

Fixpoint strncmp_idx_aux (b1 b2 : list byte) (k : nat) : nat :=
  match k with
  | O => O
  | S k' => match b1, b2 with
            | x :: b1', y :: b2' => if negb (bv_unsigned x =? bv_unsigned y) || (bv_unsigned x =? 0) then O
                                    else S (strncmp_idx_aux b1' b2' k')
            | _, _ => O
            end
  end.
Definition strncmp_idx (n : Z) (b1 b2 : list byte) : Z := Z.of_nat (strncmp_idx_aux b1 b2 (Z.to_nat n)).
Definition strncmp_sz (n : Z) (b1 b2 : list byte) : Z := Z.min (strncmp_idx n b1 b2 + 1) n.

Definition strncmp_ok (n : Z) (b1 b2 : list byte) : Prop :=
  strncmp_sz n b1 b2 <= Z.of_nat (length b1) /\ strncmp_sz n b1 b2 <= Z.of_nat (length b2).
Definition strncmp_res (n : Z) (b1 b2 : list byte) : Z :=
  let i := Z.to_nat (strncmp_idx n b1 b2) in
  if strncmp_idx n b1 b2 =? n then 0
  else match nth_error b1 i, nth_error b2 i with
       | Some x, Some y => if bv_unsigned x <? bv_unsigned y then -1 else if bv_unsigned y <? bv_unsigned x then 1 else 0
       | _, _ => 0
       end.

