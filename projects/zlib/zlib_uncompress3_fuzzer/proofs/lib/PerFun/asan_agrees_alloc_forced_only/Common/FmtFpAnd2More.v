(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lor_disjoint_add, land_even_mask, land_1 and land_W64 moved here, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/SFModel.v (lines 86-87, 89-95, 97-100:
   lor_disjoint_add, land_even_mask, land_1, land_W64), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry
   points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires). *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/SoftFloat.v, SHA-256
   a2a071bc548dfe86acd94452f64cf2f78edf500768a6d1209f9dba58f67dc280 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/FmtFp.v, SHA-256
   370a6f518eb159598fc9d158dedc04e3b012480228eeced38e8fa7115963d467; 2 files joined in one, each a module with its old
   name; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/FmtFpAndSoftFloat.v, SHA-256
   d7d27479c66cf78fbbe32b1bfc9b4977eef3d8821ffe5d6ac015d3884571742f and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/SoftFloat_convert.v, SHA-256
   f16f779f45357e4aade9d67f0ac75f683ca7027cb154f7450c2603744e3840bf; 3 modules of those files joined in this one;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/FmtFpAnd2More.v, SHA-256
   7966a6a58ab5bc8b802301c00a98d9822ef1c7d3fb045dedb01112b16e11c4e2; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them FmtFpAnd2More.<module>: SoftFloat_convert,
   SoftFloat, FmtFp. *)
From Stdlib Require ZArith.ZArith Bool.Bool Lists.List micromega.Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SoftFloat_masks.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim.

Module SoftFloat_convert.
(* Items without data of SoftFloat. *)
Import Stdlib.ZArith.ZArith Stdlib.Bool.Bool Stdlib.Lists.List Stdlib.micromega.Lia.
Unset Lia Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Export SoftFloat_masks.
Example ex_of_d_15 : f128_of_d 0x3ff8000000000000 = 0x3fff8000000000000000000000000000.
Proof. vm_compute. reflexivity. Qed.
Example ex_of_d_minsub : f128_of_d 0x0000000000000001 = 0x3bcd0000000000000000000000000000.
Proof. vm_compute. reflexivity. Qed.
Example ex_of_d_maxsub : f128_of_d 0x800fffffffffffff = 0xbc00ffffffffffffe000000000000000.
Proof. vm_compute. reflexivity. Qed.
Example ex_of_d_snan : f128_of_d 0x7ff0000000000001 = 0x7fff0000000000001000000000000000.
Proof. vm_compute. reflexivity. Qed.
End SoftFloat_convert.

Module SoftFloat.
Import Stdlib.ZArith.ZArith Stdlib.Bool.Bool Stdlib.Lists.List Stdlib.micromega.Lia.
Unset Lia Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Export SoftFloat_convert.
End SoftFloat.

Module FmtFp.
Import Stdlib.ZArith.ZArith Stdlib.Bool.Bool Stdlib.Lists.List Stdlib.micromega.Lia.
Import ListNotations.
Open Scope Z_scope.
Import Prelim.
Import SoftFloat.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Notation "'let?' x ':=' e 'in' k" :=
  (match e with Some x => k | None => None end)
  (at level 200, x pattern, e at level 100, k at level 200, only parsing).

Definition ALT_FORM : Z := 8.
Definition ZERO_PAD : Z := 65536.
Definition LEFT_ADJ : Z := 8192.
Definition PAD_POS  : Z := 1.
Definition MARK_POS : Z := 2048.
Definition INT_MAX  : Z := 2147483647.
Definition INTMAX_MAX : Z := 9223372036854775807.

Definition PAD_FUEL := 64%nat.

Definition out (o bytes : list Z) : list Z := o ++ bytes.

Definition pad_loop_body (c : Z) (s : Z * list Z) : Z * list Z :=
  let '(l, o) := s in
  let o := out o (zrepeat c 256) in
  (l - 256, o).

Fixpoint pad_loop (c : Z) (fuel : nat) (s : Z * list Z) {struct fuel} : option (Z * list Z) :=
  match fuel with
  | O => None
  | S fuel' =>
      let '(l, o) := s in
      if 256 <=? l then pad_loop c fuel' (pad_loop_body c s) else Some s
  end.

Definition pad (o : list Z) (c w l fl : Z) : option (list Z) :=
  if negb (Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) =? 0) || (w <=? l) then Some o
  else
    let l := w - l in
    let? (l, o) := pad_loop c PAD_FUEL (l, o) in
    Some (out o (zrepeat c l)).
End FmtFp.
