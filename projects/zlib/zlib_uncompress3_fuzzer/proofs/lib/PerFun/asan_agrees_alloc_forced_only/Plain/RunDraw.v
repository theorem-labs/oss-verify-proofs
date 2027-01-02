(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); its tactic sec_facts is Local. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RunDraw.v, SHA-256
   2db7005ca6da216465338da915261917b34c61425477ea3e2fa9a6120a824674; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: one tactic that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RunDraw.v, SHA-256
   31231eaeca2dc68c67d0f9ac355f33ab17d6036ac0974d268469707b938e85ff; with the module paths of this target. *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Export STRW_memsetAndRunDraw.RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Ltac atop_facts :=
  lazymatch goal with
  | _ : (0x7fff7f800000 <= @ATOP _ <= 0x7FFFFF800000)%Z |- _ => idtac
  | |- context [@ATOP _] => pose proof atop_range as ATOPR
  | _ : context [@ATOP _] |- _ => pose proof atop_range as ATOPR
  | _ => idtac
  end.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Definition pstage_len_sig : { n : nat | Z.of_nat n = 65536 }.
Proof. exists (Z.to_nat 65536). apply Z2Nat.id. apply Z.leb_le. reflexivity. Qed.
Definition PSTAGE_LEN : nat := proj1_sig pstage_len_sig.
Lemma PSTAGE_LEN_Z : Z.of_nat PSTAGE_LEN = 65536.
Proof. exact (proj2_sig pstage_len_sig). Qed.
Ltac stage_facts :=
  lazymatch goal with
  | _ : Z.of_nat PSTAGE_LEN = 65536 |- _ => idtac
  | |- context [PSTAGE_LEN] => pose proof PSTAGE_LEN_Z as PSTAGER
  | _ : context [PSTAGE_LEN] |- _ => pose proof PSTAGE_LEN_Z as PSTAGER
  | _ => idtac
  end.
Ltac lia := atop_facts; stage_facts; Stdlib.micromega.Lia.lia.
Ltac nia := atop_facts; stage_facts; Stdlib.micromega.Lia.nia.
