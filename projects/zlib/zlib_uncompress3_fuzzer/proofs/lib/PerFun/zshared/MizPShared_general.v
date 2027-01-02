(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: mem_is_zero_spec of F_mem_is_zero.v restated for any image and code address (1
   function stepped by the shared step from code hypotheses; 3 per-build addresses as section variables with range
   facts), from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_mem_is_zero.v (lines
   16-192: its definitions, tactics and lemmas, mem_is_zero_spec among them), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address written out (the image's upper end as the section variable
   img_hi); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia
   likewise; Proof using lines that clear unused section variables on 9 section lemmas; closing theorem
   mem_is_zero_c_w (the contract over the family's symbol record); the tactic is_Zlit is renamed p1_is_Zlit. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/MizPShared.v, SHA-256
   3dae3464c2e0f1fb512b8f7acbcbeada01dbdd3aa7c24811c4c7b80a1cbf440c; items without data of zshared/MizPShared.v; names
   of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/MizPShared_general.v, SHA-256
   60be12b5c458fd71a4c09759907f67eb8f3b571e64596eb249ebf00aa387daf7; with the module paths of this target. *)
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from MizPSharedAnd2More.MizPShared
   (MizPShared). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  StoreFast
  ZifyLit.

Module MizPShared.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Shadow ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Open Scope Z_scope.
Ltac p1_is_Zlit a := lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.
Local Open Scope Z_scope.
Ltac fold_lits :=
  repeat match goal with
  | |- context [Z.b2z (?a <? ?b)%Z] => p1_is_Zlit a; p1_is_Zlit b;
    let v := eval vm_compute in (Z.b2z (a <? b)%Z) in change (Z.b2z (a <? b)%Z) with v
  | |- context [Z.b2z (?a =? ?b)%Z] => p1_is_Zlit a; p1_is_Zlit b;
    let v := eval vm_compute in (Z.b2z (a =? b)%Z) in change (Z.b2z (a =? b)%Z) with v
  | |- context [Z.add ?a ?b] => p1_is_Zlit a; p1_is_Zlit b;
    let v := eval vm_compute in (Z.add a b) in change (Z.add a b) with v
  | |- context [Z.lor ?a ?b] => p1_is_Zlit a; p1_is_Zlit b;
    let v := eval vm_compute in (Z.lor a b) in change (Z.lor a b) with v
  end.
Local Open Scope Z_scope.
Section Proofs.
Local Open Scope Z_scope.
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (m :
  word -> option byte).
Local Notation B := (bv_unsigned a0).
Local Notation n := (bv_unsigned a1).
Local Open Scope Z_scope.
Hypothesis SB : shadow_bytes m B (B + n) (fun _ => 0%Z).
Local Open Scope Z_scope.
Hypothesis BHI : (B + n + 8 <= 2^64)%Z.
Local Open Scope Z_scope.
Lemma B_bound : (0 <= B /\ B + n <= 2^64 /\ 0 <= n)%Z.
  Proof using a0 a1 m SB BHI. ltac2:(PinC.pin_clear [@a0; @a1; @m; @SB; @BHI; @segs; @za; @d_156; @d_160;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @ZCA; @ZOK]). destruct SB as (A & C & _). pose proof
    (bv_unsigned_in_range 64 a1). lia. Qed.
End Proofs.
End MizPShared.
