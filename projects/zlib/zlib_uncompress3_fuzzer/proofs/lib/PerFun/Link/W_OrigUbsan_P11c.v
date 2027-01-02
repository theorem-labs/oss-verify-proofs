(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_pop_arg.v (lines 89-154: the
   statement of pop_arg_spec) at theorem-labs/oss-verify-proofs@07c9dc0b0c67: its lemma pop_arg_spec with its statement
   in a module of the file's name, proved from the walk of pop_arg (zshared/P1.v, module P1.PopArg), with the call of
   __extenddftf2 from its lemma extenddftf2_spec, over the footprint that holds every access (zshared/SymPlain.v); the
   rest of the file stays there; its address written as a name of Symbols.Plain, the jump table's as a name plus an
   offset; in a module W_Plain_0b.F_extenddftf2 with its Requires, extenddftf2_post and extenddftf2_spec from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_extenddftf2.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67 (lines 23-28 and 34-85; extenddftf2_entry left out, as no other file
   uses it), extenddftf2_spec proved from the shared walk zshared/ExtendShared.v over the same footprint with the
   lemmas extenddftf2_post_eq and extenddftf2_code_P added, its address also a name of Symbols.Plain; lia first runs
   ZArithSel's hypothesis selection (a Local redefinition after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 5 Local redefinitions of tactics from Stdlib's Zify, PreOmega
   and Lia, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Plain_P11c.v, sha256
   34c8d002a3e9d508772bff4b33da6b6c1cdbd5167a20ec626e1474c8753fd9fc,
   moved to the UBSan build (each address is this build's, as a name of Symbols.Ubsan or as a number; the module paths
   Plain are PlainUT, and PlainU0 for the image; the names W_Plain_<n> are W_Ubsan_<n>); its first comment is new, and
   the comments that say reloc14 are left out; it holds pop_arg_spec, which PlainUT/F_pop_arg.v held; it takes the place
   of the removed file PlainUT/F_extenddftf2.v. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Ubsan_P11c.v, SHA-256
   18fc273c6c62d3408fa6fe82b3fc88994f64ca96472d93d48bcc66eb859b50a0; Link/W_Ubsan_P11c.v for the UBSan program without
   the zlib patch: its image, the names and addresses of its functions and data; names of files that are joined now;
   comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Link/W_OrigUbsan_P11c.v, SHA-256
   0cd4131557447f8fff31508107417b1f3fe7a750148cfb850a0465670324cc7e; with the module paths of this target. *)
(* The text of Link/W_Ubsan_P11c.v
   for the UBSan program without the zlib patch: that program's image, names and addresses. *)
(** The UBSan build's __extenddftf2 (module W_Ubsan_0b.F_extenddftf2) and pop_arg (F_pop_arg): the walks of
    zshared/ExtendShared.v and zshared/P1.v at this build's addresses.
    Link/W_Plain_P11c.v holds the same for the plain build. *)
From Stdlib Require ZArith.
From Stdlib Require NArith.
From Stdlib Require List.
From Stdlib Require Lia.
From Stdlib Require Bool.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From LinuxProcessSemantics.LinuxProcessSem Require Run.
From LinuxProcessSemantics.Riscv Require Prelude.
From LinuxProcessSemantics.Riscv Require Instr.
From LinuxProcessSemantics.Riscv Require Decode.
From LinuxProcessSemantics.Riscv Require DecodeC.
From LinuxProcessSemantics.Riscv Require Sem.
From LinuxProcessSemantics.Riscv Require Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  FmtFpAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan Require F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More P1 SymPlainAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanMemset_code_generalAndC8_2_general2.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Module W_Ubsan_0b.
From Stdlib Require ZArith.
From Stdlib Require NArith.
From Stdlib Require List.
From Stdlib Require Lia.
From Stdlib Require Bool.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From LinuxProcessSemantics.LinuxProcessSem Require Run.
From LinuxProcessSemantics.Riscv Require Prelude.
From LinuxProcessSemantics.Riscv Require Instr.
From LinuxProcessSemantics.Riscv Require Decode.
From LinuxProcessSemantics.Riscv Require DecodeC.
From LinuxProcessSemantics.Riscv Require Sem.
From LinuxProcessSemantics.Riscv Require Fpu.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan Require PImg.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require ExtendShared.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.

Module F_extenddftf2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.SFModel.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.PImg.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope bv_scope.


Definition extenddftf2_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (R : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 R)) (Z_to_bv 64 (hi64 R)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
      s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma extenddftf2_post_eq : ExtendShared.extenddftf2_post psegs = extenddftf2_post.
Proof. reflexivity. Qed.

Lemma extenddftf2_code_P : OffsetPairAnd3More.CodeAt.code_ok psegs Symbols.OrigUbsan.s___extenddftf2
  P9CodeAnd13More.ExtendSharedCode.__extenddftf2_items.
Proof. apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.

Lemma extenddftf2_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
  t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  mem_inv psegs m ->
  evt psegs (extenddftf2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (f128_of_d (bv_unsigned (reg_get F 10))) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.OrigUbsan.s___extenddftf2) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros MI. rewrite <- extenddftf2_post_eq. apply (StepFAndExecF.ExecF.evtF_evt psegs
    SymPlainAnd3More.SymPlain.allF).
  exact (ExtendShared.extenddftf2_spec psegs Symbols.OrigUbsan.s___extenddftf2
    (proj1 extenddftf2_code_P) (proj2 extenddftf2_code_P)
    SymPlainAnd3More.SymPlain.allF ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
      t4 t5 t6
    F fc m MI).
Qed.
End F_extenddftf2.
End W_Ubsan_0b.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module F_pop_arg.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Arr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.SFModel.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prelim.
Import FmtFpAnd2More.SoftFloat.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.PImg.
Import AsanMemset_code_generalAndC8_2_general2.C8_2_general2.F_pop_arg
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.F_pop_arg.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma pop_arg_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
  t6
    (F : bvmap 5 word) fc (m : word -> option byte)
    (VA : Z) (slots : list word) (i ty : Z) (slot x y : word),
  rw_cells psegs m (bv_unsigned a2) [C8 (Z_to_bv 64 (VA + 8 * i))] ->
  va_area m VA slots -> nth_error slots (Z.to_nat i) = Some slot -> (0 <= i)%Z ->
  rw_cells psegs m (bv_unsigned a0) [C8 x; C8 y] ->
  stk psegs m (bv_unsigned sp - 16) (bv_unsigned sp) ->
  mem_inv psegs m ->
  a1 = Z_to_bv 64 ty -> (ty = T_PTR \/ ty = T_INT \/ ty = T_UINT \/ ty = T_DBL) ->
  (16 <= bv_unsigned sp)%Z ->
  (bv_unsigned sp <= bv_unsigned a2)%Z -> (bv_unsigned sp <= bv_unsigned a0)%Z ->
  (bv_unsigned a2 + 8 <= bv_unsigned a0 \/ bv_unsigned a0 + 16 <= bv_unsigned a2)%Z ->
  (VA + 8 * Z.of_nat (length slots) <= bv_unsigned sp - 16 \/ bv_unsigned sp <= VA)%Z ->
  (VA + 8 * Z.of_nat (length slots) <= bv_unsigned a2 \/ bv_unsigned a2 + 8 <= VA)%Z ->
  (VA + 8 * Z.of_nat (length slots) <= bv_unsigned a0 \/ bv_unsigned a0 + 16 <= VA)%Z ->
  evt psegs (pop_arg_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (bv_unsigned a0) (bv_unsigned a2) VA slots i ty slot y m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.OrigUbsan.s_pop_arg) fc None m (seg_rom psegs)).
Proof.
  intros until y. intros APC VAA NTH Hi ARGC ST MI -> TY SPLO A2 A0 SEP1 SEP2 SEP3 SEP4.
  pose proof (va_area_bound _ _ _ VAA) as VB.
  pose proof (rw_cells_bound _ _ _ _ APC) as BAP. cbn [cells_size csize Nat.add] in BAP.
  pose proof (rw_cells_bound _ _ _ _ ARGC) as BARG. cbn [cells_size csize Nat.add] in BARG.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
  assert (CODE : OffsetPairAnd3More.CodeAt.code_ok psegs Symbols.OrigUbsan.s_pop_arg
                   (P9CodeAnd13More.P1Code.pop_arg_items (Symbols.OrigUbsan.Sec.s_rodata + 0x2344)
                     Symbols.OrigUbsan.s___extenddftf2))
    by (apply OffsetPairAnd3More.CodeAt.code_okb_sound; vm_compute; reflexivity).
  apply (StepFAndExecF.ExecF.evtF_evt psegs SymPlainAnd3More.SymPlain.allF).
  change (Z_to_bv 64 Symbols.OrigUbsan.s_pop_arg) with (Z_to_bv 64 (Symbols.OrigUbsan.s_pop_arg + 0x0)%Z).
  eapply (P1.PopArg.pop_arg_w psegs Symbols.OrigUbsan.Sec.s_rodata Symbols.OrigUbsan.Seg.top Symbols.OrigUbsan.s_pop_arg
            (Symbols.OrigUbsan.Sec.s_rodata + 0x2344)%Z Symbols.OrigUbsan.s___extenddftf2 (proj1 CODE) (proj2 CODE)
            ltac:(split; apply Z.leb_le; reflexivity) ltac:(split; [apply Z.leb_le | apply Z.ltb_lt]; reflexivity)
            ltac:(unfold OffsetPairAnd3More.SymZb.zbundle; split; [|split; [|split]]; vm_compute; reflexivity)
            ltac:(split; apply Z.leb_le; reflexivity) SymPlainAnd3More.SymPlain.allF).
  - unfold OffsetPairAnd3More.SymZb.zbundle. intros * MI0. apply SymPlainAnd3More.SymPlain.evt_evtF_allF.
    apply W_Ubsan_0b.F_extenddftf2.extenddftf2_spec. exact MI0.
  - exact APC.
  - exact VAA.
  - exact NTH.
  - exact Hi.
  - exact ARGC.
  - exact ST.
  - exact MI.
  - reflexivity.
  - exact TY.
  - exact SPLO.
  - exact A2.
  - exact A0.
  - exact SEP1.
  - exact SEP2.
  - exact SEP3.
  - exact SEP4.
  - apply SymPlainAnd3More.SymPlain.rng_allF; [apply Z.leb_le | apply Z.leb_le]; reflexivity.
  - apply SymPlainAnd3More.SymPlain.rng_allF; lia.
  - apply SymPlainAnd3More.SymPlain.rng_allF; lia.
  - apply SymPlainAnd3More.SymPlain.rng_allF; lia.
  - apply SymPlainAnd3More.SymPlain.rng_allF; lia.
  - intros t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Ft m' MU WM MI' ST' AP' ARG' VA' RG'.
    do 17 eexists.
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|].
    split; [exact AP'|]. split; [exact ARG'|]. split; [exact VA'|exact RG'].
Qed.
End F_pop_arg.
