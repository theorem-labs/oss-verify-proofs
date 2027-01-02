(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: removed the Require of RF_free_K and RMallocKit_B2, which it does not use; lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines
   that clear unused section variables on 8 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 1 section lemma. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 2 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free_spec.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_fwrite.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_fwritex_stdout.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_main.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: each file's text after its Require lines in a module of the file's name,
   its Requires at the top of this file (only those whose names the kept texts use) and its imports inside its module;
   in modules F_fwrite and F_fwritex_stdout:
   the lemmas no other file uses removed; fwrite_diag_proof, fwritex_stdout_proof and CB_prefix_bytes_at proved from
   the shared walks of fwrite and __fwritex (zshared/P2.v) over the footprint that holds every access
   (zshared/SymPlain.v), with memcpy's call from memcpy_callw; addresses written as names of Symbols.Plain (in module
   RF_free_spec too, where Symbols.v has the name, except the ends of ranges); in module RF_main: main_from_P1, which no
   other file uses, removed, and plain_main_proof proved from the shared walk of main (zshared/P12w.v and
   zshared/P12tM.v), its addresses written as names of Symbols.Plain where Symbols.v has the name. *)
(* Modified by Theorem Labs, 2026-12: 25 Local redefinitions of tactics from Stdlib's Zify, PreOmega
   and Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free_spec.v (lines 1-171), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; removed the Require of RF_free_K and RMallocKit_B2, which it does not
   use; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof
   using lines that clear unused section variables on 8 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 13 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v and Lib/ZBridge.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Plain_1a.v, sha256
   afb8ba2bed01ac5ea977777df9db53de44b423e0023cd06c685e3c07b8519c7d,
   moved to the UBSan build (each address is this build's, as a name of Symbols.Ubsan or as a number; the module paths
   Plain are PlainUT, and PlainU0 for the image, but Plain/RunDraw.v stays; the record Rec_Plain is Rec_Ubsan); its
   first comment is new, and the comments that say reloc14 are left out; its tactics fwx_side and fwx_bounds, with their
   comment, are now in zshared/P2.v; the lemma rfp_not_img and the section Let FPT are, with 2 numbers written in
   hexadecimal, those of
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RF_free_spec.v, sha256
   b439e48bb2d3e1814c6a8dfc2b1418fd9c3082958e46f654e09913de120f4a12;
   it takes the place of the removed files PlainUT/F_fwrite.v, F_fwritex_stdout.v, RF_free_spec.v, RF_main.v,
   RF_main_A.v, RF_main_B1.v, RF_main_B2.v, RF_main_B3.v, RF_main_B4.v, RF_main_C.v and RF_main_D.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Ubsan_1a.v, SHA-256
   14560039c22b9ee6650e661cfcf2baac645371f96c17d6c565c200f261484785; items without data of Link/W_OrigUbsan_1a.v; names
   of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/W_OrigUbsan_1a_general.v, SHA-256
   79ff1fcbe9846c2132c170bc2c8822ab623c880239e0923e84999e9164482b9f and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/AD_main_C_generalAnd6More.v, SHA-256
   5a32886059414263d6edf098db0ee4900c3335fe660c1727bac29b8f74d39c56; 2 modules of those files joined in this one; loads
   and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/W_OrigUbsan_1a_generalAndF_printf_core_common_general2.v,
   SHA-256 a1436fcb6772a68e679e9f381c314306b08dafbd311ce03d90eb1027efc0a175; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them
   W_OrigUbsan_1a_generalAndF_printf_core_common_general2.<module>: W_OrigUbsan_1a_general,
   F_printf_core_common_general2. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Strings.String.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  LinuxProcessSem.StackLayout.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit
  MachineSteps_MStateAndPropExec MemAnd3More.

Module W_OrigUbsan_1a_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from W_OrigUbsan_1a (F_fwrite). *)

Module F_fwrite.
Local Set Keyed Unification.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu asan_agrees_alloc_forced_only.Lib.LiaTuning.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma land8_of_land40 : forall f, Z.land f 40 = 0 -> Z.land f 8 = 0.
Proof.
  intros f H. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec i 3) as [->|NE].
  - pose proof (f_equal (fun z => Z.testbit z 3) H) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
    change (Z.testbit 8 3) with true. change (Z.testbit 40 3) with true in T. exact T.
  - change 8 with (2^3). rewrite Z.pow2_bits_eqb by lia. destruct (Z.eqb_spec 3 i); [lia|]. apply Bool.andb_false_r.
Qed.
End F_fwrite.
End W_OrigUbsan_1a_general.

Module F_printf_core_common_general2.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from
   OrigUbsan.F_printf_ifaceAnd5More.F_printf_core_common (F_printf_core_common). *)

Module F_printf_core_common.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MemAnd3More.Exec MachineSteps_MStateAndPropExec.MState.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope bv_scope.
Ltac if_lit_F_printf_core_common :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in change c with v; cbv iota
  end.
End F_printf_core_common.
End F_printf_core_common_general2.
