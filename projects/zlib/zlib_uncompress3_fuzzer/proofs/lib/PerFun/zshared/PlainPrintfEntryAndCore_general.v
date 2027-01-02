(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; its Require lines now load Link/W_Plain_P11b.v (module W_Plain_P11b.F_memchr) in
   the place of the file that held that text before; addresses written as names of Symbols.Plain. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: L_CORE2 and L_CORE1 are proved by L_CORE2_g and L_CORE1_g of the shared walk
   zshared/PrintfCoreWhole.v at this build's values, and no longer from the lemmas of the 31 removed files
   Plain/F_printf_core_<block>.v; this file's own 33 lemmas for the blocks are removed, with the section Lets, notations
   and tactics that they and the old proofs used; the lemmas and the 2 definitions that give the walk's side conditions
   are new (memset_F, strnlen_F and arg_s_F state the walk's hypotheses at this build's values), as are 2 comments; its
   Require lines load the shared walk, zshared/PrintfCorePlainEnv.v and the files that the new lemmas name in the place
   of the removed files; the theorems printf_core_proof and printf_core1_proof keep their statements and proofs. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; towrite_g_proof and towrite_proof proved from the shared walk towrite_walk
   (zshared/P5w.v) over the footprint that holds every access (zshared/SymPlain.v), and the tactics zs, fix_ret and
   piece, which no proof uses now, removed; addresses written as names of Symbols.Plain. *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; address numerals written as their Symbols.v names (parse-only abbreviations, so
   each term is today's). *)
(* Modified by Theorem Labs, 2026-12: 15 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 4 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; lines that got too
   long are broken; 4 comments are removed in the modules F_printf_core (1), F_vfprintf (1), F_vfprintf_stdout (1),
   F_fprintf (1); a new comment says what the modules hold; the proofs are the sources' own; the sources, in the order
   of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_printf_core.v,
   sha256 2b0589576bde72fa882eea4ed598f8371f13a7dc77fdb9f64f3ecac282e6efc9;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_vfprintf.v,
   sha256 0e44e43ffb65a245f503272312cee9c0dfc772c118c2d3ef71522931ca84df15;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_vfprintf_stdout.v,
   sha256 517bc9f5e359195eff95511a67adb2baebbeeecffc0034a2f980872d6ad75377;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_fprintf.v,
   sha256 488a59aa4554a916e88d43cbf52e3d024b17ae738595abbf54d80b46de40ac35. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PlainPrintfEntryAndCore.v, SHA-256
   30d1eb7d508318326e0232835da43af07191cf57769cf8684d9dba53069f7d52; items without data of
   asan_agrees_alloc_forced_only/OrigPlain/PlainPrintfEntryAndCore.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: with text from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/F_fmt_fp_lib.v, SHA-256
   fcea8bfc108e1e1d160d329299e8ba3a909265135417f149850e8050404d0459; loads and names of other files brought up to date.
   *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/PlainPrintfEntryAndCore_general.v, SHA-256
   45ecf6a170fa2dcf09d94a4946a1f65e0e3166c2375dae747073eed36fcc5d8f; with the module paths of this target. *)
(* 2 modules: definitions, lemmas and tactics that hold no data of the program, from OrigPlain.PlainPrintfEntryAndCore
   (F_vfprintf_stdout, F_fprintf). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require SysStepAndMonadX
  ITree MachineSteps_MStateAndPropExec StoreFast MemAnd3More LiaTuning MachineStepsAndNumberGoals ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module F_vfprintf_stdout.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu SysStepAndMonadX.SysStep ITree MemAnd3More.Exec MachineStepsAndNumberGoals.Step
  MachineSteps_MStateAndPropExec.MState ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning F_fmt_fp_lib
  asan_agrees_alloc_forced_only.Lib.StoreFast.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope mspec_scope.
Local Ltac lia ::= lia3.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
Ltac ienter := lazymatch goal with |- StdioAnd5More.Monad.implM _ _ _ _ _ => unfold StdioAnd5More.Monad.implM; apply
  impl_from_evt | |- ITree.impl _
  _ _ _ _ => apply impl_from_evt | _ => idtac end.
Import ZArithSel.
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma land_mod_low : forall f c k, 0 <= k -> 0 <= c < 2^k -> Z.land f c = Z.land (f mod 2^k) c.
Proof.
  intros f c k Hk Hc. rewrite <- (Z.land_ones f k) by lia. rewrite <- Z.land_assoc, (Z.land_comm (Z.ones k) c),
    Z.land_ones by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma land_sub_mask : forall u a b, Z.land a b = b -> Z.land u a = 0 -> Z.land u b = 0.
Proof. intros u a b Hab Hu. rewrite <- Hab, Z.land_assoc, Hu. apply Z.land_0_l. Qed.
Lemma mod_128_of_32 : forall a, (a mod 2^32) mod 128 = a mod 128.
Proof.
  intros a. change 128 with (2^7). rewrite <- !Z.land_ones by lia. rewrite <- Z.land_assoc. reflexivity.
Qed.
Lemma land_low7 : forall a c, 0 <= c < 128 -> Z.land a c = Z.land (a mod 128) c.
Proof. intros a c Hc. change 128 with (2^7). apply land_mod_low; lia. Qed.
End F_vfprintf_stdout.

Module F_fprintf.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning F_vfprintf_stdout
  asan_agrees_alloc_forced_only.Lib.StoreFast.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac lia ::= lia3.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma flags40_8 : forall f, Z.land f 40 = 0 -> Z.land f 8 = 0.
Proof. intros f. apply land_sub_mask. reflexivity. Qed.
Lemma flags40_32 : forall f, Z.land f 40 = 0 -> Z.land f 32 = 0.
Proof. intros f. apply land_sub_mask. reflexivity. Qed.
Lemma forall_range_b : forall l, forallb (fun c => (0 <=? c) && (c <? 256))%bool l = true -> Forall (fun c => 0 <= c <
  256) l.
Proof.
  intros l H. rewrite forallb_forall in H. apply Forall_forall. intros c Hc. specialize (H c Hc).
  apply andb_prop in H. destruct H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.
End F_fprintf.
