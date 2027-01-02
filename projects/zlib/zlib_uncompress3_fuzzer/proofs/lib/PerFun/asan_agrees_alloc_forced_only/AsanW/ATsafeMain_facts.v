(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ATsafeMain.v, SHA-256
   8b37c211f8f4292deae2d6e194dfb135b56bac2e7817cd1d87379b22bcd8b2b6; items without data of
   asan_agrees_alloc_forced_only/AsanW/ATsafeMain.v; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ATsafeMain_facts.v, SHA-256
   af7a91269c6f1a8cc255b6933d920c8573b89683e0e4f535bebafc70aae16bb0; with the module paths of this target. *)
(* 1 module: statements about the program's image that state no address, word or byte of it, from AsanW.ATsafeMain
   (ATsafeMain). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool micromega.Lia Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.Fs LinuxProcessSem.State
  LinuxProcessSem.Specs LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit
  RunConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanMainEntry
  MainFactsAsan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl
  AsanInvAnd3More AsanHandoff.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanHandoff_general.

Module ATsafeMain.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run AsanMainEntry.MainExport
  MainFactsAsan AsanCtrl AsanInvAnd3More.AsanInv AsanHandoff_general.AsanHandoff AsanHandoff AsanW.AImg RunConst
    STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Section V.
Context {rc : runConstT}.
Variable V : nat -> Z.
Hypothesis HP : Forall (pfact_ok V) asan_pure_facts.
Hypothesis HAT : a_usp0 V - 8388608 = ATOP.
Local Notation SB := (a_space_beg0 V).
Local Notation PA := (a_ptr_array0 V).
Lemma HSB : 0 <= SB /\ SB + K_SPACE_SIZE <= ATOP.

    Proof using rc V HP HAT.
    pose proof (placement_facts V HP) as (H1 & H2 & H3 & H4 & H5 & H6 & H7). unfold a_space_beg0, K_SPACE_SIZE, PRIM_SZ,
      a_usp0 in *. lia. Qed.
Lemma HPA : 0 <= PA /\ PA + K_PTRARR_RESERVE <= ATOP.

    Proof using rc V HP HAT.
    pose proof (placement_facts V HP) as (H1 & H2 & H3 & H4 & H5 & H6 & H7). unfold a_ptr_array0, K_PTRARR_RESERVE,
      PTR_SZ, a_usp0 in *. lia. Qed.
Lemma SB_al : SB mod 4096 = 0.

    Proof using rc V HP.
    pose proof (space_beg0_facts V HP) as (H1 & _). apply (Z.mod_divide _ 65536) in H1; [|lia]. destruct H1 as [q Hq].
      rewrite Hq.
         replace (q * 65536) with ((q * 16) * 4096) by lia. apply Z.mod_mul. lia. Qed.
Lemma PA_al : PA mod 4096 = 0.
  Proof. pose proof (space_beg0_facts V HP) as (_ & _ & H & _). exact H. Qed.
End V.
End ATsafeMain.
