(* SPDX-License-Identifier: MIT *)
(** * HaltsPOkr — compress_fuzzer plain halts with status 0 or 2, the core

    [HaltsFO.halts_plain_core] of [asan_ubsan_halts_any_exit] with the exit set [okr_codes]: the
    same program-tree refinement of the plain build, the same no-refusal fact and the same [NoCkFail] (proved in
    [FO.NoCkStandIn]), through [HaltsOkr.halts_core_of_impl_okr]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Image.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Stage.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Src_zlib_compress_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require ModelInv.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zlib_closed Impl_closed.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require HaltsFO FO.NoCkStandIn.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts Require Import ExitsIn HaltsOkr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** The plain build: halting with status 0 or 2 under memory forced-only, no budget premise. *)
Theorem halts_plain_core_okr :
  halts_core alloc_forced_cfg source_alloc_limit okr_codes
    (mkImage Src_zlib_compress_fuzzer_repro.M.loaded_segments Src_zlib_compress_fuzzer_repro.M.init_pc
             Src_zlib_compress_fuzzer_repro.M.phdrs).
Proof.
  exact (halts_core_of_impl_okr OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO.NoCkStandIn.no_ckfail psegs pstage _ _
           OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.ModelInv.segs_ok_psegs
           (OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P.Impl_closed.impl_P_of_zlib (fun CE => @OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P.Zlib_closed.zR CE)
              OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P.Zlib_closed.zlib_closed_all)
           OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.HaltsFO.prog_no_enomem_P).
Qed.
