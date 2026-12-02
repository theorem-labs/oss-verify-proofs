(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]
 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode Image.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim STree Malloc Gap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import OldShims.                   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma top_pos_dslP : 0 < reserved_top (segments_reserved psegs).
Proof. rewrite reserved_top_plain. reflexivity. Qed.
Lemma ceil_dslP : reserved_top (segments_reserved psegs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo.
Proof. rewrite reserved_top_plain, alloc_ceiling_lo_val. vm_compute. discriminate. Qed.
Lemma floor_dslP : reserved_top (segments_reserved psegs) + brk_aslr_max + 2^34 + 8 * PGSZ <= FLOOR.
Proof. rewrite reserved_top_plain. vm_compute. discriminate. Qed.
Lemma resv_dslP : live_bytes (segments_reserved psegs) <= 2^30.
Proof. rewrite segments_reserved_plain. vm_compute. discriminate. Qed.
(*                the 727 QI_init's 2^33 launch bound, as row 14's low_plain *)
Lemma low_dslP : reserved_top (segments_reserved psegs) + brk_aslr_max <= 2 ^ 33.
Proof. rewrite reserved_top_plain. vm_compute. discriminate. Qed.
