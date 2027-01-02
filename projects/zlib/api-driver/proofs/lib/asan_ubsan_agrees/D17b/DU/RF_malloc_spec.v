(*                        for        (claim                   ): the UBSan (       ) twin of the r2 plain text
   D17b/DP/RF_malloc_spec.v, made by                      (names only: D17b.DP -> D17b.DU, AddrP -> AddrU, DPImg -> DUImg). *)
(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]









 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocTree ASlot_I MallocFacts_AM MallocFacts_AMP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMallocTree RMalloc_iface RAllocSlot_iface RF_malloc_core RF_malloc_top RASlot_I RF_alloc_slot RF_malloc_big RF_am_P RF_alloc_meta.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section CANSEC1. Context {rc : runConstT}.
Theorem rmalloc_spec : rmalloc_stmt.
Proof.
  exact (rmalloc_spec_proof ras_pre2 as_inv2 ralloc_slot_spec ras_pre2_intro (rbig_spec ram_pre ralloc_meta_spec ramp_big)).
Qed.

(** [lib6, route R1 / W2,           ] the same walk with the freshness conjunct (RMalloc_iface.rmalloc_stmt_z; ALLOC_ZERO_SPEC §1a) *)
Theorem rmalloc_spec_z : rmalloc_stmt_z.
Proof.
  exact (rmalloc_spec_z_proof ras_pre2 as_inv2 ralloc_slot_spec ras_pre2_intro (rbig_spec ram_pre ralloc_meta_spec ramp_big)).
Qed.
(** [lib6           ] ... and with the single-use conjunct (RMalloc_iface.rmalloc_stmt_zz; consumer Plain/F_calloc) *)
Theorem rmalloc_spec_zz : rmalloc_stmt_zz.
Proof.
  exact (rmalloc_spec_zz_proof ras_pre2 as_inv2 ralloc_slot_spec ras_pre2_intro (rbig_spec ram_pre ralloc_meta_spec ramp_big)).
Qed.

End CANSEC1.
