(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ImgFacts.v, SHA-256
   483fa75a2a79059563dbd69aec71e36ffa21359e9ef3c20df9897829ac51335e and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/EquivK_needs.v, SHA-256
   aea3de70dcb273b19ca86e19c925bea979f84f74c7586616e833218ec2126bda; 2 files joined in one, each a module with its old
   name; the library's path; the target's name and the library's path; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ImgFactsAndEquivK_needs.v,
   SHA-256 fb4b731cee5faec1399edc8a998e1acf063c94e0f385294cdb35d6eb458ca2b5; one module of it, as a file of its own;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date;
   comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ImgFacts.v, SHA-256
   4ea4170e94a4b85b5c2ac5440c7483815f14eb182cb029c22358d122057a463d; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  Decode
  RegsEquivAnd2More.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    RegsEquivAnd2More.Image.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim STree
  MallocAnd3More RSimAnd8More.
Import Prelim STree MallocAnd3More.Malloc RSimAnd8More.Gap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0 Require Import UImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma ceil_plain : reserved_top (segments_reserved psegs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo.
Proof. rewrite reserved_top_plain, alloc_ceiling_lo_val. vm_compute. discriminate. Qed.
Lemma ceil_ubsan : reserved_top (segments_reserved usegs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo.
Proof. rewrite reserved_top_ubsan, alloc_ceiling_lo_val. vm_compute. discriminate. Qed.
Lemma floor_plain : reserved_top (segments_reserved psegs) + brk_aslr_max + 2^34 + 8 * PGSZ <= FLOOR.
Proof. rewrite reserved_top_plain. vm_compute. discriminate. Qed.
Lemma floor_ubsan : reserved_top (segments_reserved usegs) + brk_aslr_max + 2^34 + 8 * PGSZ <= FLOOR.
Proof. rewrite reserved_top_ubsan. vm_compute. discriminate. Qed.
(* the image bound that KLink KL_init (so Spec/LB_WNtfAnd7More.ModelInv GI_init and Spec/LB_WMallocAnd3More.LB_Init
   QI_init) takes: it puts start_brk far below the vDSO pair. *)
Lemma low_plain : reserved_top (segments_reserved psegs) + brk_aslr_max <= 2 ^ 33.
Proof. rewrite reserved_top_plain. vm_compute. discriminate. Qed.
Lemma low_ubsan : reserved_top (segments_reserved usegs) + brk_aslr_max <= 2 ^ 33.
Proof. rewrite reserved_top_ubsan. vm_compute. discriminate. Qed.
Lemma resv_plain : live_bytes (segments_reserved psegs) <= 2^30.
Proof. rewrite segments_reserved_plain. vm_compute. discriminate. Qed.
Lemma resv_ubsan : live_bytes (segments_reserved usegs) <= 2^30.
Proof. rewrite segments_reserved_ubsan. vm_compute. discriminate. Qed.
Lemma top_pos_plain : 0 < reserved_top (segments_reserved psegs).
Proof. rewrite reserved_top_plain. reflexivity. Qed.
Lemma top_pos_ubsan : 0 < reserved_top (segments_reserved usegs).
Proof. rewrite reserved_top_ubsan. reflexivity. Qed.
Lemma lim_p : 2^31 <= source_alloc_limit. Proof. vm_compute. discriminate. Qed.
Lemma lim_u : 2^31 <= target_alloc_limit. Proof. vm_compute. discriminate. Qed.
Lemma lim_s : 2^31 <= sanitizer_source_limit. Proof. vm_compute. discriminate. Qed.
