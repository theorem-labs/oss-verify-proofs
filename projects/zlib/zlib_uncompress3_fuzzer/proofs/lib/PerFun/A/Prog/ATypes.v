(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the types alayout, abkind, ablock, enq_kind, gqd, region copied whole, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v (lines 90-94, 107-108: alayout, abkind, ablock); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_afree_tail.v (lines 99-101, 103: enq_kind, gqd); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/Stdio_kit.v (line 122: region), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/ATypes.v, SHA-256
   26d6bdf33dd355cf51dd1232c34067cc757820942fadbb5a87cd532ffe2a1c3c; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/A/Prog/ATypes.v,
   SHA-256 51a8f6f27be706221e7c48312e8ac78a0f72df8eaec22b78bad35da8e3c716a2; with the module paths of this target. *)
(** * The ASan contracts' types that name no image

    The files of the two ASan builds (asan_agrees_alloc_forced_only/AsanW/, asan_ubsan_agrees_alloc_forced_only/BothW/)
    and the shared walks take these types from here, so that each has one definition. *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanCtrl.

Record alayout := mkALayout {
    al_V : nat -> Z;
    al_w : bool;
    al_U : list (list Z)
  }.
Inductive abkind := ABHeap (p : aptr) | ABFake (cls : Z).
Record ablock := mkABlock { ab_kind : abkind; ab_addr : Z; ab_size : Z }.
Inductive enq_kind :=
  | EkAppend (nx bsz cnt : Z) (hs : list word) (cnt24 : Z) (maxc csz stj : word)
  | EkNew (full : bool) (nx bsz cnt24 : Z) (maxc csz stj idxw : word) (chunks : list word) (spacebeg b : Z) (hs : list word).
Record gqd := mkGQ { g_drain : bool; g_full : bool; g_nb : Z; g_fst : Z; g_lst : Z; g_qb : Z; g_nx : Z }.
Record region := mkRegion { r_lo : Z; r_hi : Z; r_rlo : Z; r_rhi : Z }.
