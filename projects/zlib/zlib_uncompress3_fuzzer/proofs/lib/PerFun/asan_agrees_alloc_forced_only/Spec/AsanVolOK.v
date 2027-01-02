(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanVolOK.v, SHA-256
   cb44bd67272bb35f0221467cddbae35b12c6eb7b3a782f85063fe9522e00a3e5; loads name the new library's files; tactic settings
   that came from other files are Local lines; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanVolOK.v, SHA-256
   ade7520c22dbce4597b1d29dc471ee67e808dd7a517b2ec891b6a68cc6067cf8; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl
  AsanCtrlProps AsanInvAnd3More AsanFree AsanVol AsanOK.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl
  AsanCtrlProps
  AsanInvAnd3More.AsanInv AsanFree AsanVol AsanOK.
Import ListNotations.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition VOLCAP : Z := 2^30.

Theorem VOL_cost : forall RESV ATOP st mo, INV RESV ATOP [] [] st mo -> acost st <= Q_MAX ->
  commit_bytes st + zsum2 (CH [] [] st) <= VOLCAP.
Proof.
  intros RESV ATOP st mo HI HC. pose proof HI as [HA _]. pose proof (VOL_W ATOP [] [] st HA) as V. pose proof (W_cost _ _ _ _ HI) as WC.
  rewrite VOL_CONST_val in V. unfold VOLCAP, Q_MAX in *. change (2 ^ 30) with 1073741824. lia.
Qed.
