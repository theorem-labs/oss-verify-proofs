(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_w7g.v, SHA-256
   dc47ea375d56c59eb78311f8f749b728391bb897f236f68f07e1dacc5231c6cf; loads name the new library's files; tactic settings
   that came from other files are Local lines; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_w7g.v, SHA-256
   5d48f6392da52298abde99ca1540adb1c73dec88b46cdb7d416281d20c9d6e75; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require Import IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require
  InfPure_entryAnd3More
  InfPure_w7.
Import InfPure_entryAnd3More.InfPure InfPure_w7.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma RNG_len_set : forall cx st lf cf l', IDefs.RNG cx st lf cf -> 0 <= l' <= t_length st ->
  IDefs.RNG cx (st_le st (t_mode st) l' (t_extra st)) lf cf.
Proof.
  intros cx st lf cf l' R HL.
  destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  unfold IDefs.RNG, st_le in *. icx_cbn. destr_conj R. split_conj; try assumption; lia.
Qed.

Lemma sinv_match_win : forall cx st lf cf, sinv cx st lf cf ->
  (c_w cx = 0 -> t_whave st = 0 /\ t_wnext st = 0) /\ (c_w cx <> 0 -> t_whave st <= 32768 /\ t_wnext st < 32768).
Proof.
  intros cx st lf cf (_ & W & _). unfold WIN in W. destruct W as (W0 & W1). split; [exact W0|].
  intros NZ. destruct (W1 NZ) as (A & B & _). unfold WIN_SIZE in *. lia.
Qed.
