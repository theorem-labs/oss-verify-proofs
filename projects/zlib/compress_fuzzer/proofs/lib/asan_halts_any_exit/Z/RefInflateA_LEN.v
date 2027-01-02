(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: the lemma addback00, which no proof uses, is taken out, and so is what is left
   of the section ArmLEN; files that nothing here uses are no longer loaded. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ISLayout.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastSafe.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import BvAux.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateInit1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateKZ.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateLoop.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateCalleeSpec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateCalleeSpec2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_NAME.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_HDR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_DISTEXT.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateOkb.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_DIST1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_DIST.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_LEN1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_LEN2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_LENF.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ItGen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma addback0 : forall s0 hb, is_back s0 = 0 -> 0 <= hb < 256 -> addback s0 hb = iset_back s0 hb.
Proof.
  intros s0 hb H0 Hhb. unfold addback. rewrite H0, Z.add_0_l, swrap32_small by lia. reflexivity.
Qed.
