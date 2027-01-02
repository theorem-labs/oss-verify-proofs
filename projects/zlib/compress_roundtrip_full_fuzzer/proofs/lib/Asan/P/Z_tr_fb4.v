(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 4be128182a3cc3aae50cedc60f5d6c74 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_tr_kit Core.P.Z_tr_rod Asan.P.Z_tr_emit Asan.P.Z_tr_cb3
  Asan.P.Z_tr_st4 Asan.P.Z_tr_fb1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel ubsan_halts.Z.FlushBlockModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).




Lemma lmax_eqm : forall lmax, (65535 + lmax - 255) mod 2^16 = (lmax - 256) mod 2^16.
Proof. intros. replace (65535 + lmax - 255) with (lmax - 256 + 1 * 2^16) by lia. apply Z.mod_add. lia. Qed.








Lemma mb_eqm : forall mb, (65535 + mb - 2) mod 2^16 = (mb - 3) mod 2^16.
Proof. intros. replace (65535 + mb - 2) with (mb - 3 + 1 * 2^16) by lia. apply Z.mod_add. lia. Qed.


