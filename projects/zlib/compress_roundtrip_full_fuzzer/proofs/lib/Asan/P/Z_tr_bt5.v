(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 64bf551f9c55880aa9ff4ea267159f86 *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Asan.P.Z_tr_bt_iface Core.P.Z_tr_kit Core.P.Z_tr_rod
  Asan.P.Z_tr_emit Asan.P.Z_tr_bt1 Asan.P.Z_tr_bt3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreeModel ubsan_halts.Z.BuildTreeModel
  ubsan_halts.Z.RefBuildTree1 ubsan_halts.Z.RefBuildTree3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition pqR3 (L : dlay) (T k x6v x7v hlv v n : Z) (ra sp gp tp s0 a1 s3 s5 s7 s8 s9 s10 s11 t4 t5 t6 : word) :=
  mkR ra sp gp tp (wz k) (wz x6v) (wz x7v) s0 (wz (dl_As L)) (wz v) a1 (wz 3) (wz (dl_As L + 5308)) (wz 2) (wz 1) (wz (T + v * 4)) (wz (dl_As L + 5308 + v))
      (wz T) s3 (wz (dl_As L + 5300)) s5 (wz (dl_As L + 3008)) s7 s8 s9 s10 s11 (wz hlv) t4 t5 t6.




