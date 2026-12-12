(* reloc-zl14g5 03771a026a2954063cb5c13f9177ea2c *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_dkit asan_agrees.P.Z_trees_iface asan_agrees.P.Z_tr_bt_iface asan_agrees.P.Z_tr_kit asan_agrees.P.Z_tr_rod asan_agrees.P.Z_tr_emit asan_agrees.P.Z_tr_bt1 asan_agrees.P.Z_tr_bt3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1 RefBuildTree3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition pqR2 (L : dlay) (T k x6v x7v hlv v n : Z) (ra sp gp tp s0 a0 a1 s3 s5 s8 s9 s10 s11 t4 t5 t6 : word) :=
  mkR ra sp gp tp (wz (dl_As L + 5308 + v)) (wz (T + v * 4)) (wz k) s0 (wz (dl_As L)) a0 a1 (wz 3) (wz (dl_As L + 5308)) (wz 2) (wz 1) s5 (wz v)
      (wz T) s3 (wz (dl_As L + 5300)) t5 (wz (dl_As L + 3008)) t6 s8 s9 s10 s11 (wz x6v) (wz x7v) (wz hlv) t4.




