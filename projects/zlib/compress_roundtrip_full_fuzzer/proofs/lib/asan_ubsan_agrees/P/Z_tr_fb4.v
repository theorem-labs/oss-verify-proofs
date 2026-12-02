(* reloc-zl14g5 4be128182a3cc3aae50cedc60f5d6c74 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_tr_cb3 Z_tr_st4 Z_tr_fb1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 FillWinModel TrSmallModel FlushBlockModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).




Lemma lmax_eqm : forall lmax, (65535 + lmax - 255) mod 2^16 = (lmax - 256) mod 2^16.
Proof. intros. replace (65535 + lmax - 255) with (lmax - 256 + 1 * 2^16) by lia. apply Z.mod_add. lia. Qed.








Lemma mb_eqm : forall mb, (65535 + mb - 2) mod 2^16 = (mb - 3) mod 2^16.
Proof. intros. replace (65535 + mb - 2) with (mb - 3 + 1 * 2^16) by lia. apply Z.mod_add. lia. Qed.


