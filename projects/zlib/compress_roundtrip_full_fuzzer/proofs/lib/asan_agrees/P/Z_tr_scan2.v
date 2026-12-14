(* reloc-zl14g5 adaf079fa8319172bad7e7c7300a2030 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_dkit asan_agrees.P.Z_trees_iface asan_agrees.P.Z_tr_kit asan_agrees.P.Z_tr_rod asan_agrees.P.Z_tr_emit asan_agrees.P.Z_tr_scan1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees FillWinModel ScanModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition scR2 (L : dlay) (T mc : Z) (vt0 vt1 vt2 va1 va3 vt4 : Z) (t4x ra sp gp tp s0 s1 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t5 t6 : word) :=
  mkR ra sp gp tp (wz vt1) (wz vt2) t3 s0 s1 (wz (dl_As L + 2748)) (wz va1) (wz va3) (wz 4) (wz (T + 4 * (mc + 1) + 6)) (wz 9) a7 (wz vt0)
      s2 s3 s4 s5 (wz (dl_As L + 2506)) s7 s8 s9 s10 s11 (wz vt4) t4x t5 t6.






