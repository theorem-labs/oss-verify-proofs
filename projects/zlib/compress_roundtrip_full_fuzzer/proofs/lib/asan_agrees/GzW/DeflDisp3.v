(* reloc-zl14g5 24e824defefa4c1c2a934b52d2f8c431 *)
                                                  
(** * GzW.DeflDisp3: deflate()'s entry and status dispatch with GZIP_STATE (57) on gzio_fuzzer's image
(* reloc_lits: moved to the unpatched link (inv3) *)

    submission 5's [P.Zg_defl_entry.defl_entryg] and [P.Zg_defl.defl_dispg] take the statuses 42, 113 and 666; these
    add 57.  At the entry, deflateStateCheck accepts 57 through the same status bitmask as 113.  At the dispatch,
    57 is neither 42 nor 666 and reaches the GZIP_STATE test at         ([GzW.DeflGzHdr.DKG]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_dkit asan_agrees.P.Z_trees_iface asan_agrees.P.Z_defl_iface asan_agrees.P.Z_slow_kit
  asan_agrees.P.Z_defl_kit asan_agrees.P.Z_defl_arms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW Require Import DeflGzHdr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section DISP3.
Variables (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).

(** [P.Zg_defl_entry.defl_entryg] with status 57 also accepted (its proof, with the 57 case added) *)

Variable flush : Z.
Hypothesis HFL : flush = 0 \/ flush = 4 \/ flush = 5.

(** [P.Zg_defl.defl_dispg] with the GZIP_STATE arm: status 57 goes to the test at         *)
End DISP3.
