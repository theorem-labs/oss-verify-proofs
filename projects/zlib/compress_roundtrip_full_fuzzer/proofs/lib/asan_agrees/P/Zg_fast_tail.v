(* reloc-zl14g5 87498a6b477193098cbc72910d019c08 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_dkit asan_agrees.P.Z_trees_iface asan_agrees.P.Z_defl_iface plain_halts.P.Z_slow_model asan_agrees.P.Z_slow_kit asan_agrees.P.Zg_fast_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast6.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_FAST_SYMC : Z := 0x1be48.
Definition Z_FAST_FINB : Z := 0x1bf04.
Definition Z_FAST_FINC : Z := 0x1bfc8.

Section FTAIL.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).




(* 1.4 (zl14-cmp): FLUSH_BLOCK(s, 1)'s finish test is `avail_out == 0 && (pending != 0 || wrap != 0)` for
   finish_started (2), else finish_done (3) (       ..       ; 1.3.1 computed `avail_out == 0 ? 2 : 3` branch-free).
   Under wrap <> 0 the two agree, so the statement keeps the code and takes wrap <> 0 as a premise (as slow_fin). *)
(* mmap-port fb14 (the zlib 1.4 FLUSH_BLOCK model;             's rle_finB14G walk): the statement now gives the 1.4
   code as it is, with no wrap premise: finish_started (2) iff avail_out == 0 && (pending != 0 || wrap != 0), else
   finish_done (3); pending and wrap are decided over their bnez words. *)

End FTAIL.
