(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 613a322056abb4fabe22c2207b23642d *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_defl_iface Core.P.Z_slow_kit ubsan_halts.P.Z_defl_model
  Core.P.Z_defl_kit Core.P.Z_defl_path Core.P.Z_defl_entry Core.P.Z_defl_arms Core.P.Z_defl_pend Core.P.Z_defl_hdr
  Core.P.Z_defl_blocks Core.P.Z_defl_fin Core.P.Z_adler32 Core.P.Zg_adler32_iface Core.P.Zg_defl_iface
  Core.P.Zg_defl_path Core.P.Zg_defl_entry Core.P.Zg_defl_pend Core.P.Zg_defl_hdr Core.P.Zg_defl_blocks
  Core.P.Zg_defl_fin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflSlow6
  ubsan_halts.Z.RefDeflSafeS ubsan_halts.Z.DeflateSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ASMG.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis HFL : flush = 0 \/ flush = 4 \/ flush = 5.


Variables (R : deflate_state * Z) (Q : machine_state -> Prop).
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

End ASMG.

Section DEFLG.

End DEFLG.
