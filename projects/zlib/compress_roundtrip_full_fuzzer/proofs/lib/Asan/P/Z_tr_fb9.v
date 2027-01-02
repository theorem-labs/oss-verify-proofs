(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 0e0cb67246c8840bb31756e01ac2daf8 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_tr_kit Core.P.Z_tr_rod Asan.P.Z_tr_emit Core.P.Z_tr_fbpure
  Asan.P.Z_tr_fb1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.RefFlushBlk13.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).


Lemma tfb_X0_strm : forall s, 0 < ds_level s -> cs_data_type (ds_strm s) = Z_UNKNOWN ->
  ds_strm (tfb_X0 s) = cset_data_type (ds_strm s) (detect_data_type s).
Proof.
  intros s Hl Hd. unfold tfb_X0. rewrite (proj2 (Z.ltb_lt _ _) Hl), Hd. reflexivity.
Qed.




