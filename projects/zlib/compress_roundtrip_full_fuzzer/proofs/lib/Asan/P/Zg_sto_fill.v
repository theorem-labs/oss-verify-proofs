(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 6f2057c30b1938762b2faddffb6b57a0 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit
  Core.P.Z_dview Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_defl_iface Core.P.Z_slow_kit
  Core.P.Z_tr_kit Asan.P.Z_fw_slide Core.P.Zg_defl_iface ubsan_halts.P.Zg_sto_model Asan.P.Zg_sto_ole
  Asan.P.Zg_sto_kit Asan.P.Zg_sto_used.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflStored1 ubsan_halts.Z.RefDeflStored2
  ubsan_halts.Z.RefDeflStored4 ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7
  ubsan_halts.Z.RefDeflStored8 ubsan_halts.Z.RefDeflStored9 ubsan_halts.Z.RefDeflSafeS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_RD2 : Z := 0x1ad4c.

Lemma or4_eq : forall flush, 0 <= flush <= 5 -> (Z.lor flush 4 = 4 <-> (flush = Z_NO_FLUSH \/ flush = Z_FINISH)).
Proof.
  intros flush H. unfold Z_NO_FLUSH, Z_FINISH.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; (split; [intros E; cbv in E; first [lia | discriminate E] | intros [E|E]; try lia; reflexivity]).
Qed.

Lemma lor4_range : forall flush, 0 <= flush <= 5 -> 0 <= Z.lor flush 4 < 8.
Proof.
  intros flush H. assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; cbv; split; try (intros E; discriminate E); reflexivity.
Qed.

Lemma win_set_block_start : forall s v, ds_window (set_block_start s v) = ds_window s. Proof. reflexivity. Qed.

Section FILL.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis HFL : 0 <= flush <= 5.




Variables (Q : machine_state -> Prop) (X2 : deflate_state).
Let have := ds_window_size X2 - ds_strstart X2.
Hypothesis HV2 : so_inv X2.
Hypothesis WS : ds_w_size X2 = 32768.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X2) < 2^31.

End FILL.
