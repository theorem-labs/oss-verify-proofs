(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.




 
Definition airk_state0 (m : mem) (pv S mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z) : Prop :=
  rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode); C4 (Z_to_bv 64 last); C4 (Z_to_bv 64 wrap)]
  /\ rw_cells psegs m (S + 24) [C4 (Z_to_bv 64 hd); C4 (Z_to_bv 64 fl); C4 (Z_to_bv 64 dm)]
  /\ rw_cells psegs m (S + 48) [C8 (Z_to_bv 64 tot); C8 (Z_to_bv 64 head)]
  /\ rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 hold); C4 (Z_to_bv 64 bits)]
  /\ rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)]
  /\ rw_cells psegs m (S + 160) [C8 (Z_to_bv 64 nx)]
  /\ rw_cells psegs m (S + 7160) [C4 (Z_to_bv 64 sane); C4 (Z_to_bv 64 back)].
Definition airk_state1 (m : mem) (pv S wrap : Z) : Prop :=
  airk_state0 m pv S 16180 0 wrap 0 (-1) 32768 0 0 0 0 (S + 1384) (S + 1384) (S + 1384) 1 (-1).
