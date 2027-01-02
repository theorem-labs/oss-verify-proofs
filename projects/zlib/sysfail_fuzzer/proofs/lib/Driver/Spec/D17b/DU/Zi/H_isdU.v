(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require Import H_updwinU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition ISD_DICT : Z := 16190.     

Definition ISD_MEM : Z := 16210.      

Definition isd_cells (strm mode last wrap rqw havedict flags dmax : Z) (ipad : list byte) (check : Z) : list cell :=
  [C8 (Z_to_bv 64 strm); C4 (Z_to_bv 64 mode); C4 (Z_to_bv 64 last); C4 (Z_to_bv 64 wrap); C4 (Z_to_bv 64 rqw);
   C4 (Z_to_bv 64 havedict); C4 (Z_to_bv 64 flags); C4 (Z_to_bv 64 dmax); CB 4 ipad; C8 (Z_to_bv 64 check)].
