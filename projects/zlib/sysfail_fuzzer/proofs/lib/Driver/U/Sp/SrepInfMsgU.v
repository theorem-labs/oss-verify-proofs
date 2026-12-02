(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section SrepInfMsgU.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.

   
  Definition SREP_INF_MSG_U_stmt : Prop :=
    forall m L HA pv z st, srep_inf m L HA pv z st ->
      exists ma, ZRepU.zmsgU (zs_msg z) = Some ma /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 ma)].
End SrepInfMsgU.

 
Theorem srep_inf_msg_U : SREP_INF_MSG_U_stmt ZiRepU.srep_inf.
Proof.
  intros m L HA pv z st (st' & _ & S & W & h & ZS & _). unfold zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & MSG & _). exact MSG.
Qed.
