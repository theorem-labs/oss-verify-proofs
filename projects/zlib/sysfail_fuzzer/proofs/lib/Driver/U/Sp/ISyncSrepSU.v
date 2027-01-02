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

Section ISyncSrepU.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.

   
  Definition SREP_INF_CUR_stmt : Prop :=
    forall m L HA pv z st, srep_inf m L HA pv z st ->
      exists no ao : word, rw_cells psegsUS m (pv + AddrUS.o_z_stream__next_out) [C8 no]
                           /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__avail_out) [C4 ao].
  Definition SREP_INF_TIN_stmt : Prop :=
    forall m L HA pv z st, srep_inf m L HA pv z st ->
      rw_cells psegsUS m (pv + AddrUS.o_z_stream__total_in) [C8 (Z_to_bv 64 (zs_total_in z))] /\ 0 <= zs_total_in z < 2^64.
End ISyncSrepU.

 
Theorem srep_inf_cur_SU : SREP_INF_CUR_stmt ZiRepU.srep_inf.
Proof.
  intros m L HA pv z st (st' & _ & S & W & h & ZS & _). unfold zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & _).
  exists no, ao. exact (conj D3 D4).
Qed.

Theorem srep_inf_tin_SU : SREP_INF_TIN_stmt ZiRepU.srep_inf.
Proof.
  intros m L HA pv z st (st' & _ & S & W & h & ZS & _). unfold zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & C5 & _ & _ & _ & _ & _ & R & _). exact (conj C5 R).
Qed.
