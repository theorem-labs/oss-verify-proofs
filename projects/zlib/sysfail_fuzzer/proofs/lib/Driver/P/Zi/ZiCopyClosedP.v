(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiCopyP ZiCopyL2P. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmt2DP.                              
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

 
Lemma ranges_lt_ok : forall s, ZiRepP.isk_ranges s -> ZiCopyP.cp_ok (is_lencode s) /\ ZiCopyP.cp_ok (is_distcode s).
Proof.
  intros s RG.
  destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RLC & RDC & _).
  unfold ZiCopyP.cp_ok, ZiCopyP.ENOUGH, ENOUGH_LENS, ENOUGH_DISTS.
  split; [destruct (is_lencode s)| destruct (is_distcode s)]; cbn in *; lia || exact I.
Qed.

 
Definition zi_copy_P_closed : forall rc : runConstT, @ZiStmt2DP.inflateCopy_stmtP rc ZiRepP.srep_inf :=
  fun rc => @ZiCopyL2P.zi_copy_P_ok rc RF_malloc_spec.rmalloc_spec RF_free_spec.rfree_spec_proof ranges_lt_ok.
