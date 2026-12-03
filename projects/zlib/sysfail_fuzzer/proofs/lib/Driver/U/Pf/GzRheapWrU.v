(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps MallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocFacts_B MallocFacts_inv MallocFacts_inv3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section RheapWrU.
Context {rc : runConstT}.
 
Lemma gz_rheap_wrU : forall (s : PState) (LB : list block) (m : word -> option byte) (a : Z),
  RHEAP s LB m -> GzCallP.gz_in_blks LB a -> wview psegsUS m (wa a) <> None.
Proof.
  intros s LB m a (st & LB0 & HP & STR & MR & (BLK & AR)) (k & HK & LO & HI).
  assert (IN0 : In k LB0) by (eapply Permutation.Permutation_in; [apply Permutation.Permutation_sym; exact HP| exact HK]).
  destruct (MallocFacts_inv.areach_inv _ st LB0 AR) as (L & LS & BL & INV & _ & _ & _ & CR).
  pose proof (MallocFacts_inv3.LB_blk_clear _ st L BL LS INV LB0 CR) as BCL.
  pose proof (MallocFacts_B.bc_region _ _ _ (proj1 (List.Forall_forall _ _) BCL k IN0)) as (r & Hr & Kr & RLO & RHI & A16 & UNK).
  pose proof MR as (_ & _ & _ & _ & _ & SH).
  destruct (SH _ _ Hr Kr) as [(W0 & W1 & WV) _].
  assert (Hi' : 0 <= a - r_base r < round_up_pg (r_len r)) by lia.
  pose proof (WV _ Hi') as Hw.
  replace (r_base r + (a - r_base r)) with a in Hw by lia.
  exact Hw.
Qed.
End RheapWrU.
