(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP AddrPS RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzRpresFresh.
  Context {rc : runConstT}.
   
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.

   
  Definition GZ_RPRES_RESTRICT : Prop :=
    forall (LB : list block) (sp : Z) (X X' : Z -> Prop) (m m' : mem),
      rpresS LB sp X m m' -> (forall a, X a -> rclientS LB sp a -> X' a) -> rpresS LB sp X' m m'.

   
  Definition GZ_RCLIENT_FRESH : Prop :=
    forall (st : PState) (LB LB' : list block) (m : mem) (sp a : Z),
      RHEAP st LB' m -> GzCallP.gz_in_blks LB' a -> ~ GzCallP.gz_in_blks LB a -> a < sp -> ~ rclientS LB sp a.
End GzRpresFresh.

 
Section GzRpresFreshP.
  Context {rc : runConstT}.

  Lemma gz_rpres_restrictP : GZ_RPRES_RESTRICT PSpPres.rpres RMalloc_iface.rclient_addr.
  Proof using.
    intros LB sp X X' m m' H HX a Ha Hc HnX'. apply H; [exact Ha| exact Hc|].
    intros Hx. exact (HnX' (HX a Hx Hc)).
  Qed.

  Lemma gz_rclient_freshP : GZ_RCLIENT_FRESH RMalloc_iface.RHEAP RMalloc_iface.rclient_addr.
  Proof using.
    intros st LB LB' m sp a HR (k & Ik & Hk) HnB Hsp [Hc|[((H1 & H2) & _)|(b & Hb & Hr)]].
    - lia.
    - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ k HR Ik) as RG. unfold RMalloc_iface.rblock_range in RG.
      destruct RG as (_ & _ & _ & _ & [RG|RG]); lia.
    - apply HnB. exists b. split; [exact Hb| exact Hr].
  Qed.
End GzRpresFreshP.
