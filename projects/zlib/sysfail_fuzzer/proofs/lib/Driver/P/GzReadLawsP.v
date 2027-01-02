(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP.
Open Scope Z_scope.

Section GzReadLaws.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> (word -> option byte) -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> (word -> option byte) -> (word -> option byte) -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : (word -> option byte) -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.

  

  Definition GZ_PRELRO_BUF : Prop :=
    forall (st : PState) (LB : list block) (sp : Z) (X : Z -> Prop) (b len : Z) (m m' : word -> option byte),
      prelro0S m -> RHEAP st LB m -> (forall a, X a -> GzCallP.gz_in_blks LB a) ->
      rpresS LB sp (fun a => (X a \/ GzReadP.in_buf b len a)
                             \/ GzCallP.gz_xsys SYS_B sched_fp (Z_to_bv 64 RATPS) a) m m' ->
      (forall m1 m2 : word -> option byte, prelro0S m1 ->
         (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> m2 x = m1 x) -> prelro0S m2) ->
      prelro0S m'.

   
  Definition GZ_RPRES_SHRINK : Prop :=
    forall (LB : list block) (sp : Z) (X Y : Z -> Prop) (m m' : word -> option byte),
      rpresS LB sp (fun a => X a \/ Y a) m m' -> (forall a, Y a -> X a \/ ~ rclientS LB sp a) -> rpresS LB sp X m m'.

   
  Definition GZ_ERRNO_POS : Prop := 164 < bv_unsigned (Z_to_bv 64 RATPS).
End GzReadLaws.
