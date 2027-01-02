(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzStrKeptRo.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.

   
  Definition gz_str_kept_ro (LBs : list block) (sp tp : word) (a n : Z) : Prop :=
    forall x, a <= x < a + n ->
      (rclientS LBs (bv_unsigned sp) x /\ ~ GzCallP.gz_xsys SYS_B sched_fp tp x)
      \/ Mem.ro_addr psegsS (Z_to_bv 64 x) = true.

   
  Lemma gz_str_kept_ro_of_kept : forall LBs sp tp a n,
    GzCallP.gz_str_kept SYS_B sched_fp rclientS LBs sp tp a n -> gz_str_kept_ro LBs sp tp a n.
  Proof. intros LBs sp tp a n H x Hx. left. exact (H x Hx). Qed.

   
  Lemma ro_mrd_rom : forall (m : mem) x, Mem.mem_inv psegsS m -> Mem.ro_addr psegsS x = true ->
    Mem.mrd psegsS m x = seg_rom psegsS x.
  Proof.
    intros m x Hm Hro. unfold Mem.mrd. destruct (m x) as [b|] eqn:E; [| reflexivity].
    pose proof (Hm _ _ E) as Hf. rewrite Hro in Hf. discriminate Hf.
  Qed.

  

  Lemma ro_byte_survives : forall (m m' : mem) x, Mem.mem_inv psegsS m -> Mem.mem_inv psegsS m' ->
    Mem.ro_addr psegsS x = true -> Mem.mrd psegsS m' x = Mem.mrd psegsS m x.
  Proof. intros m m' x Hm Hm' Hro. rewrite (ro_mrd_rom m' x Hm' Hro), (ro_mrd_rom m x Hm Hro). reflexivity. Qed.

   
  Lemma ro_byte_store : forall (m : mem) a bs x, Mem.mem_inv psegsS m -> store_ok psegsS m a (length bs) = true ->
    Mem.ro_addr psegsS x = true -> Mem.mrd psegsS (write_to_mem m a bs) x = Mem.mrd psegsS m x.
  Proof.
    intros m a bs x Hm Hok Hro.
    exact (ro_byte_survives m (write_to_mem m a bs) x Hm (Mem.mem_inv_store psegsS m a bs Hm Hok) Hro).
  Qed.

  

  Lemma gz_str_kept_ro_bytes : GzCallP.GZ_RPRES_CLIENT psegsS rpresS rclientS ->
    forall LBs sp tp a n (X : Z -> Prop) (m m' : mem) bs,
      gz_str_kept_ro LBs sp tp a n -> Z.of_nat (length bs) = n ->
      (forall x, a <= x < a + n -> ~ X x) ->
      rpresS LBs (bv_unsigned sp) (fun x => X x \/ GzCallP.gz_xsys SYS_B sched_fp tp x) m m' ->
      Mem.mem_inv psegsS m -> Mem.mem_inv psegsS m' ->
      Mem.bytes_at psegsS m a bs -> Mem.bytes_at psegsS m' a bs.
  Proof.
    intros LAW LBs sp tp a n X m m' bs K LN NX PR M1 M2 (B0 & B1 & B).
    split; [exact B0|]. split; [exact B1|].
    intros i Hi. rewrite <- (B i Hi).
    assert (Hx : a <= a + Z.of_nat i < a + n) by lia.
    destruct (K _ Hx) as [[RC NG]|RO].
    - destruct (LAW _ _ _ _ _ (a + Z.of_nat i) PR ltac:(lia) RC ltac:(intros [Xa|Ga]; [exact (NX _ Hx Xa)| exact (NG Ga)])) as [E _].
      unfold Mem.mrd. rewrite E. reflexivity.
    - apply ro_byte_survives; [exact M1| exact M2|]. unfold Mem.wa. exact RO.
  Qed.
End GzStrKeptRo.
