(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Definition GZ_HINV_WANT_lawS (gz_rhinv gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop) : Prop :=
  forall (m m' : mem) (L : N -> option block) (p : Z) (g : GzStateS.gzst) (v : Z),
    GzStateS.gz_size g = 0 -> 8 <= v <= 65536 ->
    (forall x : word, ~ (p + 44 <= bv_unsigned x < p + 48) -> m' x = m x) ->
    (gz_rhinv m L p g -> gz_rhinv m' L p (GzStateS.gz_set_want v g))
    /\ (gz_whinv m L p g -> gz_whinv m' L p (GzStateS.gz_set_want v g)).

 
Lemma gz_rhinv_set_want : forall g v, GzReadM.gz_rhinv g -> 8 <= v <= 65536 -> GzReadM.gz_rhinv (gz_set_want v g).
Proof.
  intros g v H Hv. revert H. destruct g. unfold GzReadM.gz_rhinv. cbn. intros H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
   
  repeat match goal with |- _ /\ _ => split end; try assumption; lia.
Qed.



Lemma gz_wokw_set_want : forall g v, GzWriteRun.gz_wokw g -> gz_size g = 0 -> 8 <= v <= 65536 ->
  GzWriteRun.gz_wokw (gz_set_want v g).
Proof.
  intros g v H Hs Hv. revert H Hs. destruct g. unfold GzWriteRun.gz_wokw, GzWriteRun.gz_wokx, GzWrite_m.gz_wok. cbn.
  intros H Hs.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end; try assumption; try lia.
   
  all: intros Hne; exfalso; exact (Hne Hs).
Qed.

 
Lemma GZ_HINV_WANT_inst :
  GZ_HINV_WANT_lawS (fun _ _ _ g => GzReadM.gz_rhinv g) (GzCallP.gz_whinv psegsS).
Proof.
  intros m m' L p g v Hs Hv _. split.
  - intros H. exact (gz_rhinv_set_want g v H Hv).
  - unfold GzCallP.gz_whinv. intros [Hw _]. split.
    + exact (gz_wokw_set_want g v Hw Hs Hv).
    + intros Hne. exfalso. apply Hne. destruct g. cbn in *. exact Hs.
Qed.
