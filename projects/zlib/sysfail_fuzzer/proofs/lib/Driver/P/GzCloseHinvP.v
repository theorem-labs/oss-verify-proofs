(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzWriteRun GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg GzStateP GzCallP GzRepsC.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Definition GZ_HINV_CLOSEOK_at (segs : list Segment)
    (gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop)
    (gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop)
    (gz_rhinv gz_whinv : mem -> (N -> option block) -> Z -> gzst -> Prop) : Prop :=
  forall m L p g,
    GzStateP.gz_handle_inv segs gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    List.NoDup (gz_blks g) ->
    GzCloseRunS.gzclose_ok g.

 
Definition GZ_HINV_CLOSEOK
    (gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop)
    (gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop)
    (gz_rhinv gz_whinv : mem -> (N -> option block) -> Z -> gzst -> Prop) : Prop :=
  GZ_HINV_CLOSEOK_at DPSImg.psegsS gz_defrep gz_infrep gz_rhinv gz_whinv.

 
Lemma gz_hinv_closeok_of : forall segs gz_defrep gz_infrep
    (gz_rhinv gz_whinv : mem -> (N -> option block) -> Z -> gzst -> Prop),
  (forall m L p g, gz_rhinv m L p g -> GzReadM.gz_rhinv g) ->
  (forall m L p g, gz_whinv m L p g -> GzWriteRun.gz_wokw g) ->
  GZ_HINV_CLOSEOK_at segs gz_defrep gz_infrep gz_rhinv gz_whinv.
Proof.
  intros segs gd gi rh wh RH WH m L p g (R & HR & HW) ND.
  destruct R as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                 & _ & _ & _ & _ & _ & _ & _ & (_ & _ & MSG & _ & _) & BUF & MODE & _).
  unfold GzCloseRunS.gzclose_ok. split; [exact ND|]. split; [|split].
  - destruct MODE as [E|E].
    + left. split; [exact E| exact (RH _ _ _ _ (HR E))].
    + right. split; [exact E| exact (WH _ _ _ _ (proj2 (HW E)))].
  - intros Z0. apply BUF. unfold GzStateP.gz_bufs. rewrite Z0. reflexivity.
  - intros EM. unfold GzStateP.msg_ok in MSG. destruct (gz_msg g) as [|b s]; [reflexivity|].
    destruct MSG as (NE & _). exfalso. apply NE. rewrite EM. reflexivity.
Qed.

 
Lemma GZ_HINV_CLOSEOK_C :
  GZ_HINV_CLOSEOK GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC.
Proof.
  unfold GZ_HINV_CLOSEOK. apply gz_hinv_closeok_of.
  - intros m L p g H. exact (proj1 H).    
  - intros m L p g H. destruct H as [H _]. exact H.
Qed.

Print Assumptions GZ_HINV_CLOSEOK_C.
