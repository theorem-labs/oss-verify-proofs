(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg GzRepsC GzRepsCFrame GzCallP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Definition gz_emep_w (p a : Z) : Prop := p + 88 <= a < p + 96 \/ p + 120 <= a < p + 136.

 
Definition gz_emep (e : Z) (msg : gzmsg) (eo pa : Z) (g : gzst) : gzst :=
  gz_set_errmsg e msg (gz_set_past pa (gz_set_eof eo g)).

Section HinvMsg.
  Variable psegsS : list Segment.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> gzst -> Prop.

   
  Definition GZ_HINV_ERRMSG : Prop :=
    forall (m m' : mem) (L L' : N -> option block) (p : Z) (g : gzst) (e : Z) (msg : gzmsg) (eo pa : Z),
      gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
      In e [Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; Z_MEM_ERROR] ->
      (gz_mode g = GZ_READ -> (eo = 0 \/ eo = 1) /\ (pa = 0 \/ pa = 1)) -> (e = Z_MEM_ERROR -> msg = GzNoMsg) ->
      (gz_mode g = GZ_READ -> eo = 0 \/ eo = gz_eof g) ->
      (forall b, In b (gz_blks g) -> In b (gz_blks (gz_emep e msg eo pa g)) -> L' b = L b) ->
      (forall a, p <= a < p + 248 -> ~ gz_emep_w p a -> m' (wa a) = m (wa a)) ->
      (forall b k a, In b (gz_owned g) -> In b (gz_blks (gz_emep e msg eo pa g)) -> L b = Some k ->
         blk_addr k <= a < blk_addr k + blk_size k -> m' (wa a) = m (wa a)) ->
      gzrep psegsS gz_defrep gz_infrep m' L' p (gz_emep e msg eo pa g) ->
      gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m' L' p (gz_emep e msg eo pa g).
End HinvMsg.

 
Lemma gz_clearerr_emep : forall g,
  gz_set_errmsg Z_OK GzNoMsg (if gz_mode g =? GZ_READ then gz_set_past 0 (gz_set_eof 0 g) else g)
  = gz_emep Z_OK GzNoMsg (if gz_mode g =? GZ_READ then 0 else gz_eof g) (if gz_mode g =? GZ_READ then 0 else gz_past g) g.
Proof. intros g. unfold gz_emep. destruct (gz_mode g =? GZ_READ); destruct g; reflexivity. Qed.

 
 
 
Theorem gz_hinv_errmsgC :
  GZ_HINV_ERRMSG DPSImg.psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC.
Proof.
  unfold GZ_HINV_ERRMSG.
  intros m m' L L' p g e msg eo pa (Hrep & HRD & HWR) HE HEP HMM HEK HL HA HO Hrep'.
  split; [exact Hrep'|]. split.
  -  
    intros HR. unfold GzRepsC.gz_rhinvC in *.
    assert (HRg : gz_mode g = GZ_READ) by (destruct g; exact HR).
    destruct (HEP HRg) as [HEO HPA].
    destruct g. specialize (HRD HR).
    

    first
      [ destruct HRD as [HRD (W1 & W2 & W3 & W4 & W5 & W6)];
        destruct HRD as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19);
        refine (conj (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj C8 (conj C9 (conj HEO (conj HPA
                 (conj C12 (conj C13 (conj C14 (conj C15 (conj C16 (conj C17 (conj HE C19))))))))))))))))))
                 (conj W1 (conj W2 (conj W3 (conj W4 (conj W5 _))))));
        destruct (HEK HRg) as [Heo | Heo]; subst eo; [intros _ Hf; exfalso; apply Hf; reflexivity | exact W6]
      | destruct HRD as [HRD HWQ];
        destruct HRD as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19);
        exact (conj (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj C8 (conj C9 (conj HEO (conj HPA
                 (conj C12 (conj C13 (conj C14 (conj C15 (conj C16 (conj C17 (conj HE C19)))))))))))))))))) HWQ)
      | destruct HRD as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19);
        exact (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj C8 (conj C9 (conj HEO (conj HPA
                 (conj C12 (conj C13 (conj C14 (conj C15 (conj C16 (conj C17 (conj HE C19)))))))))))))))))) ].
  - 

    intros HW. unfold GzRepsC.gz_whinvC, GzCallP.gz_whinv in *.
    assert (HWg : gz_mode g = GZ_WRITE) by (destruct g; exact HW).
    destruct (HWR HWg) as (H0 & (WOK & (WX1 & WX2 & WX3)) & WB).
    split; [destruct g; exact H0|].
    split.
    + split; [destruct g; exact WOK|]. split; [exact HMM|]. split; [destruct g; exact WX2| destruct g; exact WX3].
    + intros HS.
      assert (HSg : gz_size g <> 0) by (destruct g; exact HS).
      destruct (WB HSg) as (b & s & k & Hin & Hk & Hc).
      assert (Hb : In b (gz_blks g)) by (unfold gz_blks; rewrite Hin; cbn [app]; right; right; left; reflexivity).
      assert (Hb' : In b (gz_blks (gz_emep e msg eo pa g))).
      { unfold gz_blks, gz_emep. destruct g; cbn in Hin |- *. rewrite Hin. cbn [app]. right; right; left; reflexivity. }
      exists b, s, k. split; [destruct g; exact Hin|]. split; [rewrite (HL b Hb Hb'); exact Hk|].
      replace (gz_next_in (gz_emep e msg eo pa g)) with (gz_next_in g) by (destruct g; reflexivity).
      apply (GzRepsCFrame.rw_cells_agree_pw m m' (p + 136) _ Hc).
      intros a Ha. cbn [cells_size csize c8] in Ha.
      apply HA; [| unfold gz_emep_w]; lia.
Qed.
