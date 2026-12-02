(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzWriteRun LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzHinvMsgP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg GzStateAU GzCallAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.

Section HinvMsgA.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.

   
  Definition GZ_HINV_ERRMSG_A : Prop :=
    forall (m m' : mem) (L L' : N -> option ablk3) (p : Z) (g : gzst) (e : Z) (msg : gzmsg) (eo pa : Z),
      GzStateAU.gz_handle_invA gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
      In e [Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; Z_MEM_ERROR] ->
      (gz_mode g = GZ_READ -> (eo = 0 \/ eo = 1) /\ (pa = 0 \/ pa = 1)) -> (e = Z_MEM_ERROR -> msg = GzNoMsg) ->
      (forall b, In b (gz_blks g) -> In b (gz_blks (GzHinvMsgP.gz_emep e msg eo pa g)) -> L' b = L b) ->
      (forall a, p <= a < p + 248 -> ~ GzHinvMsgP.gz_emep_w p a -> m' (wa a) = m (wa a)) ->
      (forall b k a, In b (GzStateBlkA.gz_ownedA g) -> In b (gz_blks (GzHinvMsgP.gz_emep e msg eo pa g)) -> L b = Some k ->
         LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> m' (wa a) = m (wa a)) ->
      GzStateAU.gzrepA gz_defrep gz_infrep m' L' p (GzHinvMsgP.gz_emep e msg eo pa g) ->
      GzStateAU.gz_handle_invA gz_defrep gz_infrep gz_rhinv gz_whinv m' L' p (GzHinvMsgP.gz_emep e msg eo pa g).

  

  Definition GZ_RHINV_EMEP_A : Prop :=
    forall (m m' : mem) (L L' : N -> option ablk3) (p : Z) (g : gzst) (e : Z) (msg : gzmsg) (eo pa : Z),
      gz_rhinv m L p g -> gz_mode g = GZ_READ ->
      In e [Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; Z_MEM_ERROR] ->
      (eo = 0 \/ eo = 1) -> (pa = 0 \/ pa = 1) -> (e = Z_MEM_ERROR -> msg = GzNoMsg) ->
      (forall b, In b (gz_blks g) -> In b (gz_blks (GzHinvMsgP.gz_emep e msg eo pa g)) -> L' b = L b) ->
      (forall a, p <= a < p + 248 -> ~ GzHinvMsgP.gz_emep_w p a -> m' (wa a) = m (wa a)) ->
      (forall b k a, In b (GzStateBlkA.gz_ownedA g) -> In b (gz_blks (GzHinvMsgP.gz_emep e msg eo pa g)) -> L b = Some k ->
         LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> m' (wa a) = m (wa a)) ->
      gz_rhinv m' L' p (GzHinvMsgP.gz_emep e msg eo pa g).
End HinvMsgA.

 
 
 
Lemma rw_cells_agree_pwA : forall (m m' : mem) A cs,
  rw_cells DAUSImg.psegsAUS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a)) ->
  rw_cells DAUSImg.psegsAUS m' A cs.
Proof.
  intros m m' A cs [[Hwf (H0 & H1 & Hb)] Hw] Ha. split; [split; [exact Hwf|]|].
  - rewrite cells_bytes_length in H1 by exact Hwf.
    split; [exact H0|]. split; [rewrite cells_bytes_length by exact Hwf; exact H1|].
    intros i Hi. rewrite <- (Hb i Hi). rewrite cells_bytes_length in Hi by exact Hwf.
    unfold mrd. rewrite (Ha (A + Z.of_nat i)) by lia. reflexivity.
  - destruct Hw as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
    intros i Hi. specialize (W2 i Hi). unfold wview in *. rewrite (Ha (A + i)) by lia. exact W2.
Qed.

 
 
 
Theorem gz_hinv_errmsgCA : forall gz_defrep gz_infrep gz_rhinv,
  GZ_RHINV_EMEP_A gz_rhinv ->
  GZ_HINV_ERRMSG_A gz_defrep gz_infrep gz_rhinv (GzCallAU.gz_whinvA DAUSImg.psegsAUS).
Proof.
  intros gz_defrep gz_infrep gz_rhinv RHE. unfold GZ_HINV_ERRMSG_A.
  intros m m' L L' p g e msg eo pa (Hrep & HRD & HWR) HE HEP HMM HL HA HO Hrep'.
  split; [exact Hrep'|]. split.
  -  
    intros HR.
    assert (HRg : gz_mode g = GZ_READ) by (destruct g; exact HR).
    destruct (HEP HRg) as [HEO HPA].
    exact (RHE m m' L L' p g e msg eo pa (HRD HRg) HRg HE HEO HPA HMM HL HA HO).
  -  
    intros HW. unfold GzCallAU.gz_whinvA in *.
    assert (HWg : gz_mode g = GZ_WRITE) by (destruct g; exact HW).
    destruct (HWR HWg) as (H0 & (WOK & (WX1 & WX2 & WX3)) & WB).
    split; [destruct g; exact H0|].
    split.
    + split; [destruct g; exact WOK|]. split; [exact HMM|]. split; [destruct g; exact WX2| destruct g; exact WX3].
    + intros HS.
      assert (HSg : gz_size g <> 0) by (destruct g; exact HS).
      destruct (WB HSg) as (b & s & k & Hin & Hk & Hc).
      assert (Hb : In b (gz_blks g)) by (unfold gz_blks; rewrite Hin; cbn [app]; right; right; left; reflexivity).
      assert (Hb' : In b (gz_blks (GzHinvMsgP.gz_emep e msg eo pa g))).
      { unfold gz_blks, GzHinvMsgP.gz_emep. destruct g; cbn in Hin |- *. rewrite Hin. cbn [app]. right; right; left; reflexivity. }
      exists b, s, k. split; [destruct g; exact Hin|]. split; [rewrite (HL b Hb Hb'); exact Hk|].
      replace (gz_next_in (GzHinvMsgP.gz_emep e msg eo pa g)) with (gz_next_in g) by (destruct g; reflexivity).
      apply (rw_cells_agree_pwA m m' (p + 136) _ Hc).
      intros a Ha. cbn [cells_size csize GzStateP.c8] in Ha.
      apply HA; [| unfold GzHinvMsgP.gz_emep_w]; lia.
Qed.

 
 
 
Lemma gz_rhinv_emep_pureA :
  GZ_RHINV_EMEP_A (fun (_ : mem) (_ : N -> option ablk3) (_ : Z) (g : gzst) => GzReadM.gz_rhinv g).
Proof.
  unfold GZ_RHINV_EMEP_A. cbv beta.
  intros m m' L L' p g e msg eo pa HRD HR HE HEO HPA HMM HL HA HO.
  destruct g.
  destruct HRD as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19).
  exact (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj C8 (conj C9 (conj HEO (conj HPA
           (conj C12 (conj C13 (conj C14 (conj C15 (conj C16 (conj C17 (conj HE C19)))))))))))))))))).
Qed.
