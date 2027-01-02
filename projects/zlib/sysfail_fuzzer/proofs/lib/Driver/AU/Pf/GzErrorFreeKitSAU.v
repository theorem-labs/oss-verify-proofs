(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzFreeListSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorNullKitSAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DSA := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation gzerr_nullA := GzErrorNullKitSAU.gzerr_nullA.

 
Lemma gzerr_freedA : forall g b, gz_msg_freed g = Some b ->
  (exists s, gz_msg g = GzMsg b s) /\ gz_err g <> Z_MEM_ERROR.
Proof.
  intros g b HF. unfold gz_msg_freed in HF.
  destruct (gz_msg g) as [|b0 s]; [discriminate HF|].
  destruct (Z.eqb_spec (gz_err g) Z_MEM_ERROR); [discriminate HF|].
  injection HF as EB. subst b0. split; [exists s; reflexivity| assumption].
Qed.

 
Lemma gzerr_free_runA : forall garb g err msg (d : DSA) b, gz_msg_freed g = Some b ->
  (msg = None \/ err = Z_MEM_ERROR) ->
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg (ZHooksS.gs0 d)
  = Prog.MRet (gzerr_nullA g err,
               ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
                 (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b]).
Proof.
  intros garb g err msg d b HF Hc. rewrite <- (GzErrorNullKitSAU.gzerr_null_valueA g err msg Hc).
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h. rewrite HF.
  destruct Hc as [-> | ->]; [reflexivity|].
  destruct msg as [s|]; reflexivity.
Qed.

 
Lemma gzerr_free_blks_msgA : forall g err b s, gz_msg g = GzMsg b s ->
  gz_blks g = ([gz_self g; gz_path_blk g] ++ match gz_in g with Some (b0, _) => [b0] | None => [] end
                 ++ match gz_out g with Some (b0, _) => [b0] | None => [] end) ++ b :: gz_strm_blks (gz_strm g)
  /\ gz_blks (gzerr_nullA g err)
     = ([gz_self g; gz_path_blk g] ++ match gz_in g with Some (b0, _) => [b0] | None => [] end
          ++ match gz_out g with Some (b0, _) => [b0] | None => [] end) ++ gz_strm_blks (gz_strm g).
Proof.
  intros g err b s Em. unfold gz_blks, GzErrorNullKitSAU.gzerr_nullA, gz_set_errmsg.
  cbn; destruct (gz_in g) as [[bi si]|]; destruct (gz_out g) as [[bo so]|]; rewrite ?Em; cbn; split; reflexivity.
Qed.

Lemma gzerr_free_keptA : forall g err b s b0, gz_msg g = GzMsg b s -> stdpp.base.NoDup (gz_blks g) ->
  In b0 (gz_blks (gzerr_nullA g err)) -> b0 <> b /\ In b0 (gz_blks g).
Proof.
  intros g err b s b0 Em ND Hin. destruct (gzerr_free_blks_msgA g err b s Em) as (E1 & E2).
  rewrite E1 in ND |- *. rewrite E2 in Hin.
  split; [exact (GzFreeListSAU.NoDup_mid_neS _ _ _ b b0 ND Hin)|].
  apply in_app_or in Hin. apply in_or_app. destruct Hin as [H|H]; [left; exact H| right; right; exact H].
Qed.

Lemma gzerr_free_nodupA : forall g err b s, gz_msg g = GzMsg b s -> stdpp.base.NoDup (gz_blks g) ->
  stdpp.base.NoDup (gz_blks (gzerr_nullA g err)).
Proof.
  intros g err b s Em ND. destruct (gzerr_free_blks_msgA g err b s Em) as (E1 & E2).
  rewrite E2. rewrite E1 in ND. exact (GzFreeListSAU.NoDup_mid_dropS _ _ _ _ ND).
Qed.

Section FreeRestA.
  Variable gz_defrep : (word -> option byte) -> (N -> option (AsanCtrl.aptr * Z * Z)) -> Z -> ZIface.zstrm
                       -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option (AsanCtrl.aptr * Z * Z)) -> Z -> ZIface.zstrm
                       -> InflateState.inflate_state -> Prop.
   
  Lemma gzerr_free_restA : forall m L p g err pa ma ia oa,
    GzLeafStateAU.gzrestA gz_defrep gz_infrep m L p g pa ma ia oa ->
    GzLeafStateAU.gzrestA gz_defrep gz_infrep m L p (gzerr_nullA g err) pa 0 ia oa.
  Proof.
    intros m L p g err pa ma ia oa (H1 & H2 & H2s & H3 & H4 & H5).
    unfold GzErrorNullKitSAU.gzerr_nullA, gz_set_errmsg.
    split; [exact H1|]. split; [exact H2|]. split; [exact H2s|]. split; [unfold GzLeafStateAU.msg_okA; exact eq_refl|].
    split; [exact H4| exact H5].
  Qed.
End FreeRestA.
