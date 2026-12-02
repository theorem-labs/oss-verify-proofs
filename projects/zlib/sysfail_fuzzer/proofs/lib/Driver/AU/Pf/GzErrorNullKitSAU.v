(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DSA := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

 
Definition gzerr_nullA (g : gzst) (err : Z) : gzst := gz_set_errmsg err GzNoMsg g.

 
Lemma gzerr_null_valueA : forall g err msg, (msg = None \/ err = Z_MEM_ERROR) ->
  gz_error_m g err msg None = gzerr_nullA g err.
Proof.
  intros g err msg [-> | ->]; [reflexivity|]. unfold gz_error_m, gzerr_nullA.
  destruct msg as [s|]; [rewrite Z.eqb_refl|]; reflexivity.
Qed.

 
Lemma gzerr_null_runA : forall garb g err msg (d : DSA), gz_msg g = GzNoMsg ->
  (msg = None \/ err = Z_MEM_ERROR) ->
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg (ZHooksS.gs0 d) = Prog.MRet (gzerr_nullA g err, ZHooksS.gs0 d).
Proof.
  intros garb g err msg d Em Hc. rewrite <- (gzerr_null_valueA g err msg Hc).
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h, gz_msg_freed. rewrite Em. cbv iota. rewrite ZIface.sbind_ret_l.
  destruct Hc as [-> | ->]; [reflexivity|].
  destruct msg as [s|]; [rewrite Z.eqb_refl|]; reflexivity.
Qed.

 
Lemma gzerr_null_sameA : forall g err, GzStateRebuildP.gz_same_blocks g (gzerr_nullA g err).
Proof.
  intros g err. unfold GzStateRebuildP.gz_same_blocks, gzerr_nullA, gz_set_errmsg.
  cbn; repeat split; right; reflexivity.
Qed.

Lemma gzerr_null_modeA : forall g err, gz_mode (gzerr_nullA g err) = gz_mode g.
Proof. reflexivity. Qed.

Lemma gzerr_null_blksA : forall g err, gz_msg g = GzNoMsg -> gz_blks (gzerr_nullA g err) = gz_blks g.
Proof. intros g err Em. unfold gz_blks, gzerr_nullA, gz_set_errmsg. cbn. rewrite ?Em. reflexivity. Qed.

Lemma gzerr_null_rangesA : forall g err, gz_ranges g -> gz_s32 err -> gz_ranges (gzerr_nullA g err).
Proof.
  intros g err H He. unfold gzerr_nullA, gz_set_errmsg.
  unfold gz_ranges, gz_bytes_ok, gz_posbound in *.
  cbn [gz_set_msg gz_set_err gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again
       gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out gz_next_in
       gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk].
  unfold gz_u32, gz_s32, gz_s64 in *. intuition lia.
Qed.

Lemma gzerr_null_heapA : forall (L : N -> option (AsanCtrl.aptr * Z * Z)) g err LB,
  gz_msg g = GzNoMsg -> GzStateBlkA.gz_in_heapA L g LB -> GzStateBlkA.gz_in_heapA L (gzerr_nullA g err) LB.
Proof.
  intros L g err LB Em H. unfold GzStateBlkA.gz_in_heapA in *. rewrite (gzerr_null_blksA g err Em). exact H.
Qed.

Section NullRestA.
  Variable gz_defrep : (word -> option byte) -> (N -> option (AsanCtrl.aptr * Z * Z)) -> Z -> ZIface.zstrm
                       -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option (AsanCtrl.aptr * Z * Z)) -> Z -> ZIface.zstrm
                       -> InflateState.inflate_state -> Prop.
   
  Lemma gzerr_null_restA : forall m L p g err pa ma ia oa,
    gz_msg g = GzNoMsg ->
    GzLeafStateAU.gzrestA gz_defrep gz_infrep m L p g pa ma ia oa ->
    GzLeafStateAU.gzrestA gz_defrep gz_infrep m L p (gzerr_nullA g err) pa 0 ia oa.
  Proof.
    intros m L p g err pa ma ia oa Em (H1 & H2 & H2s & H3 & H4 & H5).
    unfold gzerr_nullA, gz_set_errmsg.
    split; [exact H1|]. split; [exact H2|]. split; [exact H2s|]. split; [unfold GzLeafStateAU.msg_okA; exact eq_refl|].
    split; [exact H4| exact H5].
  Qed.
End NullRestA.
