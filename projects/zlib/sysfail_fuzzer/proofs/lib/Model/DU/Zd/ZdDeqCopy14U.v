(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateInvHash DeflateDeq
  DeflateDeqLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflPend DeflInitLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeqU ZdHzNewU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHzBridgeU.
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
Local Open Scope Z_scope.

 
 

Lemma blit0_cell : forall (J src : arr) n i lo hi,
  lo <= arr_get J i < hi -> lo <= arr_get src i < hi -> lo <= arr_get (arr_blit J 0 src 0 n) i < hi.
Proof.
  intros J src n i lo hi HJ HS. rewrite arr_get_blit.
  destruct ((0 <=? i) && (i <? 0 + Z.max 0 n) && arr_inb J i); [| exact HJ].
  replace (0 + (i - 0)) with i by lia. exact HS.
Qed.

Lemma blk_bytes_cell : forall g n i, 0 <= arr_get (blk_bytes g n) i < 256.
Proof. intros g n i. unfold blk_bytes. rewrite arr_get_init. apply DeflInitLib.init_u8_range. Qed.

Lemma blk_ush_cell : forall g n i, 0 <= arr_get (blk_ush g n) i < 65536.
Proof. intros g n i. unfold blk_ush. rewrite arr_get_init. apply DeflInitLib.init_u16_range. Qed.

 
Lemma dcells_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  dcells s -> dcells (DeflPend.dcpy14 s b0 bw bp bh bb gw gp gb).
Proof.
  intros s b0 bw bp bh bb gw gp gb (DW & DP & DH). unfold dcells. DeflPend.dcpy14_cbn.
  split; [| split].
  - intros i Hi. apply blit0_cell; [apply blk_bytes_cell | exact (DW i Hi)].
  - intros i Hi. apply blit0_cell; [apply blk_ush_cell | exact (DP i Hi)].
  - exact DH.
Qed.

 
 

 
Definition DEQr (s1 s2 : deflate_state) : Prop :=
  (ds_pending s1 = 0 -> ds_pending_out s1 = 0)
  /\ ds_block_start s1 <= ds_strstart s1 /\ 0 <= ds_lookahead s1
  /\ dcells s1 /\ ds_strstart s1 <= ds_high_water s1 /\ deq_gze s1 s2.

 
Lemma DEQr_of_DEQs : forall s1 s2, DEQs s1 s2 -> DEQr s1 s2.
Proof. intros s1 s2 (_ & _ & R). exact R. Qed.

Lemma deqr_dcpy14 : forall s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb',
  DEQr s1 s2 ->
  DEQr (DeflPend.dcpy14 s1 b0 bw bp bh bb gw gp gb) (DeflPend.dcpy14 s2 b0 bw bp bh bb gw' gp' gb').
Proof.
  intros s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb' (PZ & BS & LA & DC & SH & GZ).
  pose proof (dcells_dcpy14 s1 b0 bw bp bh bb gw gp gb DC) as DC'.
  unfold deq_gze in GZ. unfold DEQr, deq_gze.
   
  split; [| split; [| split; [| split; [exact DC' | split]]]]; DeflPend.dcpy14_cbn; assumption.
Qed.

 
Theorem deq7_dcpy14 : forall s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb',
  DREL s1 s2 -> DeflPend.PH s1 -> DEQr s1 s2 ->
  0 < ds_w_size s1 -> 0 <= ds_strstart s1 - ds_insert s1 < 2 ^ 32 -> 0 <= ds_high_water s1 <= 2 * ds_w_size s1 ->
  0 <= ds_pending_out s1 -> ds_pending_out s1 + ds_pending s1 <= 4 * ds_lit_bufsize s1 ->
  0 <= ds_lit_bufsize s1 -> ds_lit_bufsize s1 + ds_sym_next s1 <= 4 * ds_lit_bufsize s1 ->
  DREL (DeflPend.dcpy14 s1 b0 bw bp bh bb gw gp gb) (DeflPend.dcpy14 s2 b0 bw bp bh bb gw' gp' gb')
  /\ DEQr (DeflPend.dcpy14 s1 b0 bw bp bh bb gw gp gb) (DeflPend.dcpy14 s2 b0 bw bp bh bb gw' gp' gb').
Proof.
  intros s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb' DR P RR W R HW PO PP LB SY. split.
  - exact (DeflPend.DREL_dcpy14 s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb' DR P W R HW PO PP LB SY).
  - exact (deqr_dcpy14 s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb' RR).
Qed.

 
 

 
Theorem deqs_flip_dcpy14 : forall s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb',
  DREL s1 s2 /\ HZ14 s1 s2 /\ DEQr s1 s2 -> DeflPend.PH s1 ->
  0 < ds_w_size s1 -> 0 <= ds_strstart s1 - ds_insert s1 < 2 ^ 32 -> 0 <= ds_high_water s1 <= 2 * ds_w_size s1 ->
  0 <= ds_pending_out s1 -> ds_pending_out s1 + ds_pending s1 <= 4 * ds_lit_bufsize s1 ->
  0 <= ds_lit_bufsize s1 -> ds_lit_bufsize s1 + ds_sym_next s1 <= 4 * ds_lit_bufsize s1 ->
  DREL (DeflPend.dcpy14 s1 b0 bw bp bh bb gw gp gb) (DeflPend.dcpy14 s2 b0 bw bp bh bb gw' gp' gb')
  /\ HZ14 (DeflPend.dcpy14 s1 b0 bw bp bh bb gw gp gb) (DeflPend.dcpy14 s2 b0 bw bp bh bb gw' gp' gb')
  /\ DEQr (DeflPend.dcpy14 s1 b0 bw bp bh bb gw gp gb) (DeflPend.dcpy14 s2 b0 bw bp bh bb gw' gp' gb').
Proof.
  intros s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb' (DR & HZ0 & RR) P W R HW PO PP LB SY.
  split; [exact (DeflPend.DREL_dcpy14 s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb' DR P W R HW PO PP LB SY)|].
  split.
  - exact (ZdHzBridgeU.HZ14_dcpy14 s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb' HZ0 (proj1 DR) W R).
  - exact (deqr_dcpy14 s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb' RR).
Qed.

 
Theorem ph_of_deqs_flip : forall s1 s2, DREL s1 s2 /\ HZ14 s1 s2 /\ DEQr s1 s2 -> DeflPend.PH s1.
Proof. intros s1 s2 (_ & (_ & P & _) & _). rewrite <- ZdHzBridgeU.PH_is. exact P. Qed.
