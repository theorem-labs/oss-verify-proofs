(*         (Part D, FG,           ): deflate_core_g's state invariant at gzhead <> 0, LAYER 11: the blocks and the
   trailer after the header pass, run on the record-free copy (set_gzhead t 0) through             's GZH_BLIND
   (DeflateGzSw3 / 4: gzsw_deflate_blocks, gzsw_deflate_trailer) and DeflInvCore's blocks_inv / tail_inv; then the
   whole call: DIGc_core_g. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 DeflInvFbo DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateGzSw0 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG2U ZdDeflInvG3U ZdDeflInvG7U ZdDeflInvG10U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqEarlyU ZdHdrpU.
Import ListNotations.
Local Open Scope Z_scope.

(** the record-free copy across the blocks and the trailer *)
Lemma bb_gz0 : forall t f, blocks_cond t f = true ->
  blocks_body (set_gzhead t 0) f = (set_gzhead (fst (blocks_body t f)) 0, snd (blocks_body t f)).
Proof.
  intros t f BC.
  assert (BC0 : blocks_cond (set_gzhead t 0) f = true) by (destruct t; exact BC).
  pose proof (deflate_blocks_eq (set_gzhead t 0) f) as E0. rewrite BC0 in E0.
  pose proof (deflate_blocks_eq t f) as E1. rewrite BC in E1.
  rewrite <- E0, DeflateGzSw3.gzsw_deflate_blocks, E1. reflexivity.
Qed.

Lemma ct_gz0 : forall t f,
  core_tail (set_gzhead t 0) f = (set_gzhead (fst (core_tail t f)) 0, snd (core_tail t f)).
Proof.
  intros t f. unfold core_tail. replace (ds_wrap (set_gzhead t 0)) with (ds_wrap t) by (destruct t; reflexivity).
  destruct (negb (f =? Z_FINISH)); [reflexivity|]. destruct (ds_wrap t <=? 0); [reflexivity|].
  rewrite DeflateGzSw4.gzsw_deflate_trailer. reflexivity.
Qed.

Section G11.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis TS : tfb_safe_stmt.
  Hypothesis TR : tfb_room_stmt.
  Hypothesis HPBL : 512 <= PBL.
  Variable flush : Z.
  Local Notation dc := (dcore ws hs PBL ILEN OCAP tot0).
  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).

  (** off the header statuses, hn is the record-free copy, with the bits cleared where hz says *)
  Lemma DIGc_of_gz0 : forall s, dc (set_gzhead s 0) -> ZdHdrpU.nhdr (ds_status s) -> DIGc s.
  Proof.
    intros s D N. destruct N as (NG & N1 & N2 & N3 & N4).
    assert (H4 : hdr4 (ds_status s) = false).
    { unfold hdr4. rewrite (proj2 (Z.eqb_neq _ _) N1), (proj2 (Z.eqb_neq _ _) N2), (proj2 (Z.eqb_neq _ _) N3),
        (proj2 (Z.eqb_neq _ _) N4). reflexivity. }
    assert (Hs : ZdDeflInvGU.hs s = set_gzhead s 0).
    { unfold ZdDeflInvGU.hs. rewrite (hst_other_of_hdr4 _ H4). unfold sg. destruct s; reflexivity. }
    pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL _ D) as (_ & _ & _ & _ & Pp & Po & _ & Bv & Bb & _).
    replace (ds_bi_valid (set_gzhead s 0)) with (ds_bi_valid s) in Bv by (destruct s; reflexivity).
    replace (ds_bi_buf (set_gzhead s 0)) with (ds_bi_buf s) in Bb by (destruct s; reflexivity).
    split; [| split; [exact Bv | split; [exact Bb | split; [rewrite H4; intros X; discriminate | intros X; contradiction]]]].
    unfold hn. rewrite Hs. destruct (hz s) eqn:Z; [| exact D].
    destruct (hz_notinit s Z H4) as (NI & _).
    assert (P : ds_pending s <> 0).
    { unfold hz in Z. rewrite H4 in Z. cbn [orb] in Z. apply andb_true_iff in Z as [Z _]. apply andb_true_iff in Z as [Z _].
      apply negb_true_iff, Z.eqb_neq in Z. exact Z. }
    pose proof (di_pendsym _ _ _ _ (co_inv _ _ _ _ _ _ _ D)) as PS.
    apply (G_zb ws hs PBL ILEN OCAP tot0 HPBL); [exact D | apply PS; destruct s; exact P | destruct s; exact NI
      | destruct s; exact NG].
  Qed.

  (** the record-free copy is hn at a drained BUSY / FINISH state *)
  Lemma hn_gz0 : forall t, ds_pending t = 0 -> hdr4 (ds_status t) = false -> hn t = set_gzhead t 0.
  Proof.
    intros t P H. unfold hn. replace (hz t) with false.
    - unfold ZdDeflInvGU.hs. rewrite (hst_other_of_hdr4 _ H). unfold sg. destruct t; reflexivity.
    - unfold hz. rewrite H, P. reflexivity.
  Qed.

  Theorem DIGc_core_g : forall gzh s, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    DIGc s -> ds_gzhead s <> 0 -> (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
    let r := deflate_core_g gzh s flush in
    DIGc (fst r) /\ (snd r = Z_OK \/ snd r = Z_STREAM_END \/ snd r = Z_BUF_ERROR \/ snd r = Z_STREAM_ERROR).
  Proof.
    intros gzh s BY Hs G W. cbv zeta. rewrite ZdDeqEarlyU.deflate_core_g_front.
    pose proof (DIGc_front ws hs PBL ILEN OCAP tot0 HPBL gzh s flush BY Hs G W) as R.
    destruct (ZdDeqEarlyU.front_spec_g gzh s flush) as [a rc | t | t]; cbn [FRG] in R.
    - destruct R as (Ha & Rc). cbn [fst snd]. split; [exact Ha | tauto].
    - destruct R as ((Dt & _) & St & Pt & Pot & F5 & BC).
      assert (Ht4 : hdr4 (ds_status t) = false) by (rewrite St; reflexivity).
      rewrite (hn_gz0 t Pt Ht4) in Dt.
      assert (Z0 : ZB ws hs PBL ILEN OCAP tot0 (set_gzhead t 0)).
      { split; [exact Dt|]. destruct t; cbn in *; split; assumption. }
      destruct (blocks_inv ws hs PBL ILEN OCAP tot0 TS TR HPBL flush ltac:(lia) (set_gzhead t 0) Z0
                  ltac:(destruct t; exact St) ltac:(lia)) as (_ & BP).
      rewrite (bb_gz0 t flush BC) in BP. cbn [fst snd] in BP.
      pose proof (ZdHdrpU.blocks_body_st t flush ltac:(rewrite St; exact ZdHdrpU.nhdr_busy)) as NB.
      destruct (blocks_body t flush) as [s2 [rc|]]; cbn [fst snd] in BP, NB.
      + destruct BP as (D2 & -> & _). cbn [fst snd]. split; [exact (DIGc_of_gz0 s2 D2 NB) | left; reflexivity].
      + destruct BP as (D2 & P2 & Po2 & SN2 & SF2 & _).
        destruct (tail_inv ws hs PBL ILEN OCAP tot0 HPBL flush (set_gzhead s2 0)
                    ltac:(split; [exact D2 | destruct s2; cbn in *; split; assumption])
                    ltac:(destruct s2; exact SN2) ltac:(intros X; destruct s2; exact (SF2 X)))
          as (_ & TD & TRc & _).
        rewrite ct_gz0 in TD, TRc. cbn [fst snd] in TD, TRc.
        pose proof (ZdHdrpU.tail_nhdr s2 flush NB) as NT.
        split; [exact (DIGc_of_gz0 _ TD NT) | exact TRc].
    - destruct R as ((Dt & _) & St & Pt & Pot & F5).
      assert (Ht4 : hdr4 (ds_status t) = false) by (rewrite St; reflexivity).
      rewrite (hn_gz0 t Pt Ht4) in Dt.
      assert (S2 : ds_status (set_gzhead t 0) = FINISH_STATE) by (destruct t; exact St).
      destruct (di_finlook _ _ _ _ (co_inv _ _ _ _ _ _ _ Dt) S2) as (_ & SN).
      destruct (tail_inv ws hs PBL ILEN OCAP tot0 HPBL flush (set_gzhead t 0)
                  ltac:(split; [exact Dt | destruct t; cbn in *; split; assumption]) SN ltac:(intros _; exact S2))
        as (_ & TD & TRc & _).
      rewrite ct_gz0 in TD, TRc. cbn [fst snd] in TD, TRc.
      pose proof (ZdHdrpU.tail_nhdr t flush ltac:(rewrite St; exact ZdHdrpU.nhdr_fin)) as NT.
      split; [exact (DIGc_of_gz0 _ TD NT) | exact TRc].
  Qed.
End G11.
