(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdOpsM GzipBufferedUngetc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzLeafKeepAU GzLeafRebuildAU GzRepsCAU GzRepsCKeepAU GzRdOpsKSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcBufferAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rest := (GzLeafStateAU.gzrestA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
#[local] Abbreviation apart := GzStateBlkA.gz_apartA.
#[local] Abbreviation without_output g := (gz_set_out None g).

Local Lemma other_blocks g b :
  In b (gz_ownedA (without_output g)) -> In b (gz_ownedA g).
Proof.
  unfold gz_ownedA, gz_blks.
  cbn [tl app gz_set_out gz_path_blk gz_in gz_out gz_msg gz_strm].
  intros [path|inside]; [now left|right].
  apply in_app_iff in inside as [input|other]; apply in_app_iff; [now left|right].
  apply in_app_iff. right. exact other.
Qed.

Section Handle.
  Variables (m m' : mem) (p c : Z) (g : gzst).
  Variables (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte).
  Variables (L : N -> option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)).
  #[local] Abbreviation handle h := (gz_cells h pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
  Let index := (if gz_have g =? 0 then 2*gz_size g else gz_next g)-1.
  Let dst := oa+index.
  Let writes := [(p,p+4); (p+8,p+24); (dst,dst+1); (p+92,p+96)].
  Hypotheses (entry : rest m L p g pa ma ia oa) (away : apart L g p)
    (block : gz_blkA m p) (writable : Frame.wmono psegsAUS m m') (updates : Frame.munch writes m m')
    (dest_client : amem_rng dst 1) (dest_handle : dst+1 <= p \/ p+248 <= dst)
    (dest_other : gz_wr_apartA L (gz_ownedA (without_output g)) dst 1)
    (heap_bounds : forall b k, In b (gz_ownedA g) -> L b = Some k ->
       0 <= ab3_addr k < 2^47 /\ 0 <= ab3_size k /\ ab3_addr k + ab3_size k <= 2^47).

  Local Lemma frame_other_blocks : rest m' L p (without_output g) pa ma ia oa.
  Proof.
    eapply GzLeafRebuildAU.gzrestA_munch_fp.
    - apply GzLeafKeepAU.gz_defrep_frame_of_keepA, GzRepsCKeepAU.gz_defrepCA_keepA.
    - apply GzLeafKeepAU.gz_infrep_frame_of_keepA, GzRepsCKeepAU.gz_infrepCA_keepA.
    - destruct entry as (path & path_bytes & path_shadow & msg & buf & stream).
      split; [exact path|]. split; [exact path_bytes|]. split; [exact path_shadow|].
      split; [exact msg|]. split; [|exact stream]. intro allocated. split; [exact (proj1 (buf allocated))|exact I].
    - intros b k owned at_block. exact (away b k (other_blocks g b owned) at_block).
    - exact writable.
    - pose proof (proj2 (proj2 block)) as pclient.
      assert (pb : 0 <= p /\ p+248 <= 2^47) by (unfold amem_rng, SHB, HIGHMEM_LO in pclient; lia).
      assert (bounds : forall b k, In b (gz_ownedA (without_output g)) -> L b = Some k ->
                0 <= ab3_addr k < 2^47 /\ 0 <= ab3_size k /\ ab3_addr k + ab3_size k <= 2^47)
        by (intros; eapply heap_bounds; [apply other_blocks; eassumption|assumption]).
      assert (keep_shadow : forall x, 0 <= x < 2^47 -> m' (wa (shadow_of x)) = m (wa (shadow_of x))).
      { intros x xbound. apply updates. assert (sb : SHB <= shadow_of x < HIGHMEM_LO).
        { unfold shadow_of, HIGHMEM_LO, SHB. rewrite Z.shiftr_div_pow2 by lia.
          change (2^3) with 8. Z.div_mod_to_equations. lia. }
        rewrite wa_unsigned by (unfold SHB, HIGHMEM_LO in sb; lia).
        unfold writes. cbn [Frame.outside fst snd]. unfold amem_rng in dest_client, pclient.
        destruct dest_client, pclient; repeat split; lia. }
      unfold GzLeafRebuildAU.gz_stw_keepA. split; [|split].
      + intros x [in_handle|(b & k & owned & at_block & region)] outside_state;
          unfold gz_state_w in outside_state; apply updates; unfold writes; cbn [Frame.outside fst snd].
        * rewrite wa_unsigned by lia. repeat split; lia.
        * pose proof (bounds b k owned at_block). pose proof (dest_other b k owned at_block).
          rewrite wa_unsigned by lia. repeat split; lia.
      + intros x [in_handle|(b & k & owned & at_block & region)]; apply keep_shadow; [lia|].
        pose proof (bounds b k owned at_block). lia.
      + intros b k owned at_block. apply keep_shadow. pose proof (bounds b k owned at_block). lia.
  Qed.

  Theorem public_handle_with_space bid data :
    GzipUngetcTail.space g -> 0 <= c < 2^31 -> (0 < gz_have g -> 0 < gz_next g) ->
    gz_out g = Some (bid,data) -> Z.of_nat (length data) = 2*gz_size g ->
    (oa+2*gz_size g <= p \/ p+248 <= oa) ->
    blk_isA L (gz_self g) p 248 -> gz_ranges g -> GzRdOpsKSAU.rdo_hpreKA g ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    let h := GzipBufferedUngetc.pushed c g in
    rw_cells psegsAUS m' p (handle h) -> rw_cells psegsAUS m' dst [C1 (Z_to_bv 8 c)] ->
    GzRdOpsKSAU.rdo_hpostWRKA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA snd p (c,h) m L m' L
      /\ (gz_size h = 0 -> gz_how h = LOOK /\ gz_again h = 0).
  Proof.
    intros ready character next data_at width out_apart self ranges (read & wide & msg & copy & eof & stationary & bnd)
           pad1_length pad2_length zr1_length zr2_length h cells stored.
    pose proof ready as (mode & size & room).
    assert (allocated : gz_bufs g = true).
    { unfold gz_bufs. rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)). reflexivity. }
    assert (initial_inv : GzUngetcInvP.INV g).
    { exact (conj read (conj wide (conj msg (conj copy (conj eof (conj stationary ranges)))))). }
    assert (facts : GzUngetcInvP.INV h /\ gz_self h = gz_self g /\ gz_blks h = gz_blks g
             /\ rest m' L p (without_output h) pa ma ia oa /\ gz_bufs h = true /\ gz_mode h = GZ_READ).
    { unfold h, GzipBufferedUngetc.pushed. pose proof frame_other_blocks as kept.
      destruct (Z.eqb_spec (gz_have g) 0) as [zero|positive].
      - split; [eapply GzUngetcInvP.ungetc_inv_push_empty; eassumption|]. split; [reflexivity|].
        split; [apply GzUngetcInvP.ungetc_blks_push_empty|].
        split; [exact kept|]. exact (conj allocated mode).
      - assert (count : 0 < gz_have g) by lia. specialize (next count).
        rewrite (proj2 (Z.eqb_neq (gz_next g) 0) ltac:(lia)).
        split; [eapply GzUngetcInvP.ungetc_inv_push; [exact character|exact initial_inv|lia|lia]|].
        split; [reflexivity|]. split; [apply GzUngetcInvP.ungetc_blks_push|].
        split; [exact kept|]. exact (conj allocated mode). }
    destruct facts as ((read' & wide' & _ & copy' & _ & stationary' & ranges') & self' & blocks' &
                       (path & path_bytes & path_shadow & message & other & stream) & allocated' & mode').
    assert (output' : GzLeafStateAU.buf_okA m' L (gz_out h) oa (fst (gz_out_live h)) (snd (gz_out_live h))).
    { eapply GzipUngetcBufferAU.output_with_space with (m:=m) (p:=p); [exact ready|exact data_at|exact width|exact next| |exact writable|
        exact (proj2 (proj2 block))|exact out_apart|exact updates|exact stored].
      destruct entry as (_ & _ & _ & _ & buf & _). exact (proj2 (buf allocated)). }
    split; [|exact stationary']. unfold GzRdOpsKSAU.rdo_hpostWRKA. cbn [snd].
    split; [|exact (conj read' (conj wide' copy'))].
    exists pa, ma, ia, oa, nx, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [now rewrite self'|]. split; [exact cells|]. split; [exact pad1_length|]. split; [exact pad2_length|].
    split; [exact zr1_length|]. split; [exact zr2_length|]. split; [exact ranges'|].
    split.
    - split; [exact path|]. split; [exact path_bytes|]. split; [exact path_shadow|].
      split; [exact message|]. split; [|exact stream]. intros active. exact (conj (proj1 (other active)) output').
    - split; [rewrite allocated'; discriminate|]. split; [now left|]. split.
      + unfold apart, gz_apartA, gz_ownedA in *. now rewrite blocks'.
      + eapply gz_blkA_munch; [| |exact block|exact updates].
        * pose proof (proj2 (proj2 block)) as bounds. unfold amem_rng, HIGHMEM_LO in bounds. lia.
        * intros x shadow. unfold writes. cbn [Frame.outside fst snd].
          pose proof (proj2 (proj2 block)) as bounds. clear -bounds dest_client shadow.
          unfold amem_rng in bounds, dest_client. destruct bounds, dest_client; repeat split; lia.
  Qed.

Theorem public_handle bid data :
    GzipBufferedUngetc.initialized g -> 0 <= c < 2^31 -> (0 < gz_have g -> 0 < gz_next g) ->
    gz_out g = Some (bid,data) -> Z.of_nat (length data) = 2*gz_size g ->
    (oa+2*gz_size g <= p \/ p+248 <= oa) ->
    blk_isA L (gz_self g) p 248 -> gz_ranges g -> GzRdOpsKSAU.rdo_hpreKA g ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    let h := GzipBufferedUngetc.pushed c g in
    rw_cells psegsAUS m' p (handle h) -> rw_cells psegsAUS m' dst [C1 (Z_to_bv 8 c)] ->
    GzRdOpsKSAU.rdo_hpostWRKA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA snd p (c,h) m L m' L
      /\ (gz_size h = 0 -> gz_how h = LOOK /\ gz_again h = 0).
  Proof.
    intros ready. apply public_handle_with_space. now apply GzipUngetcTail.space_at_entry.
  Qed.
End Handle.
