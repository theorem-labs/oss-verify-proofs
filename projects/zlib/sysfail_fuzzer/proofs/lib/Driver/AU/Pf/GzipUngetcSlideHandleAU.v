(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcTail.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdOpsM GzipBufferedUngetc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzLeafKeepAU GzLeafRebuildAU GzRepsCAU GzRepsCKeepAU GzRdOpsKSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcHandleAU GzipUngetcSlideBufferAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rest := (GzLeafStateAU.gzrestA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
#[local] Abbreviation apart := GzStateBlkA.gz_apartA.
#[local] Abbreviation without_output g := (gz_set_out None g).

Section Slide.
  Variables (m m':mem) (L:N->option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)) (p:Z) (g:gzst) (pa ma ia oa:Z) (bid:N) (data:list Z).
  Let w:=length data.
  Let n:=Z.to_nat (gz_have g).
  Let slid:=GzRdOpsM.gz_slide g.
  Theorem represented_in_space bytes :
    GzipUngetcTail.space g -> 0<gz_have g -> gz_next g=0 ->
    gz_out g=Some (bid,data) -> 2*gz_size g=Z.of_nat w -> rest m L p g pa ma ia oa -> apart L g p ->
    gz_blkA m p -> gz_blkA m' p -> amem_rng oa (Z.of_nat w) -> (oa+Z.of_nat w<=p \/ p+248<=oa) ->
    (forall id k x, In id (gz_ownedA (without_output g)) -> L id=Some k ->
       ab3_addr k<=x<ab3_addr k+ab3_size k -> x<oa \/ oa+Z.of_nat w<=x) ->
    (forall b k, In b (gz_ownedA g) -> L b=Some k -> 0<=ab3_addr k<2^47 /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=2^47) ->
    Frame.wmono psegsAUS m m' -> Frame.munch [(oa,oa+Z.of_nat w);(p+8,p+16)] m m' ->
    length bytes=w -> firstn n bytes=zbytes (firstn n data) ->
    rw_cells psegsAUS m' oa [CB w (firstn (w-n) bytes ++ firstn n bytes)] -> GzLeafStateAU.blk_shA m' oa (Z.of_nat w) ->
    GzRdOpsKSAU.rdo_hpreKA g -> gz_ranges g ->
    rest m' L p slid pa ma ia oa /\ apart L slid p /\ GzRdOpsKSAU.rdo_hpreKA slid /\ gz_ranges slid /\
    GzipUngetcTail.space slid /\ 0<gz_next slid /\ gz_blks slid=gz_blks g.
  Proof.
    intros ready positive offset out width before disjoint initial final client apart_output separate bounds
      writable writes len live copy shadow pre ranges.
    pose proof ready as (mode & size & room).
    assert (have:gz_have g=Z.of_nat n) by (unfold n;lia).
    assert (allocated:gz_bufs g=true) by (unfold gz_bufs;rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia));reflexivity).
    assert (empty_rest:rest m' L p (without_output g) pa ma ia oa).
    { eapply GzLeafRebuildAU.gzrestA_munch_fp.
      - apply GzLeafKeepAU.gz_defrep_frame_of_keepA,GzRepsCKeepAU.gz_defrepCA_keepA.
      - apply GzLeafKeepAU.gz_infrep_frame_of_keepA,GzRepsCKeepAU.gz_infrepCA_keepA.
      - destruct before as (path & contents & path_sh & msg & buffers & stream).
        split;[exact path|]. split;[exact contents|]. split;[exact path_sh|]. split;[exact msg|].
        split;[intro alloc;exact (conj (proj1 (buffers alloc)) I)|exact stream].
      - intros id k owned lookup;eapply disjoint;[eapply GzipUngetcHandleAU.other_blocks;exact owned|exact lookup].
      - exact writable.
      - pose proof (proj2 (proj2 initial)) as pc.
        assert (ph:0<=p /\ p+248<=2^47) by (unfold amem_rng,HIGHMEM_LO,SHB in pc;lia).
        assert (kept:forall x, 0<=x<2^47 -> m' (wa (shadow_of x))=m (wa (shadow_of x))).
        { intros x hx. apply writes. assert (band:SHB<=shadow_of x<HIGHMEM_LO).
          { unfold shadow_of,HIGHMEM_LO,SHB;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia. }
          rewrite wa_unsigned by (unfold HIGHMEM_LO,SHB in band;lia). cbn [Frame.outside fst snd].
          unfold amem_rng in client,pc;destruct client,pc;repeat split;lia. }
        assert (other:forall b k, In b (gz_ownedA (without_output g)) -> L b=Some k ->
           0<=ab3_addr k<2^47 /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=2^47)
          by (intros;eapply bounds;[eapply GzipUngetcHandleAU.other_blocks;eassumption|assumption]).
        unfold GzLeafRebuildAU.gz_stw_keepA. split;[|split].
        + intros x [self|(id & k & member & at_block & inside)] outside;apply writes;cbn [Frame.outside fst snd];unfold gz_state_w in outside.
          * rewrite wa_unsigned by lia;repeat split;lia.
          * pose proof (other id k member at_block). pose proof (separate id k x member at_block inside).
            rewrite wa_unsigned by lia;repeat split;lia.
        + intros x [self|(id & k & member & at_block & inside)];apply kept;[lia|].
          pose proof (other id k member at_block);lia.
        + intros id k member at_block;apply kept;pose proof (other id k member at_block);lia. }
    assert (out_after:GzLeafStateAU.buf_okA m' L (gz_out slid) oa (fst (gz_out_live slid)) (snd (gz_out_live slid))).
    { eapply GzipUngetcSlideBufferAU.represented with (m:=m)(w:=w)(n:=n);try solve [eassumption|reflexivity|lia].
      destruct before as (_ & _ & _ & _ & buffers & _). exact (proj2 (buffers allocated)). }
    pose proof pre as (read & wide & msg & cp & eof & stationary & bound).
    assert (inv:GzUngetcInvP.INV g) by (exact (conj read (conj wide (conj msg (conj cp (conj eof (conj stationary ranges))))))).
    destruct (GzUngetcInvP.ungetc_inv_slide g inv ltac:(lia)) as (read' & wide' & msg' & cp' & eof' & stationary' & ranges').
    assert (blocks:gz_blks slid=gz_blks g) by apply GzUngetcInvP.ungetc_blks_slide.
    split.
    { destruct empty_rest as (path & contents & path_sh & message & buffers & stream). split;[exact path|]. split;[exact contents|].
      split;[exact path_sh|]. split;[exact message|]. split;[intro alloc;exact (conj (proj1 (buffers allocated)) out_after)|exact stream]. }
    split;[unfold apart,gz_apartA,gz_ownedA in *;now rewrite blocks|].
    split;[exact (conj read' (conj wide' (conj msg' (conj cp' (conj eof' (conj stationary' bound))))))|].
    split;[exact ranges'|]. split;[exact ready|]. split;[change (0<2*gz_size g-gz_have g);lia|exact blocks].
  Qed.

Theorem represented bytes :
    GzipBufferedUngetc.initialized g -> 0<gz_have g -> gz_next g=0 ->
    gz_out g=Some (bid,data) -> 2*gz_size g=Z.of_nat w -> rest m L p g pa ma ia oa -> apart L g p ->
    gz_blkA m p -> gz_blkA m' p -> amem_rng oa (Z.of_nat w) -> (oa+Z.of_nat w<=p \/ p+248<=oa) ->
    (forall id k x, In id (gz_ownedA (without_output g)) -> L id=Some k ->
       ab3_addr k<=x<ab3_addr k+ab3_size k -> x<oa \/ oa+Z.of_nat w<=x) ->
    (forall b k, In b (gz_ownedA g) -> L b=Some k -> 0<=ab3_addr k<2^47 /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=2^47) ->
    Frame.wmono psegsAUS m m' -> Frame.munch [(oa,oa+Z.of_nat w);(p+8,p+16)] m m' ->
    length bytes=w -> firstn n bytes=zbytes (firstn n data) ->
    rw_cells psegsAUS m' oa [CB w (firstn (w-n) bytes ++ firstn n bytes)] -> GzLeafStateAU.blk_shA m' oa (Z.of_nat w) ->
    GzRdOpsKSAU.rdo_hpreKA g -> gz_ranges g ->
    rest m' L p slid pa ma ia oa /\ apart L slid p /\ GzRdOpsKSAU.rdo_hpreKA slid /\ gz_ranges slid /\
    GzipBufferedUngetc.initialized slid /\ 0<gz_next slid /\ gz_blks slid=gz_blks g.
  Proof.
    intros ready positive offset out width before disjoint initial final client apart_output separate bounds writes0 writes bytes_len contents buffer shadow pre ranges.
    destruct (represented_in_space bytes (GzipUngetcTail.space_at_entry g ready) positive offset out width before disjoint initial final client
      apart_output separate bounds writes0 writes bytes_len contents buffer shadow pre ranges) as (restored & apart_s & pre_s & ranges_s & _ & cursor & ids).
    exact (conj restored (conj apart_s (conj pre_s (conj ranges_s (conj ready (conj cursor ids)))))).
  Qed.
End Slide.
