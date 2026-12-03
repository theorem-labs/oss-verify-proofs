(* mmap-port (C2p,            deflateInit2_ at a hook kind on the PLAIN image, mapped one to one from        's
   generic C2 files): the P twin of        's                  (env39 draft, md5 60163478), by        's                  
   (the image's modules and names);        's comment follows as the U text. NEW. *)
(* (U)         (C2, deflateInit2_ at a hook kind;          ): ZdUpdU's write-set helpers generic in the hook header: the
   write set strm_ivls explicitly (strm_ivls_explicit), its blocks outside the image (blk_ivls_out) and its
   stack-apartness per range (stk_apart_ranges), over dsk_blocks_hz hdr; ZdUpdU's bodies (                ). One premise
   beyond the fa text, as unit-d's CURF_HK: `0 <= hdr` (fa: HOOK_HDR; zc: 0). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdUpdP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section Hz.
Variable hdr : Z.
Hypothesis HDR0 : 0 <= hdr.

(** the write set strm_ivls, explicitly, with each range inside its block (dsk_blocks, all five blocks present) *)
Lemma strm_ivls_explicit_hz : forall L pv ds S p, dsk_blocks_hz hdr L ds S p ->
  exists bs bw bp bh bb : block,
    ZdStmt2DP.strm_ivls L pv ds =
      [(pv, pv + ZdStmtDP.ZSTRM_SIZE); (blk_addr bs, blk_addr bs + blk_size bs); (blk_addr bw, blk_addr bw + blk_size bw);
       (blk_addr bp, blk_addr bp + blk_size bp); (blk_addr bh, blk_addr bh + blk_size bh); (blk_addr bb, blk_addr bb + blk_size bb)]
    /\ S = blk_addr bs + hdr /\ S + DS6p.ds6p_SIZE <= blk_addr bs + blk_size bs
    /\ DSLayout.p_window p = blk_addr bw + hdr /\ DSLayout.p_window p + arr_len (ds_window ds) <= blk_addr bw + blk_size bw
    /\ DSLayout.p_prev p = blk_addr bp + hdr /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= blk_addr bp + blk_size bp
    /\ DSLayout.p_head p = blk_addr bh + hdr /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= blk_addr bh + blk_size bh
    /\ DSLayout.p_pending_buf p = blk_addr bb + hdr
    /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= blk_addr bb + blk_size bb.
Proof.
  intros L pv ds S p ((bs & LS & ES & RS) & (iw & EW & (bw & LW & EWa & RW)) & (ip & EP & (bp & LP & EPa & RP))
                     & (ih & EH & (bh & LH & EHa & RH)) & (ib & EB & (bb & LB & EBa & RB)) & _).
  exists bs, bw, bp, bh, bb. split.
  - unfold ZdStmt2DP.strm_ivls, ZdStmt2DP.blk_ivls, LibInvD.def_blks. rewrite EW, EP, EH, EB.
    cbn [LibInvD.oblk app flat_map]. rewrite LS, LW, LP, LH, LB. reflexivity.
  - repeat split; assumption.
Qed.

(** r14b: the blocks of the write set lie outside the image (dsk_bout), so the write set misses every image range
    when the z_stream does *)
Lemma blk_ivls_out_hz : forall L ds S p, dsk_blocks_hz hdr L ds S p ->
  Forall (fun iv : Z * Z => 0 < fst iv /\ (snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv))
         (ZdStmt2DP.blk_ivls L (LibInvD.def_blks ds)).
Proof.
  intros L ds S p (_ & _ & _ & _ & _ & BO). unfold ZdStmt2DP.blk_ivls.
  apply Forall_forall. intros iv Hiv. apply in_flat_map in Hiv as (b & Hb & Hiv).
  destruct (L b) as [blk|] eqn:Lb; [|destruct Hiv].
  destruct Hiv as [<-|[]]. cbn [fst snd]. destruct (BO b blk Hb Lb) as (B1 & B2). lia.
Qed.

Lemma disjoint_out_img_hz : forall (W W' : list (Z * Z)) a n,
  Forall (fun iv : Z * Z => 0 < fst iv /\ (snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv)) W ->
  AddrP.img_lo <= a -> a + n <= AddrP.img_hi -> disjoint_from W' a n -> disjoint_from (W ++ W') a n.
Proof.
  induction W as [|[l h] W IH]; intros W' a n FW L1 L2 D; [exact D|].
  inversion FW as [|? ? Hx FW']; subst. cbn [fst snd] in Hx. cbn [app disjoint_from].
  split; [lia| apply IH; assumption].
Qed.

(** the stack-apartness of the write set, per range *)
Lemma stk_apart_ranges_hz : forall L pv ds S p lo (sp : word), dsk_blocks_hz hdr L ds S p -> ZdStmt2DP.stk_apart L pv ds lo sp ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv)
  /\ (S + DS6p.ds6p_SIZE <= lo \/ bv_unsigned sp <= S)
  /\ (DSLayout.p_window p + arr_len (ds_window ds) <= lo \/ bv_unsigned sp <= DSLayout.p_window p)
  /\ (DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= lo \/ bv_unsigned sp <= DSLayout.p_prev p)
  /\ (DSLayout.p_head p + 2 * arr_len (ds_head ds) <= lo \/ bv_unsigned sp <= DSLayout.p_head p)
  /\ (DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= lo \/ bv_unsigned sp <= DSLayout.p_pending_buf p).
Proof.
  intros L pv ds S p lo sp BLK SA.
  destruct (strm_ivls_explicit_hz L pv ds S p BLK) as (bs & bw & bp & bh & bb & ER & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
  unfold ZdStmt2DP.stk_apart in SA. rewrite ER in SA. rewrite !Forall_cons_iff in SA. cbn [fst snd] in SA.
  destruct SA as (A0 & A1 & A2 & A3 & A4 & A5 & _). unfold ZdStmtDP.ZSTRM_SIZE, DS6p.ds6p_SIZE in *.
  repeat split; lia.
Qed.

End Hz.
