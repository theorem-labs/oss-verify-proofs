(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u DS6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdUpdU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section Hz.
Variable hdr : Z.
Hypothesis HDR0 : 0 <= hdr.

 
Lemma strm_ivls_explicit_hz : forall L pv ds S p, dsk_blocks_hz hdr L ds S p ->
  exists bs bw bp bh bb : block,
    ZdStmt2DU.strm_ivls L pv ds =
      [(pv, pv + ZdStmtDU.ZSTRM_SIZE); (blk_addr bs, blk_addr bs + blk_size bs); (blk_addr bw, blk_addr bw + blk_size bw);
       (blk_addr bp, blk_addr bp + blk_size bp); (blk_addr bh, blk_addr bh + blk_size bh); (blk_addr bb, blk_addr bb + blk_size bb)]
    /\ S = blk_addr bs + hdr /\ S + DS6u.ds6u_SIZE <= blk_addr bs + blk_size bs
    /\ DSLayout.p_window p = blk_addr bw + hdr /\ DSLayout.p_window p + arr_len (ds_window ds) <= blk_addr bw + blk_size bw
    /\ DSLayout.p_prev p = blk_addr bp + hdr /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= blk_addr bp + blk_size bp
    /\ DSLayout.p_head p = blk_addr bh + hdr /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= blk_addr bh + blk_size bh
    /\ DSLayout.p_pending_buf p = blk_addr bb + hdr
    /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= blk_addr bb + blk_size bb.
Proof.
  intros L pv ds S p ((bs & LS & ES & RS) & (iw & EW & (bw & LW & EWa & RW)) & (ip & EP & (bp & LP & EPa & RP))
                     & (ih & EH & (bh & LH & EHa & RH)) & (ib & EB & (bb & LB & EBa & RB)) & _).
  exists bs, bw, bp, bh, bb. split.
  - unfold ZdStmt2DU.strm_ivls, ZdStmt2DU.blk_ivls, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks. rewrite EW, EP, EH, EB.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.oblk app flat_map]. rewrite LS, LW, LP, LH, LB. reflexivity.
  - repeat split; assumption.
Qed.



Lemma blk_ivls_out_hz : forall L ds S p, dsk_blocks_hz hdr L ds S p ->
  Forall (fun iv : Z * Z => 0 < fst iv /\ (snd iv <= AddrUS.img_lo \/ AddrUS.img_hi <= fst iv))
         (ZdStmt2DU.blk_ivls L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds)).
Proof.
  intros L ds S p (_ & _ & _ & _ & _ & BO). unfold ZdStmt2DU.blk_ivls.
  apply Forall_forall. intros iv Hiv. apply in_flat_map in Hiv as (b & Hb & Hiv).
  destruct (L b) as [blk|] eqn:Lb; [|destruct Hiv].
  destruct Hiv as [<-|[]]. cbn [fst snd]. destruct (BO b blk Hb Lb) as (B1 & B2). lia.
Qed.

Lemma disjoint_out_img_hz : forall (W W' : list (Z * Z)) a n,
  Forall (fun iv : Z * Z => 0 < fst iv /\ (snd iv <= AddrUS.img_lo \/ AddrUS.img_hi <= fst iv)) W ->
  AddrUS.img_lo <= a -> a + n <= AddrUS.img_hi -> disjoint_from W' a n -> disjoint_from (W ++ W') a n.
Proof.
  induction W as [|[l h] W IH]; intros W' a n FW L1 L2 D; [exact D|].
  inversion FW as [|? ? Hx FW']; subst. cbn [fst snd] in Hx. cbn [app disjoint_from].
  split; [lia| apply IH; assumption].
Qed.

 
Lemma stk_apart_ranges_hz : forall L pv ds S p lo (sp : word), dsk_blocks_hz hdr L ds S p -> ZdStmt2DU.stk_apart L pv ds lo sp ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv)
  /\ (S + DS6u.ds6u_SIZE <= lo \/ bv_unsigned sp <= S)
  /\ (DSLayout.p_window p + arr_len (ds_window ds) <= lo \/ bv_unsigned sp <= DSLayout.p_window p)
  /\ (DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= lo \/ bv_unsigned sp <= DSLayout.p_prev p)
  /\ (DSLayout.p_head p + 2 * arr_len (ds_head ds) <= lo \/ bv_unsigned sp <= DSLayout.p_head p)
  /\ (DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= lo \/ bv_unsigned sp <= DSLayout.p_pending_buf p).
Proof.
  intros L pv ds S p lo sp BLK SA.
  destruct (strm_ivls_explicit_hz L pv ds S p BLK) as (bs & bw & bp & bh & bb & ER & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
  unfold ZdStmt2DU.stk_apart in SA. rewrite ER in SA. rewrite !Forall_cons_iff in SA. cbn [fst snd] in SA.
  destruct SA as (A0 & A1 & A2 & A3 & A4 & A5 & _). unfold ZdStmtDU.ZSTRM_SIZE, DS6u.ds6u_SIZE in *.
  repeat split; lia.
Qed.

End Hz.
