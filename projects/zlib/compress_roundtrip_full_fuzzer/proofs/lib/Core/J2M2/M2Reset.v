(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * J2M2.M2Reset — Z_FULL_FLUSH's history reset keeps the walk invariant (J2-M2, RT side;             ,           )

    deflate_run's Z_FULL_FLUSH arm, after the empty stored block: CLEAR_HASH, and with no lookahead left
    [strstart = block_start = insert = 0] ([full_reset]).  At a block boundary (no token, no pending literal) the slow /
    fast walk invariant [DsInv] holds after it, with the window slid by the old [strstart] and NO inserted position
    ([Ins := fun _ => False]): every chain clause is vacuous or reads the cleared head ([dsinv_full_reset]).  With
    lookahead left only the head is cleared; that case keeps [strstart] and is [dsinv_clear_hash]'s, left to the
    caller's Ins (OPEN: the bridge-side twin of this is g-residue's mt_inv batch, issue (6)).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.CresChain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwTally Core.SwChain
  Core.SwInv.
Local Open Scope Z_scope.

Definition full_reset (g : DeflGeom) (l : LSt) : LSt :=
  setL_insert 0 (setL_blockstart 0 (setL_strstart 0 (clear_hash g l))).

Theorem dsinv_full_reset : forall g wrap slid Ins t,
  DsInv g wrap slid Ins [] t ->
  ls_lookahead (d_ls t) = 0 -> ls_matchavail (d_ls t) = 0 ->
  DsInv g wrap (slid + ls_strstart (d_ls t)) (fun _ => False) [] (setD_ls (full_reset g (d_ls t)) t).
Proof.
  intros g wrap slid Ins t H Hla Hma.
  destruct H as [Hcfg Hwr Hwin Hck Hch Hbuf Hfreq Henc Hres Hbb0 Hbble Hma0 Hma1 Hcand Hpl Hml Hsn].
  destruct Hwin as [Wss Wla Wroom Wws Wsl Wdone Wtot Wb Wib Wwin].
  constructor.
  - exact Hcfg.
  - exact Hwr.
  - constructor; cbn [d_ls d_strm setD_ls full_reset ls_strstart ls_lookahead ls_windowsize ls_window
                       setL_insert setL_blockstart setL_strstart clear_hash setL_head].
    + lia.
    + exact Wla.
    + lia.
    + exact Wws.
    + lia.
    + rewrite Wdone, Hla. lia.
    + exact Wtot.
    + exact Wb.
    + exact Wib.
    + intros i Hi. rewrite Hla in Hi. lia.
  - exact Hck.
  - destruct Hch as [Ci Chi Cins Csync]. constructor.
    + constructor.
      * intros p [].
      * intros p [].
      * intros p [].
      * intros h Hh. left. cbn [d_ls setD_ls full_reset ls_head setL_insert setL_blockstart setL_strstart
                                 clear_hash setL_head].
        replace ((0 <=? h) && (h <? dg_hash_size g)) with true
          by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        reflexivity.
      * intros h Hh Hlt. exfalso.
        cbn [d_ls setD_ls full_reset ls_head ls_strstart setL_insert setL_blockstart setL_strstart
             clear_hash setL_head] in Hlt.
        replace ((0 <=? h) && (h <? dg_hash_size g)) with true in Hlt
          by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        unfold flr, NIL in Hlt. lia.
      * intros p [].
      * intros p [].
    + intros p [].
    + reflexivity.
    + intros _ Hm. cbn [d_ls setD_ls full_reset ls_lookahead setL_insert setL_blockstart setL_strstart
                        clear_hash setL_head] in Hm.
      rewrite Hla in Hm. unfold MIN_MATCH in Hm. lia.
  - exact Hbuf.
  - exact Hfreq.
  - exact Henc.
  - cbn [d_ls d_strm setD_ls full_reset ls_blockstart ls_strstart ls_matchavail setL_insert setL_blockstart
         setL_strstart clear_hash setL_head].
    rewrite Hma. replace (slid + ls_strstart (d_ls t) + 0 - 0) with (slid + ls_strstart (d_ls t) + 0) by lia.
    reflexivity.
  - cbn [d_ls setD_ls full_reset ls_blockstart setL_insert setL_blockstart setL_strstart clear_hash setL_head].
    lia.
  - cbn [d_ls setD_ls full_reset ls_blockstart ls_strstart ls_matchavail setL_insert setL_blockstart setL_strstart
         clear_hash setL_head].
    rewrite Hma. lia.
  - left. exact Hma.
  - intros E. cbn [d_ls setD_ls full_reset ls_matchavail setL_insert setL_blockstart setL_strstart clear_hash
                   setL_head] in E.
    rewrite Hma in E. discriminate E.
  - intros Hm. exfalso. destruct (Hcand Hm) as (E & _). rewrite Hma in E. discriminate E.
  - exact Hpl.
  - exact Hml.
  - exact Hsn.
Qed.

(** With lookahead left: only the head is cleared; the same inserted set still satisfies the chain clause. *)
Theorem dsinv_clear_hash : forall g wrap slid Ins toks t,
  DsInv g wrap slid Ins toks t -> DsInv g wrap slid Ins toks (setD_ls (clear_hash g (d_ls t)) t).
Proof.
  intros g wrap slid Ins toks t H.
  destruct H as [Hcfg Hwr Hwin Hck Hch Hbuf Hfreq Henc Hres Hbb0 Hbble Hma0 Hma1 Hcand Hpl Hml Hsn].
  destruct Hwin as [Wss Wla Wroom Wws Wsl Wdone Wtot Wb Wib Wwin].
  destruct Hch as [Ci Chi Cins Csync]. destruct Ci as [I1 I2 I3 I4 I5 I6 I7].
  constructor; [exact Hcfg | exact Hwr | | exact Hck | | exact Hbuf | exact Hfreq | exact Henc | exact Hres
               | exact Hbb0 | exact Hbble | exact Hma0 | exact Hma1 | exact Hcand | exact Hpl | exact Hml | exact Hsn].
  { constructor; assumption. }
  constructor; [| exact Chi | exact Cins | exact Csync].
  constructor; [exact I1 | exact I2 | exact I3 | | | exact I6 | exact I7].
  - intros h Hh. left. cbn [d_ls setD_ls ls_head clear_hash setL_head].
    replace ((0 <=? h) && (h <? dg_hash_size g)) with true
      by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    reflexivity.
  - intros h Hh Hlt. exfalso.
    cbn [d_ls setD_ls ls_head ls_strstart clear_hash setL_head] in Hlt.
    replace ((0 <=? h) && (h <? dg_hash_size g)) with true in Hlt
      by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    unfold flr, NIL in Hlt. lia.
Qed.
