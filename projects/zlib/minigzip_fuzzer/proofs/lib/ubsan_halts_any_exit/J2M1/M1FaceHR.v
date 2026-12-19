(*         (J2-M1 rest classes, 2026-11-03): M1's face for strategies Z_HUFFMAN_ONLY and Z_RLE at levels 1-9
   (M1ClsHR's classes), from the class kit (M1Kit) at             's S2 / S3 walks:
   - DsInvH / DsInvR through the frames: the frame operations never touch the window state, so the witness of the
     stale ins_h (and match_start) rides along;
   - dispatch at the class runs deflate_huff / deflate_rle;
   - the calls, from M1HuffCalls / M1RleCalls. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import
  DeclIface ZRepro SwWin SwFill SwTally SwChain SwLm SwInv SwEv SwStep SwDrain
  ZRTreeState ZREvSnap DfArm RtSession DhPre DhStep DrFill DrPre.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M1 Require Import
  M1Session M1Frame M1End M1ClsHR M1Kit M1HuffCalls M1RleCalls.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. huff *)

Lemma disp_h : forall flush s, m1_cfg_x Z_HUFFMAN_ONLY (d_cfg s) -> dispatch flush s = deflate_huff flush s.
Proof.
  intros flush s (_ & Hlv & Hst & _). unfold dispatch. cbv zeta.
  rewrite (proj2 (Z.eqb_neq (dg_level (d_cfg s)) 0) ltac:(lia)), Hst.
  change (Z.eqb Z_HUFFMAN_ONLY Z_HUFFMAN_ONLY) with true. cbv iota. reflexivity.
Qed.

Lemma dsinvh_ncr : forall g wrap slid Ins toks t extra ao,
  DsInvH g wrap slid Ins toks t -> Forall (fun b => 0 <= b < 256) extra ->
  DsInvH g wrap slid Ins toks (next_call_rt t (zs_in (d_strm t) ++ extra) ao).
Proof.
  intros g wrap slid Ins toks t extra ao [h H] Hex. exists h.
  pose proof (dsinv_ncr _ _ _ _ _ _ extra ao H Hex) as H'. destruct t. exact H'.
Qed.

Lemma dsinvh_lf : forall g wrap slid Ins toks t f,
  DsInvH g wrap slid Ins toks t -> DsInvH g wrap slid Ins toks (setD_lastflush f t).
Proof.
  intros g wrap slid Ins toks t f [h H]. exists h.
  pose proof (dsinv_lastflush _ _ _ _ _ _ f H) as H'. destruct t. exact H'.
Qed.

Lemma dsinvh_fp : forall g wrap slid Ins toks s,
  DsInvH g wrap slid Ins toks s -> DsInvH g wrap slid Ins toks (flush_pending s).
Proof.
  intros g wrap slid Ins toks s [h H]. exists h.
  rewrite flush_pending_ls, <- flush_pending_setls. exact (dsinv_flush_pending _ _ _ _ _ _ H).
Qed.

Theorem m1_keep_h : M1_keep_k DsInvH Z_HUFFMAN_ONLY.
Proof.
  apply (m1_keep_k DsInvH Z_HUFFMAN_ONLY deflate_huff).
  all: first [ exact disp_h | exact dsinvh_cfg | exact dsinvh_wrap | exact dsinvh_win | exact dsinvh_of_dsinv
             | exact dsinvh_ncr | exact dsinvh_lf | exact dsinvh_fp | exact deflate_huff_status
             | exact deflate_huff_nf | exact huff_call_fin ].
Qed.

Theorem m1_face_h : M1_face_H.
Proof. exact (m1_face_k_of DsInvH Z_HUFFMAN_ONLY (m1_start_k DsInvH Z_HUFFMAN_ONLY) m1_keep_h m1_end). Qed.

(** ** 2. rle *)

Lemma disp_r : forall flush s, m1_cfg_x Z_RLE (d_cfg s) -> dispatch flush s = deflate_rle flush s.
Proof.
  intros flush s (_ & Hlv & Hst & _). unfold dispatch. cbv zeta.
  rewrite (proj2 (Z.eqb_neq (dg_level (d_cfg s)) 0) ltac:(lia)), Hst.
  change (Z.eqb Z_RLE Z_HUFFMAN_ONLY) with false. change (Z.eqb Z_RLE Z_RLE) with true. cbv iota. reflexivity.
Qed.

Lemma dsinvr_ncr : forall g wrap slid Ins toks t extra ao,
  DsInvR g wrap slid Ins toks t -> Forall (fun b => 0 <= b < 256) extra ->
  DsInvR g wrap slid Ins toks (next_call_rt t (zs_in (d_strm t) ++ extra) ao).
Proof.
  intros g wrap slid Ins toks t extra ao (h & m & H) Hex. exists h, m.
  pose proof (dsinv_ncr _ _ _ _ _ _ extra ao H Hex) as H'. destruct t. exact H'.
Qed.

Lemma dsinvr_lf : forall g wrap slid Ins toks t f,
  DsInvR g wrap slid Ins toks t -> DsInvR g wrap slid Ins toks (setD_lastflush f t).
Proof.
  intros g wrap slid Ins toks t f (h & m & H). exists h, m.
  pose proof (dsinv_lastflush _ _ _ _ _ _ f H) as H'. destruct t. exact H'.
Qed.

Lemma dsinvr_fp : forall g wrap slid Ins toks s,
  DsInvR g wrap slid Ins toks s -> DsInvR g wrap slid Ins toks (flush_pending s).
Proof.
  intros g wrap slid Ins toks s (h & m & H). exists h, m.
  rewrite flush_pending_ls, <- flush_pending_setls_r. exact (dsinv_flush_pending _ _ _ _ _ _ H).
Qed.

Theorem m1_keep_r : M1_keep_k DsInvR Z_RLE.
Proof.
  apply (m1_keep_k DsInvR Z_RLE deflate_rle).
  all: first [ exact disp_r | exact dsinvr_cfg | exact dsinvr_wrap | exact dsinvr_win | exact dsinvr_of_dsinv
             | exact dsinvr_ncr | exact dsinvr_lf | exact dsinvr_fp | exact deflate_rle_status
             | exact deflate_rle_nf | exact rle_call_fin ].
Qed.

Theorem m1_face_r : M1_face_R.
Proof. exact (m1_face_k_of DsInvR Z_RLE (m1_start_k DsInvR Z_RLE) m1_keep_r m1_end). Qed.
