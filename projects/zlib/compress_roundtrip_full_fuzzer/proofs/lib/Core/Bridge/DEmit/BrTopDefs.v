(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.BrTopDefs — helpers for group D's top: the block driver (D8), the deflate
    entry (D7) and the [BrCompressCall] assembly.

    - frames: [dst_rel] survives S5's [set_status] / [set_last_flush] against RT's
      [setD_status] / [setD_lastflush]; [strm_rel] reads the two streams only;
    - the pairs' S5 side conditions from S5's own safety invariant [DC] (RefDeflSafeI1):
      [dc_room] (room in the queue), [dc_bits] (the bit buffer, the queue below the symbol
      area), [fp_ok_of_DC] (BrFlush's integer premises), [st_inv_of_DC] (D13's level-0
      invariant) and [em_inv_of_DC] (group D's emission invariant, through S5's
      [RefDeflSafeLF.DC_fb_entry]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MLz
  Core.Bridge.DMatch.DMatchDefsG Core.Bridge.DMatch.MChainW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Deflate ubsan_halts.Z.RefDeflateRel
  ubsan_halts.Z.RefDeflSafeG ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.RefDeflSafeLF ubsan_halts.Z.RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.DStoredIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchIface.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** Split every conjunction on both sides and match the pieces (a hypothesis is tried before
    [split], which would also introduce the binders of a [forall] conjunct). *)
Ltac rel_close :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat first [assumption | reflexivity | split].

Ltac rel_unfold :=
  unfold dst_rel, geom_rel, lz_rel, bw_rel, pend_rel, sym_rel, tree_rel, strm_rel,
    ubsan_halts.Z.DeflateState.sym_buf_get in *;
  cbv zeta in *;
  cbn [RtDeflate14.setD_status RtDeflate14.setD_lastflush RtDeflate14.d_cfg RtDeflate14.d_status RtDeflate14.d_lastflush
    RtDeflate14.d_wrap RtDeflate14.d_ts RtDeflate14.d_ls
       RtDeflate14.d_strm].

(* ------------------------------------------------------------------------- *)
(* 1.  Frames                                                                *)
(* ------------------------------------------------------------------------- *)

(* The two values are separate arguments: S5's and RT's state constants are distinct names. *)
Lemma dst_rel_set_status : forall s t pre_out pre_in v v', v = v' ->
  dst_rel s t pre_out pre_in -> dst_rel (ubsan_halts.Z.DeflateState.set_status s v) (RtDeflate14.setD_status v' t)
    pre_out pre_in.
Proof. intros s t pre_out pre_in v v' <- H. rel_unfold. autorewrite with s5f_status. rel_close. Qed.

Lemma dst_rel_set_last_flush : forall s t pre_out pre_in v v', v = v' ->
  dst_rel s t pre_out pre_in -> dst_rel (ubsan_halts.Z.DeflateState.set_last_flush s v) (RtDeflate14.setD_lastflush v'
    t) pre_out pre_in.
Proof. intros s t pre_out pre_in v v' <- H. rel_unfold. autorewrite with s5f_last_flush. rel_close. Qed.

Lemma mt_inv_set_status_g : forall w m t v, mt_inv_g w m t -> mt_inv_g w m (RtDeflate14.setD_status v t).
Proof. intros w m t v H. apply ((mt_inv_g_frame w m) t); first [reflexivity | exact H]. Qed.
(* Corollary of the general lemma above. *)
Lemma mt_inv_set_status : forall t v, mt_inv t -> mt_inv (RtDeflate14.setD_status v t).
Proof.
  intros t v H. apply (proj2 (mt_inv_g_15_8 _)).
  split; [exact (mt_inv_set_status_g 15 8 t v (mt_inv_to_g t H)) | exact (mt_wrap t H)].
Qed.

Lemma mt_inv_set_lastflush_g : forall w m t v, mt_inv_g w m t -> mt_inv_g w m (RtDeflate14.setD_lastflush v t).
Proof. intros w m t v H. apply ((mt_inv_g_frame w m) t); first [reflexivity | exact H]. Qed.
(* Corollary of the general lemma above. *)
Lemma mt_inv_set_lastflush : forall t v, mt_inv t -> mt_inv (RtDeflate14.setD_lastflush v t).
Proof.
  intros t v H. apply (proj2 (mt_inv_g_15_8 _)).
  split; [exact (mt_inv_set_lastflush_g 15 8 t v (mt_inv_to_g t H)) | exact (mt_wrap t H)].
Qed.

Lemma strm_rel_congr : forall s s' t t' pre_out pre_in,
  ubsan_halts.Z.DeflateState.ds_strm s' = ubsan_halts.Z.DeflateState.ds_strm s -> RtDeflate14.d_strm t' =
    RtDeflate14.d_strm t ->
  strm_rel s t pre_out pre_in -> strm_rel s' t' pre_out pre_in.
Proof. intros s s' t t' pre_out pre_in Es Et H. unfold strm_rel in *. cbv zeta in *. rewrite Es, Et. exact H. Qed.

Lemma dst_rel_strm : forall s t pre_out pre_in, dst_rel s t pre_out pre_in -> strm_rel s t pre_out pre_in.
Proof. intros s t pre_out pre_in (_ & _ & _ & _ & _ & H). exact H. Qed.

(** The [geom_rel] conjuncts the top reads. *)
Lemma dst_rel_geom : forall s t pre_out pre_in, dst_rel s t pre_out pre_in ->
  ubsan_halts.Z.DeflateState.ds_level s = Chunk.dg_level (RtDeflate14.d_cfg t) /\ ubsan_halts.Z.DeflateState.ds_status s
    = RtDeflate14.d_status t
  /\ ubsan_halts.Z.DeflateState.ds_wrap s = RtDeflate14.d_wrap t /\ ubsan_halts.Z.DeflateState.ds_last_flush s =
    RtDeflate14.d_lastflush t.
Proof. intros s t pre_out pre_in (H & _). unfold geom_rel in H. cbv zeta in H. rel_close. Qed.

(** The stream conjuncts the top reads. *)
Lemma dst_rel_avail : forall s t pre_out pre_in, dst_rel s t pre_out pre_in ->
  RtDeflate14.zs_availout (RtDeflate14.d_strm t) = ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) = ubsan_halts.Z.DeflateState.cs_avail_in
    (ubsan_halts.Z.DeflateState.ds_strm s).
Proof.
  intros s t pre_out pre_in H. apply dst_rel_strm in H. unfold strm_rel in H. cbv zeta in H.
  destruct H as (_ & Ha & _ & _ & Hin & _ & _ & Hao & _).
  split; [exact Hao|]. rewrite <- Hin.
  pose proof (arr_slice_length (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s))
    (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s))
                (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s))) as L.
  unfold zlength in L. unfold Chunk.zlen. lia.
Qed.

Lemma dst_rel_symnext : forall s t pre_out pre_in, dst_rel s t pre_out pre_in ->
  ubsan_halts.Z.DeflateState.ds_sym_next s = PngModel.Trees.ts_symnext (RtDeflate14.d_ts t).
Proof. intros s t pre_out pre_in (_ & _ & _ & (H & _) & _). exact H. Qed.

Lemma dst_rel_bivalid : forall s t pre_out pre_in, dst_rel s t pre_out pre_in ->
  ubsan_halts.Z.DeflateState.ds_bi_valid s = ZBitsOut.bw_valid (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)).
Proof. intros s t pre_out pre_in (_ & _ & (_ & _ & H) & _). exact H. Qed.

(** With an empty S5 queue, RT's pending list is empty. *)
Lemma dst_rel_pending0 : forall s t pre_out pre_in, dst_rel s t pre_out pre_in -> ubsan_halts.Z.DeflateState.ds_pending
  s = 0 ->
  ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)) = [].
Proof.
  intros s t pre_out pre_in (_ & _ & (Hp & _) & _) E. destruct Hp as (_ & _ & _ & Hs).
  rewrite <- Hs, E. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The pairs' S5 side conditions from S5's safety invariant              *)
(* ------------------------------------------------------------------------- *)

(** An empty queue starts at 0 and has the whole pending buffer (at least 512 bytes: 4 lit_bufsize, lit_bufsize >= 128 at every
    memory level; the callers ask 0, 8, 10 and 12). *)
Lemma dc_room : forall c0 s k, ubsan_halts.Z.RefDeflSafeI1.DC c0 s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 -> 0
  <= k <= 512 -> room s k.
Proof.
  intros c0 s k [[D X] _] Hp Hk. pose proof (ubsan_halts.Z.RefDeflSafeG.dwf_sizes s D) as (_ & _ & Sl & _).
  split; [exact (ubsan_halts.Z.RefDeflSafeI1.dx_pout0 _ X Hp)|]. rewrite Hp, (ubsan_halts.Z.RefDeflateRel.df_bl _ D).
    lia.
Qed.

(** The bit buffer and the queue against the symbol area (the live-symbols trailer's premises). *)
Lemma dc_bits : forall c0 s, ubsan_halts.Z.RefDeflSafeI1.DC c0 s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 16 /\ ubsan_halts.Z.DeflateState.ds_pending s + 10 <=
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s.
Proof.
  intros c0 s [[D _] _] Hp. pose proof (ubsan_halts.Z.RefDeflSafeG.dwf_sizes s D) as (_ & _ & Sl & _).
  destruct (ubsan_halts.Z.RefDeflateRel.df_bi _ D) as [Hb _]. lia.
Qed.

(** The output counts: [total_out + avail_out] is the call's, which leaves room. *)
Lemma dc_out : forall c0 s,
  ubsan_halts.Z.RefDeflSafeI1.C0OK c0 -> ubsan_halts.Z.RefDeflSafeI1.DC c0 s -> ubsan_halts.Z.DeflateState.cs_total_out
    c0 + ubsan_halts.Z.DeflateState.cs_avail_out c0 + 2 ^ 17 < 2 ^ 64 ->
  0 <= ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 32 /\ 0 <=
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s) < 2 ^ 64
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) <= 2 ^ 17.
Proof.
  intros c0 s HC0 HDC Hroom.
  pose proof HDC as [[D _] V]. pose proof (ubsan_halts.Z.RefDeflSafeG.dwf_sizes s D) as (_ & _ & Sl & _).
  pose proof (ubsan_halts.Z.RefDeflateRel.df_bl _ D) as Hbl.
  pose proof (ubsan_halts.Z.RefDeflSafeI1.sv_out _ _ V) as Ho. pose proof (ubsan_halts.Z.RefDeflSafeI1.sv_tout _ _ V) as
    Ht.
  pose proof (ubsan_halts.Z.RefDeflSafeI1.sv_aout _ _ V) as Ha.
  pose proof (ubsan_halts.Z.RefDeflSafeI1.c0_out _ HC0) as E0. pose proof (ubsan_halts.Z.RefDeflSafeI1.c0_tout _ HC0) as
    T0. pose proof (ubsan_halts.Z.RefDeflSafeI1.c0_aout _ HC0) as A0.
  rewrite E0 in Ho, Ht. unfold ubsan_halts.Z.RefDeflSafeI1.zlen in Ho, Ht. cbn [length Z.of_nat] in Ho, Ht.
  rewrite Z.sub_0_r in Ht. rewrite wrap64_id in Ht by lia.
  lia.
Qed.

Lemma fp_ok_of_DC : forall c0 s,
  ubsan_halts.Z.RefDeflSafeI1.C0OK c0 -> ubsan_halts.Z.RefDeflSafeI1.DC c0 s -> ubsan_halts.Z.DeflateState.cs_total_out
    c0 + ubsan_halts.Z.DeflateState.cs_avail_out c0 + 2 ^ 17 < 2 ^ 64 -> fp_ok s.
Proof.
  intros c0 s HC0 HDC Hroom. destruct (dc_out c0 s HC0 HDC Hroom) as (A & B & C & D).
  unfold fp_ok. lia.
Qed.

(** D13's level-0 invariant at an empty queue with an empty bit buffer. *)
Lemma st_inv_of_DC : forall c0 s,
  ubsan_halts.Z.RefDeflSafeI1.C0OK c0 -> ubsan_halts.Z.RefDeflSafeI1.DC c0 s -> ubsan_halts.Z.DeflateState.ds_pending s
    = 0 -> ubsan_halts.Z.DeflateState.ds_bi_valid s = 0 ->
  ubsan_halts.Z.DeflateState.cs_total_out c0 + ubsan_halts.Z.DeflateState.cs_avail_out c0 + 2 ^ 17 < 2 ^ 64 ->
  DStoredIface.st_inv s.
Proof.
  intros c0 s HC0 HDC Hp Hbv Hroom. destruct (dc_out c0 s HC0 HDC Hroom) as (A & B & C & _).
  destruct (dc_room c0 s 0 HDC Hp ltac:(lia)) as [Hpo _].
  unfold DStoredIface.st_inv. split; [exact Hp|]. split; [exact Hpo|]. split; [exact Hbv|].
  split; [exact A|]. split; [exact B | exact C].
Qed.

Lemma dmode_pos : forall s, 1 <= ubsan_halts.Z.DeflateState.ds_level s -> ubsan_halts.Z.RefDeflSafeI1.dmode s <> 0.
Proof.
  intros s H. unfold ubsan_halts.Z.RefDeflSafeI1.dmode.
  destruct (Z.eqb_spec (ubsan_halts.Z.DeflateState.ds_level s) 0) as [E|E]; [lia|].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; discriminate.
Qed.

(** Group D's emission invariant at an empty queue and an empty symbol buffer, levels 1-9. *)
(** Group D's emission invariant at an empty queue and an empty symbol buffer, levels 1-9. *)
Lemma em_inv_of_DC_g : forall c0 s,
  ubsan_halts.Z.RefDeflSafeI1.C0OK c0 -> ubsan_halts.Z.RefDeflSafeI1.DC c0 s -> ubsan_halts.Z.DeflateState.ds_pending s
    = 0 -> ubsan_halts.Z.DeflateState.ds_sym_next s = 0 -> 1 <= ubsan_halts.Z.DeflateState.ds_level s ->
  ubsan_halts.Z.DeflateState.cs_total_out c0 + ubsan_halts.Z.DeflateState.cs_avail_out c0 + 2 ^ 17 < 2 ^ 64 ->
  em_inv_w s.
Proof.
  intros c0 s HC0 HDC Hp Hsn Hl Hroom.
  pose proof (ubsan_halts.Z.RefDeflSafeLF.DC_fb_entry c0 s 0 HC0 HDC Hp (dmode_pos s Hl) ltac:(lia)) as F.
  destruct (dc_out c0 s HC0 HDC Hroom) as (_ & _ & C & _).
  destruct F.
  split; [constructor; try assumption; lia | lia].
Qed.
(* Corollary of the general lemma above. *)
Lemma em_inv_of_DC : forall c0 s,
  ubsan_halts.Z.RefDeflSafeI1.C0OK c0 -> ubsan_halts.Z.RefDeflSafeI1.DC c0 s -> ubsan_halts.Z.DeflateState.ds_pending s
    = 0 -> ubsan_halts.Z.DeflateState.ds_sym_next s = 0 -> 1 <= ubsan_halts.Z.DeflateState.ds_level s ->
  ubsan_halts.Z.DeflateState.cs_total_out c0 + ubsan_halts.Z.DeflateState.cs_avail_out c0 + 2 ^ 17 < 2 ^ 64 ->
  2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s -> (* the callers supply the floor: DC gives 128 at memLevel 1,
    the 15 / 8 states 16384 *)
  em_inv s.
Proof.
  intros c0 s HC0 HDC Hp Hsn Hl Hroom.
  intros HL.
  exact (em_inv_of_w s HL (em_inv_of_DC_g c0 s HC0 HDC Hp Hsn Hl Hroom)).
Qed.

(** The 15 / 8 bridge floor: [mt_inv] fixes the geometry at [cf_geom_s] (memLevel 8, lit_bufsize 16384). *)
Lemma dst_rel_lbs_mt : forall s t pre_out pre_in, dst_rel s t pre_out pre_in -> mt_inv t ->
  2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s.
Proof.
  intros s t pre_out pre_in (H & _) M. unfold geom_rel in H. cbv zeta in H.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
  assert (E : Chunk.dg_lit_bufsize (RtDeflate14.d_cfg t) = 16384) by (rewrite (mt_cfg _ M); reflexivity).
  rewrite Glb, E. lia.
Qed.

