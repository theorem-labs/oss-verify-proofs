(** * Bridge.DEmit.DEmitIfaceG — B1 wave (            ,           ): group D's emitter facts at every memory level,
    as ONE hypothesis the DMatch and IRelCall walks take.

    [DEmitIface] states the two tallies and the two block flushes over [em_inv] / [em_core], whose lit_bufsize is
    at least 2048 (memory level >= 5); [IRelCallC] adds the two flushes' between-call form ([em_core_b]).  Here:
    - [pair_*_w lb]: the same six statements over [DEmitDefsG2.em_inv_w] / [DEmitDefsG.em_core_w] /
      [DEmitDefsG2.em_core_b_w] (lit_bufsize 128..32768), for every S5 state whose lit_bufsize is at least [lb]
      (one added premise, [lb <= lit_bufsize]);
    - [em_pairs_w lb]: the six together; [em_pairs_w_mono]: a smaller [lb] gives a larger one.
    [DEmitIfaceGH] proves [em_pairs_w 2048] from today's [DEmitIface] / [IRelCallC] ([em_pairs_w_2048]), so the
    walks, stated with the hypothesis [em_pairs_w (2 ^ (m + 6))], are discharged now at memory levels 5..9;
    levels 1..4 follow, with no statement change downstream, once group D proves [em_pairs_w 128] (the B2 overlay
    bound is its remaining piece below lit_bufsize 1456).
    NEW; additive ([DEmitIface] is frozen and not edited).  Pure Gallina; no axiom. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require DeflateState Trees DeflateLz DeflateBlk TreeModel DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge Require Import IRelArr IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DEmit Require Import DEmitDefs DEmitIface DEmitDefsG DEmitDefsG2.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Definition pair_lit_w (lb : Z) : Prop := forall s t pre_out pre_in c,
  dst_rel s t pre_out pre_in -> em_inv_w s -> lb <= DS.ds_lit_bufsize s ->
  dst_rel (fst (DT.tr_tally_lit s c))
          (RD.setD_ts (snd (RT.tr_tally_lit c (RC.dg_sym_end (RD.d_cfg t)) (RD.d_ts t))) t)
          pre_out pre_in
  /\ snd (DT.tr_tally_lit s c) = fst (RT.tr_tally_lit c (RC.dg_sym_end (RD.d_cfg t)) (RD.d_ts t))
  /\ em_core_w (fst (DT.tr_tally_lit s c))
  /\ (snd (DT.tr_tally_lit s c) = false -> em_inv_w (fst (DT.tr_tally_lit s c))).

Definition pair_dist_w (lb : Z) : Prop := forall s t pre_out pre_in distance length,
  dst_rel s t pre_out pre_in -> em_inv_w s -> lb <= DS.ds_lit_bufsize s -> 1 <= distance <= 32768 ->
  dst_rel (fst (DT.tr_tally_dist s distance length))
          (RD.setD_ts (snd (RT.tr_tally_dist distance length (RC.dg_sym_end (RD.d_cfg t)) (RD.d_ts t))) t)
          pre_out pre_in
  /\ snd (DT.tr_tally_dist s distance length)
     = fst (RT.tr_tally_dist distance length (RC.dg_sym_end (RD.d_cfg t)) (RD.d_ts t))
  /\ em_core_w (fst (DT.tr_tally_dist s distance length))
  /\ (snd (DT.tr_tally_dist s distance length) = false -> em_inv_w (fst (DT.tr_tally_dist s distance length))).

Definition pair_fbo_w (lb : Z) : Prop := forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core_w s -> lb <= DS.ds_lit_bufsize s -> fb_lz t -> 0 <= last <= 1 ->
  dst_rel (DL.flush_block_only s last) (RD.flush_block_only last t) pre_out pre_in
  /\ (DS.cs_avail_out (DS.ds_strm (DL.flush_block_only s last)) <> 0 -> em_inv_w (DL.flush_block_only s last)).

Definition pair_fb_w (lb : Z) : Prop := forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core_w s -> lb <= DS.ds_lit_bufsize s -> fb_lz t -> 0 <= last <= 1 ->
  dst_rel (fst (DB.flush_block s last)) (snd (RD.flush_block last t)) pre_out pre_in
  /\ option_map bs_of (snd (DB.flush_block s last)) = fst (RD.flush_block last t)
  /\ (DS.cs_avail_out (DS.ds_strm (fst (DB.flush_block s last))) <> 0 -> em_inv_w (fst (DB.flush_block s last))).

(** The two flushes' between-call form (any room left): [IRelCallC.br_flush_block_only_b] /
    [IRelCallC.pair_flush_block_b] over the level-free records. *)
Definition pair_fbo_b_w (lb : Z) : Prop := forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core_w s -> lb <= DS.ds_lit_bufsize s -> fb_lz t -> 0 <= last <= 1 ->
  em_core_b_w (DL.flush_block_only s last).

Definition pair_fb_b_w (lb : Z) : Prop := forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core_w s -> lb <= DS.ds_lit_bufsize s -> fb_lz t -> 0 <= last <= 1 ->
  em_core_b_w (fst (DB.flush_block s last)).

Record em_pairs_w (lb : Z) : Prop := mkEmPairsW {
  ep_lit : pair_lit_w lb;
  ep_dist : pair_dist_w lb;
  ep_fbo : pair_fbo_w lb;
  ep_fb : pair_fb_w lb;
  ep_fbo_b : pair_fbo_b_w lb;
  ep_fb_b : pair_fb_b_w lb }.

Lemma em_pairs_w_mono : forall lb lb', lb <= lb' -> em_pairs_w lb -> em_pairs_w lb'.
Proof.
  intros lb lb' Hl [A B C D E F]. constructor.
  - intros s t po pi c Hd He L. apply (A s t po pi c Hd He). lia.
  - intros s t po pi d n Hd He L. apply (B s t po pi d n Hd He). lia.
  - intros s t po pi z Hd He L. apply (C s t po pi z Hd He). lia.
  - intros s t po pi z Hd He L. apply (D s t po pi z Hd He). lia.
  - intros s t po pi z Hd He L. apply (E s t po pi z Hd He). lia.
  - intros s t po pi z Hd He L. apply (F s t po pi z Hd He). lia.
Qed.
