(* GzUW.UW_Br_qz (U-B2 row 16 path cone, learnings-courier, 2026-10-22): plain GzDA/Br_qz (origin 99cedb3c8c)
   with its imports moved to the U stage (the U path cone's files).  The rest unchanged. *)
(** * GzDA.Br_qz: gz's between-call invariant [QZ], for deflateParams' mode switches (the DP_DINV fix)

    deflateParams switches the compression function without resetting [prev_length] or [match_length].  So the
    kit's per-mode facts must be what zlib keeps across a switch (team lead 16:14Z: K1 and K2 in the kit,
    t1-uncompress; K3 here,               ; G, gz-deflate-arms):
    - K1: longest_match with any [prev_length] in 0..258 (the kit's [lm_ok] takes [0 <= ds_prev_length s] and
      [1 <= cur] in place of [1 <= ds_prev_length s] and [0 <= cur]);
    - K2: the kit's DX with [dx_fast]'s [prev_length = 2] loosened to [prev_length < MIN_MATCH], and without
      [dx_slow]'s [2 <= match_length];
    - K3: [QZ], what a switch needs of the state before it, kept by every deflate_core call
      ([deflate_core_QZ], proved in [GzDA.QZ_Core] by               ).  It is submission 20's ZLS / PRI / PQ
      (its Z/DeflateParamsDD), widened from stored <-> slow to all five modes:
      - [qz_st]: at level 0, prev_length and match_length below MIN_MATCH, and the hash-chain state [matches]
        records;
      - [qz_hr]: in huff / rle, prev_length and match_length below MIN_MATCH (deflate_fast's are in the kit's
        [dx_fast]);
      - [qz_sl]: in slow mode with no lookahead, prev_length and match_length below MIN_MATCH (its last step
        emitted a match, leaving 0 and 2, or ran short of lookahead, leaving 2 and 2);
      - [qz_pq]: a pending symbol or literal means strstart is past block_start (every mode);
      - [qz_pri]: a stream not yet deflated is fresh.
    - G: [dinvq := dinv /\ QZ] is the instance's invariant once K1-K3 land: [deflate_core_dinvq] (deflate keeps
      it, from K3), [dinvq_reset] and [dinvq_init] (proved), and deflateParams (DP_DINV, after K1-K3;
      gz-deflate-arms). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe
  DeflateOverlay RefDeflateRel RefDeflSafeI1 RefDeflSafeL1 RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_pat Br_reset.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_DA_PathBr.
(* K3's composition, used qualified only *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require QZ_Core.
(* PQ, PRI, QZ and dinvq live in Br_qzd (below the K3 arm lemmas and the composition) *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Export Br_qzd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** K3: every deflate() call keeps [QZ] (DA_PathBr's call shape) *)
Section Call.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HINV : dinv ds.
  Hypothesis HQZ : QZ ds.
  Hypothesis HZC : dcall_wf zc.
  Hypothesis HFL : 0 <= flush <= Z_BLOCK.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  Let d0 := set_strm ds (cstrm_of_call zc).

  (** K3, proved in [GzDA.QZ_Core] from the five arms. *)
  Theorem deflate_core_QZ : QZ (fst (deflate_core d0 flush)).
  Proof. exact (QZ_Core.core_QZ_call ds zc flush HINV HQZ HZC HFL HIL HAO). Qed.

  (** G: deflate keeps [dinvq] ([DA_PathBr.deflate_core_dinv] and K3) *)
  Theorem deflate_core_dinvq : dinvq (fst (deflate_core d0 flush)).
  Proof.
    split; [|exact deflate_core_QZ].
    pose proof (deflate_core_dinv ds zc flush) as H.
    repeat match type of H with
           | ?A -> _ => let A' := fresh "A" in
                        assert (A' : A) by first [exact HINV | exact HZC | exact HFL | exact HIL | exact HAO];
                        specialize (H A'); clear A'
           end.
    exact (proj1 H).
  Qed.
End Call.

(** G: deflateReset and deflateInit2_ give [QZ] (a fresh stream: PRI, no matches, the head cleared) *)
Lemma rst_QZ : forall s, dwf s -> QZ (rst s).
Proof.
  intros s D. pose proof (df_hl _ D) as Hhl.
  constructor.
  - intros _. rewrite rst_prev_length, rst_match_length. split; [unfold MIN_MATCH; lia|]. split; [unfold MIN_MATCH; lia|]. split.
    + intros _. apply CHAIN_heads0. intros h Hh. rewrite rst_hash_size in Hh. rewrite rst_head.
      exact (cleared_get _ _ h Hhl Hh).
    + intros C. rewrite rst_matches in C. discriminate C.
  - intros _. rewrite rst_prev_length, rst_match_length. unfold MIN_MATCH. lia.
  - intros _ _. rewrite rst_prev_length, rst_match_length. unfold MIN_MATCH. lia.
  - left. split; [apply rst_match_available | apply rst_sym_next].
  - intros _. unfold PRI.
    rewrite rst_lookahead, rst_strstart, rst_block_start, rst_sym_next, rst_match_available, rst_match_length.
    repeat split; reflexivity.
Qed.

Theorem dinvq_reset : forall ds, dinv ds -> dinvq (fst (deflateReset ds)).
Proof.
  intros ds HI. split; [exact (dinv_reset ds HI)|].
  destruct HI as (HDD & P & _). rewrite (dreset_eq4 ds (df_status _ (proj1 HDD)) P). exact (rst_QZ ds (proj1 HDD)).
Qed.

Lemma dinit_QZ : forall b0 bw bp bh bb g0 gw gp gh gb cs lv strategy,
  QZ (dFg b0 bw bp bh bb g0 gw gp gh gb cs 2 15 8 lv strategy 8).
Proof.
  intros. constructor.
  - intros _. split; [unfold dFg; cbn [ds_prev_length]; unfold MIN_MATCH; lia|].
    split; [unfold dFg; cbn [ds_match_length]; unfold MIN_MATCH; lia|]. split.
    + intros _. apply CHAIN_heads0. intros h Hh. apply dFg_head0. exact Hh.
    + intros C. discriminate C.
  - intros _. unfold dFg; cbn [ds_prev_length ds_match_length]; unfold MIN_MATCH; lia.
  - intros _ _. unfold dFg; cbn [ds_prev_length ds_match_length]; unfold MIN_MATCH; lia.
  - left. split; reflexivity.
  - intros _. unfold PRI. repeat split; reflexivity.
Qed.

Theorem dinvq_init : forall b0 bw bp bh bb g0 gw gp gh gb cs lv strategy,
  0 <= lv <= 9 -> 0 <= strategy <= 4 ->
  dinvq (dFg b0 bw bp bh bb g0 gw gp gh gb cs 2 15 8 lv strategy 8).
Proof. intros. split; [apply dinv_init; assumption | apply dinit_QZ]. Qed.
