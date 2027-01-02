(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * RtParamsInv — J2-M3: deflateParams keeps the lz walk's invariant [DsInv] (g-residue,           , DRAFT)

    A level change inside one compression function (1-3 fast, 4-9 slow) runs no flush: the open block goes on
    under the new level's four numbers.  [DsInv] (SwInv) reads the configuration only through its geometry (window,
    hash and buffer sizes, [max_dist]), which deflateParams keeps ([DeflateParams.dg_frame]); so [DsInv] holds again
    at the new configuration.  This is M3a's mid-block case, at any session invariant built on [DsInv]. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold Core.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwLm Core.SwInv.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** The window, chain and candidate invariants at a configuration with the same geometry (by conversion: [dg_set_level]
    and [dg_set_strategy] copy every geometry field). *)
Lemma wininv_set_level : forall g lv slid l st, WinInv g slid l st -> WinInv (dg_set_level lv g) slid l st.
Proof. intros g lv slid l st H. destruct H. constructor; assumption. Qed.

Lemma wininv_set_strategy : forall g sg slid l st, WinInv g slid l st -> WinInv (dg_set_strategy sg g) slid l st.
Proof. intros g sg slid l st H. destruct H. constructor; assumption. Qed.

Lemma chaincl_set_level : forall g lv Ins l, ChainCl g Ins l -> ChainCl (dg_set_level lv g) Ins l.
Proof.
  intros g lv Ins l H. destruct H as [ci hi i0 sy]. destruct ci.
  constructor; [constructor| | |]; assumption.
Qed.

Lemma chaincl_set_strategy : forall g sg Ins l, ChainCl g Ins l -> ChainCl (dg_set_strategy sg g) Ins l.
Proof.
  intros g sg Ins l H. destruct H as [ci hi i0 sy]. destruct ci.
  constructor; [constructor| | |]; assumption.
Qed.

Lemma dsinv_set_level : forall g wrap slid Ins toks s lv,
  DsInv g wrap slid Ins toks s ->
  DsInv (dg_set_level lv g) wrap slid Ins toks (setD_cfg (dg_set_level lv g) s).
Proof.
  intros g wrap slid Ins toks s lv H. destruct H.
  constructor; cbn [d_cfg d_wrap d_ts d_ls d_strm setD_cfg]; try assumption; try reflexivity.
  - apply wininv_set_level. assumption.
  - apply chaincl_set_level. assumption.
Qed.

Lemma dsinv_set_strategy : forall g wrap slid Ins toks s sg,
  DsInv g wrap slid Ins toks s ->
  DsInv (dg_set_strategy sg g) wrap slid Ins toks (setD_cfg (dg_set_strategy sg g) s).
Proof.
  intros g wrap slid Ins toks s sg H. destruct H.
  constructor; cbn [d_cfg d_wrap d_ts d_ls d_strm setD_cfg]; try assumption; try reflexivity.
  - apply wininv_set_strategy. assumption.
  - apply chaincl_set_strategy. assumption.
Qed.

(** deflateParams' outcomes, as M3a splits them: nothing changes (bad arguments); the Z_BLOCK flush's own state
    (its error, or Z_BUF_ERROR with input left or a block open); or the parameter change, at once (no flush needed)
    or after a flush that left no input and no open block. *)
Lemma deflate_params_cases : forall lv0 sg s c s',
  deflate_params lv0 sg s = DfRet c s' ->
  let lv := if Z.eqb lv0 (-1) then 6 else lv0 in
  (s' = s /\ c = Z_STREAM_ERROR)
  \/ (exists err, deflate Z_BLOCK s = DfRet err s' /\ (c = err \/ c = Z_BUF_ERROR))
  \/ (c = Z_OK /\ 0 <= lv <= 9 /\ 0 <= sg <= Z_FIXED
      /\ (s' = params_set lv sg s
          \/ exists err s1, deflate Z_BLOCK s = DfRet err s1 /\ err <> Z_STREAM_ERROR /\ zs_in (d_strm s1) = []
                            /\ ls_strstart (d_ls s1) - ls_blockstart (d_ls s1) + ls_lookahead (d_ls s1) = 0
                            /\ s' = params_set lv sg s1)).
Proof.
  intros lv0 sg s c s' H. cbv zeta. unfold deflate_params in H. cbv zeta in H.
  set (lv := if Z.eqb lv0 (-1) then 6 else lv0) in *.
  destruct ((Z.ltb lv 0) || (Z.ltb 9 lv) || (Z.ltb sg 0) || (Z.ltb Z_FIXED sg)) eqn:Er.
  { injection H as <- <-. left. split; reflexivity. }
  assert (Rg : 0 <= lv <= 9 /\ 0 <= sg <= Z_FIXED).
  { repeat rewrite Bool.orb_false_iff in Er. destruct Er as [[[E1 E2] E3] E4].
    apply Z.ltb_ge in E1, E2, E3, E4. lia. }
  destruct (_ && _).
  - destruct (deflate Z_BLOCK s) as [err s1|] eqn:Ed; [|discriminate H].
    destruct (Z.eqb err Z_STREAM_ERROR) eqn:Ee.
    { injection H as <- <-. right. left. exists err. split; [reflexivity| left; reflexivity]. }
    destruct (negb (Z.eqb (zlen (zs_in (d_strm s1))) 0)
              || negb (Z.eqb (ls_strstart (d_ls s1) - ls_blockstart (d_ls s1) + ls_lookahead (d_ls s1)) 0)) eqn:Eb.
    { injection H as <- <-. right. left. exists err. split; [reflexivity| right; reflexivity]. }
    injection H as <- <-. right. right. split; [reflexivity|]. split; [exact (proj1 Rg)|]. split; [exact (proj2 Rg)|]. right.
    rewrite Bool.orb_false_iff in Eb. destruct Eb as [E1 E2]. apply negb_false_iff, Z.eqb_eq in E1, E2.
    exists err, s1. split; [reflexivity|]. split; [apply Z.eqb_neq; exact Ee|]. split.
    + destruct (zs_in (d_strm s1)); [reflexivity| unfold zlen in E1; cbn [length] in E1; lia].
    + split; [exact E2| reflexivity].
  - injection H as <- <-. right. right. split; [reflexivity|]. split; [exact (proj1 Rg)|]. split; [exact (proj2 Rg)|]. left. reflexivity.
Qed.

(** M3a's mid-block case: off level 0 (stored mode keeps no [DsInv]), [params_set] keeps [DsInv] at the new
    configuration. *)
Theorem dsinv_params_set : forall g wrap slid Ins toks s lv sg,
  DsInv g wrap slid Ins toks s -> dg_level g <> 0 ->
  DsInv (d_cfg (params_set lv sg s)) wrap slid Ins toks (params_set lv sg s).
Proof.
  intros g wrap slid Ins toks s lv sg H Hl.
  pose proof (di_cfg _ _ _ _ _ _ H) as Hc.
  unfold params_set. rewrite Hc.
  replace (Z.eqb (dg_level g) 0) with false by (symmetry; apply Z.eqb_neq; exact Hl).
  cbn [andb negb].
  destruct (Z.eqb (dg_level g) lv); cbn [negb].
  - cbn [d_cfg setD_cfg]. rewrite ?Hc. apply dsinv_set_strategy. exact H.
  - cbn [d_cfg setD_cfg]. rewrite ?Hc. apply dsinv_set_strategy. apply dsinv_set_level. exact H.
Qed.
