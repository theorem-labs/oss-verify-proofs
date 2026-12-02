(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  ZReproL0E Q6RawShims.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Lemma zr_raw_tail : forall c q,
  zr_cflush_ok c ->
  h_wrap (s_hdr (q_st q)) = 0 ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  h_last (s_hdr (q_st q)) <> 0 ->
  exists q',
    inf_loop 2 c q = Some (InfLeave q')
    /\ q_ret q' = Z_STREAM_END
    /\ ob_slice (q_ob q') 0 (o_put (q_ob q'))
       = ob_slice (q_ob q) 0 (o_put (q_ob q))
    /\ h_mode (s_hdr (q_st q')) = M_DONE
    /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q)).
Proof.
  intros c q Hfl Hwrap Hmode Hlast.
  cbn [inf_loop].
  unfold inf_step, q_mode. rewrite Hmode.
  unfold inf_TYPE.
  rewrite (zr_eqb_nB c Hfl), (zr_eqb_nT c Hfl). cbn [orb].
  unfold inf_TYPEDO.
  rewrite (proj2 (Z.eqb_neq _ _) Hlast). cbn [negb].
  cbn [inf_loop].
  set (q1 := qmode (qset_br q (br_bytebits (q_br q))) M_CHECK).
  assert (Hm1 : h_mode (s_hdr (q_st q1)) = M_CHECK) by reflexivity.
  assert (Hw1 : h_wrap (s_hdr (q_st q1)) = 0)
    by (unfold q1; cbn [q_st qmode qset_st qset_br set_mode s_hdr]; exact Hwrap).
  unfold inf_step, q_mode. rewrite Hm1.
  rewrite (zr_raw_check q1 Hw1).
  rewrite (zr_raw_length (qmode q1 M_LENGTH)
             ltac:(unfold qmode; cbn [q_st qset_st set_mode s_hdr]; exact Hw1)).
  unfold inf_DONE.
  eexists. split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; reflexivity.
Qed.

Print Assumptions zr_raw_tail.
