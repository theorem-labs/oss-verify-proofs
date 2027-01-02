(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Arr Bytes.

From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Startup_glue Z_kit Z_dview Z_dinit_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState ZProg DeflateLz Deflate RefDeflateInitLib RefDeflSafeI5b FillWinModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZGp_drep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wq := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).

Lemma zgk_sub_all : forall junk, sub junk 0 (length junk) = junk.
Proof. intros junk. unfold sub. cbn [skipn]. apply firstn_all. Qed.

Lemma zgk_u8_map_seq : forall (junk : list byte) (f : Z -> Z) off n s, 0 <= off -> off + Z.of_nat (s + n) <= Z.of_nat (length junk) ->
  (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = orc junk (off + i)) ->
  map (fun i => Z_to_bv 8 (f i)) (map Z.of_nat (seq s n)) = sub junk (Z.to_nat off + s) n.
Proof.
  intros junk f off n. induction n as [|n IH]; intros s H0 H Hf; [reflexivity|].
  cbn [seq map]. rewrite sub_S by lia. f_equal.
  - rewrite Hf by lia. unfold orc. replace (Z.to_nat (off + Z.of_nat s)) with (Z.to_nat off + s)%nat by lia.
    apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
  - replace (S (Z.to_nat off + s)) with (Z.to_nat off + S s)%nat by lia. apply IH; [exact H0| lia|]. intros i Hi. apply Hf. lia.
Qed.

Local Transparent zseq.
Lemma zgk_av8_orc : forall (junk : list byte) (a : arr) off n, 0 <= off -> 0 <= n -> off + n <= Z.of_nat (length junk) ->
  (forall i, 0 <= i < n -> arr_get a i = orc junk (off + i)) ->
  av8 a n = sub junk (Z.to_nat off) (Z.to_nat n).
Proof.
  intros junk a off n H0 Hn H Hf. unfold av8, zseq.
  rewrite (zgk_u8_map_seq junk (arr_get a) off (Z.to_nat n) 0) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  rewrite Nat.add_0_r. reflexivity.
Qed.

Section S.
Variable segs : list Segment.

Lemma rw_cells_recastG : forall (m : mem) A cs cs', rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells segs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

Lemma cb_sub : forall (m : mem) A (junk : list byte) (off n : nat), rw_cells segs m A [CB (length junk) junk] ->
  (off + n <= length junk)%nat -> rw_cells segs m (A + Z.of_nat off) [CB n (sub junk off n)].
Proof.
  intros m A junk off n H Hn.
  pose proof (rw_cells_split_CB segs m A [] (length junk) junk [] [off; n; (length junk - off - n)%nat] H ltac:(cbn [sum_nat]; lia)) as SP.
  cbn [app mk_CB_cells] in SP.
  change ([CB off (firstn off junk); CB n (firstn n (skipn off junk)); CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))])
    with ([CB off (firstn off junk)] ++ [CB n (firstn n (skipn off junk))] ++ [CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))]) in SP.
  apply (rw_cells_app segs) in SP. destruct SP as [_ SP]. apply (rw_cells_app segs) in SP. destruct SP as [SP _].
  cbn [cells_size csize] in SP. rewrite Nat.add_0_r in SP. exact SP.
Qed.

Lemma cb_subZ : forall (m : mem) A (junk : list byte) (off n : Z), rw_cells segs m A [CB (length junk) junk] ->
  0 <= off -> 0 <= n -> off + n <= Z.of_nat (length junk) ->
  rw_cells segs m (A + off) [CB (Z.to_nat n) (sub junk (Z.to_nat off) (Z.to_nat n))].
Proof.
  intros m A junk off n H H0 Hn HL. rewrite <- (Z2Nat.id off) at 1 by lia. apply cb_sub; [exact H| lia].
Qed.

Lemma recast_bytes : forall (m : mem) A (junk : list byte) n, rw_cells segs m A [CB (Z.to_nat n) junk] -> 0 <= n ->
  u8arr segs m A (av8 (blk_bytes (orc junk) n) n).
Proof.
  intros m A junk n H Hn. assert (LEN : length junk = Z.to_nat n) by exact (proj1 (proj1 (proj1 H))). apply u8arr_of_rw_cells in H.
  rewrite (zgk_av8_orc junk _ 0 n) by (try lia; intros i Hi; unfold blk_bytes; rewrite arr_get_init; unfold init_u8; rewrite wrap8_g by apply orc_range; reflexivity).
  change (Z.to_nat 0) with 0%nat. rewrite <- LEN, zgk_sub_all. exact H.
Qed.

Lemma recast_ush : forall (m : mem) A (junk : list byte) n, rw_cells segs m A [CB (Z.to_nat (2 * n)) junk] -> 0 <= n ->
  u16arr segs m A (av16 (blk_ush (orc junk) n) n).
Proof.
  intros m A junk n H Hn. assert (LEN : length junk = Z.to_nat (2 * n)) by exact (proj1 (proj1 (proj1 H))). apply u8arr_of_rw_cells in H.
  unfold u16arr.
  rewrite (av16_orc junk _ 0 n) by (try lia; intros i Hi; unfold blk_ush; rewrite arr_get_init, (init_u16_ole _ (orc_range junk)); reflexivity).
  change (Z.to_nat 0) with 0%nat. rewrite <- LEN, zgk_sub_all. exact H.
Qed.

Lemma zs_tail_recast : forall (m : mem) A pre (jrest : list byte), rw_cells segs m A (pre ++ [CB 24 jrest]) ->
  exists (dt : word) (p3 : list byte) (adl resv : word), rw_cells segs m A (pre ++ [C4 dt; CB 4 p3; C8 adl; C8 resv]).
Proof.
  intros m A pre jrest H.
  assert (LEN : length jrest = 24%nat).
  { destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [_ [W _]]. exact W. }
  destruct (P.Zh_kit.le4_of_bytes (firstn 4 jrest)) as (zd & _ & Ed); [rewrite length_firstn; lia|].
  destruct (P.Zh_kit.le8_of_bytes (firstn 8 (skipn 8 jrest))) as (za & _ & Ea); [rewrite length_firstn, length_skipn; lia|].
  destruct (P.Zh_kit.le8_of_bytes (skipn 16 jrest)) as (zr & _ & Er); [rewrite length_skipn; lia|].
  exists (wq zd), (firstn 4 (skipn 4 jrest)), (wq za), (wq zr).
  eapply rw_cells_recastG; [exact H| |].
  - destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [W1 _]. apply cells_wf_app. split; [exact W1|].
    cbn [cells_wf cell_wf]. repeat split. rewrite length_firstn, length_skipn. lia.
  - rewrite !cells_bytes_app. f_equal. cbn [cells_bytes cbytes]. rewrite Ed, Ea, Er, !app_nil_r.
    transitivity (firstn 4 jrest ++ skipn 4 jrest); [f_equal| apply firstn_skipn].
    transitivity (firstn 4 (skipn 4 jrest) ++ skipn 4 (skipn 4 jrest)); [f_equal| apply firstn_skipn].
    rewrite skipn_skipn. change (4 + 4)%nat with 8%nat.
    transitivity (firstn 8 (skipn 8 jrest) ++ skipn 8 (skipn 8 jrest)); [f_equal; rewrite skipn_skipn; reflexivity| apply firstn_skipn].
Qed.
End S.
