(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzSeekM.
Local Open Scope Z_scope.

 
Lemma gz_ranges_pin_facts : forall g, gz_ranges g ->
  0 <= gz_have g < 2^32 /\ -2^63 <= gz_pos g < 2^63 /\ gz_posbound g.
Proof.
  intros g H. unfold gz_ranges in H.
  destruct H as (Hh & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hb).
  exact (conj Hh (conj Hp Hb)).
Qed.

Lemma seek_cur_pos0_pin : forall g, gz_ranges g ->
  SysState.s64 (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)) = gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)
  /\ - 2^32 < gz_pos g + (if gz_past g =? 0 then gz_skip g else 0) <= GZ_OFF_MAX.
Proof.
  intros g H. destruct (gz_ranges_pin_facts g H) as (Hh & Hp & (Hs & Hph) & Hsum).
  assert (HX : 0 <= (if gz_past g =? 0 then gz_skip g else 0) <= gz_skip g) by (destruct (gz_past g =? 0); lia).
  unfold GZ_OFF_MAX in *.
  split; [apply GzSeekM.s64_id; lia| lia].
Qed.

Local Ltac nope HT := destruct HT as [HT|[HT|(?d & HT)]]; discriminate.

Lemma gzseek64_plan_pin : forall g off wh pos, gz_ranges g -> -2^63 <= off < 2^63 ->
  (GzSeekM.gzseek64_plan g off wh = GzSeekM.SkTail pos \/ GzSeekM.gzseek64_plan g off wh = GzSeekM.SkBack pos
   \/ exists disp, GzSeekM.gzseek64_plan g off wh = GzSeekM.SkCopy disp pos) ->
  0 <= pos <= GZ_OFF_MAX.
Proof.
  intros g off wh pos H Ho HT.
  destruct (seek_cur_pos0_pin g H) as [E0 R0].
  unfold GzSeekM.gzseek64_plan in HT. cbv zeta in HT.
  destruct (negb ((gz_mode g =? GZ_READ) || (gz_mode g =? GZ_WRITE))); [nope HT|].
  destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? GzSeekM.Z_BUF_ERROR))); [nope HT|].
  destruct (negb ((wh =? SysState.SEEK_SET) || (wh =? SysState.SEEK_CUR))); [nope HT|].
  rewrite E0 in HT.
  set (P0 := if wh =? SysState.SEEK_SET then 0 else gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)) in HT.
  assert (HP0 : - 2^32 < P0 <= GZ_OFF_MAX)
    by (unfold P0; destruct (wh =? SysState.SEEK_SET); [unfold GZ_OFF_MAX; lia| exact R0]).
  unfold GZ_OFF_MAX in HP0.
  rewrite (GzSeekM.s64_id (- P0)) in HT by lia.
  destruct ((0 <? P0) && (GzSeekM.GZ_OFF_MAX - P0 <? off)) eqn:G1; [nope HT|].
  destruct (off <? - P0) eqn:G2; [nope HT|].
  assert (HPO : 0 <= P0 + off <= 2^63 - 1).
  { apply Z.ltb_ge in G2. apply andb_false_iff in G1. unfold GzSeekM.GZ_OFF_MAX in G1.
    destruct G1 as [G1|G1]; apply Z.ltb_ge in G1; lia. }
  rewrite (GzSeekM.s64_id (P0 + off)) in HT by lia.
  unfold GZ_OFF_MAX.
  destruct ((gz_pos g <? 0) && (GzSeekM.GZ_OFF_MAX + gz_pos g <? P0 + off)); [nope HT|].
  destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)).
  - destruct HT as [HT|[HT|(d & HT)]]; try discriminate. injection HT as _ E. lia.
  - destruct (P0 + off <? gz_pos g); [destruct (gz_mode g =? GZ_READ)|];
      destruct HT as [HT|[HT|(d & HT)]]; try discriminate; injection HT as E; lia.
Qed.

 
Lemma seek_back_tail_pin : forall g pos, 0 <= pos <= GZ_OFF_MAX ->
  GzSeekM.gz_seek_tail (gz_reset_m g) pos = GzSeekM.gz_seek_tail_z (gz_reset_m g) pos.
Proof.
  intros g pos Hp. destruct (GzSeekM.gz_reset_m_pos_have g) as [E1 E2]. unfold GZ_OFF_MAX in Hp.
  apply GzSeekM.gz_seek_tail_nowrap; rewrite ?E1, ?E2; unfold GzSeekM.GZ_OFF_MAX; lia.
Qed.
