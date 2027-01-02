(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtGlueReach — reachability of the deflate state through the harness's calls (          ,           ;
      for G6's STOP paths, where run_end(false) reads deflateEnd through DH_END over [dreach]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtGlueIface
  Core.ZL2.RtGlueDefl Core.ZL2.RtGlueIrun.
Import ListNotations.
Local Open Scope Z_scope.

Section Reach.
Variables (zo : zops) (pl : rt_plan) (fs : rt_fs) (s_init : DS zo).

Lemma dloop_dreach : forall n r fl room st,
  dreach zo s_init (r_ds zo r) -> bytes (r_din zo r) -> 1 <= room <= RT_PIECE_MAX -> In fl [0; 1; 2; 3; 4; 5] ->
  rpost (fun '(_, r') => dreach zo s_init (r_ds zo r') /\ bytes (r_din zo r')) (dloop zo pl fs n r fl room st).
Proof.
  induction n as [|n IH]; intros r fl room st Hr Hb Hroom Hfl; cbn [dloop]; [exact I|].
  destruct (d_call zo (r_ds zo r) (r_din zo r) room fl) as [[[ret s1] used] made] eqn:Ec.
  eapply rpost_bind; [apply rpost_true | intros _ _].
  set (din1 := skipn (Z.to_nat used) (r_din zo r)).
  set (r1 := set_ds_din zo r s1 din1).
  assert (K1 : dkeep zo s1 din1 r1) by (split; reflexivity).
  assert (Hr1 : dreach zo s_init s1) by (eapply DRs; [exact Hr | exact Hb | exact Hroom | exact Hfl | exact Ec]).
  assert (Hb1 : bytes din1) by (apply bytes_skipn; exact Hb).
  eapply rpost_bind; [exact (inflate_feed_keep zo pl fs n s1 din1 r1 made 0 (ret =? RZ_STREAM_END) K1)|].
  intros [go r2] [K2a K2b].
  assert (Hok : dreach zo s_init (r_ds zo r2) /\ bytes (r_din zo r2)) by (rewrite K2a, K2b; split; assumption).
  destruct (negb go); [exact Hok|].
  destruct (ret =? RZ_STREAM_END); [exact Hok|].
  destruct (negb (fl =? RZ_FINISH) && is_nil (r_din zo r2) && negb (rlen made =? room)); [exact Hok|].
  cbv zeta. destruct (RT_STALL_MAX <? _); [exact I|].
  apply IH; [exact (proj1 Hok) | exact (proj2 Hok) | exact Hroom | exact Hfl].
Qed.

Lemma dstep_only_dreach : forall n s din fl room st x s' o,
  dreach zo s_init s -> bytes din -> 1 <= room <= RT_PIECE_MAX -> In fl [0; 1; 2; 3; 4; 5] ->
  dstep_only zo n s din fl room st = ROk (x, s', o) -> dreach zo s_init s'.
Proof.
  induction n as [|n IH]; intros s din fl room st x s' o Hr Hb Hroom Hfl H; cbn [dstep_only] in H; [discriminate|].
  destruct (d_call zo s din room fl) as [[[ret s1] used] made] eqn:Ec.
  assert (Hr1 : dreach zo s_init s1) by (eapply DRs; [exact Hr | exact Hb | exact Hroom | exact Hfl | exact Ec]).
  destruct (chk ret RZ_OK RZ_BUF_ERROR (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK) A19_d_code);
    cbn [rbind] in H; try discriminate.
  destruct (ret =? RZ_STREAM_END); [inversion H; subst; exact Hr1|].
  destruct (negb (fl =? RZ_FINISH) && is_nil (skipn (Z.to_nat used) din) && negb (rlen made =? room));
    [inversion H; subst; exact Hr1|].
  cbv zeta in H. destruct (RT_STALL_MAX <? _); [discriminate|].
  destruct (dstep_only zo n s1 (skipn (Z.to_nat used) din) fl room _) as [[[x2 s2] more]| |] eqn:Er;
    cbn [rbind] in H; try discriminate.
  inversion H; subst. exact (IH _ _ _ _ _ _ _ _ Hr1 (bytes_skipn _ _ Hb) Hroom Hfl Er).
Qed.

End Reach.
