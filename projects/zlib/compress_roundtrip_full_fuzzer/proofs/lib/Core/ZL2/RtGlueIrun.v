(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtGlueIrun — facts about IH's session runner [irun] and about [expect] that G4 needs (          ,
                ).
    - [irun_app] / [irun_snoc]: a session split at any call.
    - [irun_counters]: IHC's per-call counters, summed over a session from inflateInit2.
    - [PROG]: "the next b + 1 calls with no new bytes include one that takes or gives a byte, or answers
      Z_STREAM_END" (IH3's conclusion as a predicate on a state), and how it steps down.
    - [expect_ikeep]: expect leaves deflate's and inflate's parts of the run alone. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.RtLoop
  Core.ZL2.RtGlueIface Core.ZL2.RtGlueDefl.
Import ListNotations.
Local Open Scope Z_scope.

Section Irun.
Variable zo : zops.

Lemma irun_app : forall ops1 ops2 s u,
  irun zo s u (ops1 ++ ops2) =
  let '(s1, u1, obs1, outs1) := irun zo s u ops1 in
  let '(s2, u2, obs2, outs2) := irun zo s1 u1 ops2 in (s2, u2, obs1 ++ obs2, outs1 ++ outs2).
Proof.
  induction ops1 as [|o ops1 IH]; intros ops2 s u.
  - cbn [app irun]. destruct (irun zo s u ops2) as [[[s2 u2] obs2] outs2]. reflexivity.
  - cbn [app irun].
    destruct (i_call zo s (u ++ io_extra o) (io_ao o) (io_fl o)) as [[[rc s1] used] outb].
    rewrite IH. destruct (irun zo s1 (skipn (Z.to_nat used) (u ++ io_extra o)) ops1) as [[[s2 u2] obs2] outs2].
    destruct (irun zo s2 u2 ops2) as [[[s3 u3] obs3] outs3]. rewrite app_assoc. reflexivity.
Qed.

Lemma irun_snoc : forall ops o s u s1 u1 obs1 outs1 rc s2 used outb,
  irun zo s u ops = (s1, u1, obs1, outs1) ->
  i_call zo s1 (u1 ++ io_extra o) (io_ao o) (io_fl o) = (rc, s2, used, outb) ->
  irun zo s u (ops ++ [o]) =
    (s2, skipn (Z.to_nat used) (u1 ++ io_extra o), obs1 ++ [(rc, used, rlen outb)], outs1 ++ outb).
Proof.
  intros ops o s u s1 u1 obs1 outs1 rc s2 used outb H1 H2. rewrite irun_app, H1. cbn [irun]. rewrite H2.
  rewrite app_nil_r. reflexivity.
Qed.

Lemma in_iflush : forall fl, In fl [RZ_NO_FLUSH; RZ_SYNC_FLUSH; RZ_BLOCK; RZ_TREES; RZ_FINISH] -> In fl [0; 2; 4; 5; 6].
Proof. intros fl H. cbn in H |- *. unfold RZ_NO_FLUSH, RZ_SYNC_FLUSH, RZ_BLOCK, RZ_TREES, RZ_FINISH in H. tauto. Qed.

Lemma bytes_app : forall a b, bytes a -> bytes b -> bytes (a ++ b).
Proof. intros a b Ha Hb. apply Forall_app. split; assumption. Qed.

Lemma bytes_skipn : forall n a, bytes a -> bytes (skipn n a).
Proof.
  intros n a H. unfold bytes in *. rewrite <- (firstn_skipn n a) in H. apply Forall_app in H. apply H.
Qed.

Lemma rlen_app : forall a b, rlen (a ++ b) = rlen a + rlen b.
Proof. intros a b. unfold rlen. rewrite length_app. lia. Qed.

Lemma rlen_skipn : forall n a, (0 <= n <= rlen a) -> rlen (skipn (Z.to_nat n) a) = rlen a - n.
Proof. intros n a H. unfold rlen in *. rewrite length_skipn. lia. Qed.

Lemma rlen_nonneg : forall a, 0 <= rlen a.
Proof. intros a. unfold rlen. lia. Qed.

(** A session from a reachable state, with byte input, stays reachable and byte-valued and leaves at most its input
    unread (IHC's bounds clause; r6: no premise on the codes). *)
Lemma irun_reach : forall f w iwb s0, IHC zo -> j1_window_ok f w -> rt_iwb_ok f w iwb ->
  i_init zo iwb = (RZ_OK, s0) ->
  forall ops s u s' u' obs outs,
  ireach zo s0 s -> bytes u -> Forall harness_iop ops -> irun zo s u ops = (s', u', obs, outs) ->
  ireach zo s0 s' /\ bytes u' /\ bytes outs /\ rlen u' <= rlen u + rlen (ifed ops).
Proof.
  intros f w iwb s0 [_ HC] Hw Hiwb Hi0.
  induction ops as [|o ops IH]; intros s u s' u' obs outs Hr Hu Hops Hrun.
  - cbn in Hrun. inversion Hrun; subst. unfold ifed; cbn [map concat].
    assert (E0 : rlen (@nil Z) = 0) by reflexivity. rewrite E0.
    split; [exact Hr|]. split; [exact Hu|]. split; [constructor|]. lia.
  - cbn [irun] in Hrun.
    destruct (i_call zo s (u ++ io_extra o) (io_ao o) (io_fl o)) as [[[rc s1] used] outb] eqn:Ec.
    destruct (irun zo s1 (skipn (Z.to_nat used) (u ++ io_extra o)) ops) as [[[s2 u2] obs2] outs2] eqn:Er.
    inversion Hrun; subst s' u' obs outs.
    inversion Hops as [|o' ops' Ho Hops']; subst.
    destruct Ho as (Hx & Hao & Hfl).
    assert (Hinb : bytes (u ++ io_extra o)) by (apply bytes_app; assumption).
    destruct (HC f w iwb s0 s (u ++ io_extra o) (io_ao o) (io_fl o) rc s1 used outb Hw Hiwb Hi0 Hr Hinb Hao
                (in_iflush _ Hfl) Ec) as (Hused & Hbo & Hlo & _).
    assert (Hr1 : ireach zo s0 s1) by (eapply IRs; [exact Hr | exact Hinb | exact Hao | apply in_iflush, Hfl | exact Ec]).
    destruct (IH s1 _ s2 u2 obs2 outs2 Hr1 (bytes_skipn _ _ Hinb) Hops' Er) as (Hr2 & Hu2 & Hbo2 & Hl2).
    rewrite rlen_skipn in Hl2 by exact Hused.
    unfold ifed in *. cbn [map concat]. rewrite !rlen_app in *.
    split; [exact Hr2|]. split; [exact Hu2|]. split; [apply bytes_app; assumption|]. lia.
Qed.

(** IHC summed: from any reachable state, with byte input; the counters are known modulo 2^64.  r6: on a session
    whose codes are all accepted ones (IH2 gives that for the harness's sessions). *)
Lemma irun_counters : forall f w iwb s0, IHC zo -> j1_window_ok f w -> rt_iwb_ok f w iwb ->
  i_init zo iwb = (RZ_OK, s0) ->
  forall ops s u A B s' u' obs outs,
  ireach zo s0 s -> bytes u -> i_tout zo s = A mod 2 ^ 64 -> i_tin zo s = B mod 2 ^ 64 ->
  Forall harness_iop ops -> irun zo s u ops = (s', u', obs, outs) ->
  Forall (fun c => c = RZ_OK \/ c = RZ_BUF_ERROR \/ c = RZ_STREAM_END) (map obs_code obs) ->
  ireach zo s0 s' /\ bytes u' /\ bytes outs
  /\ rlen u' <= rlen u + rlen (ifed ops)
  /\ i_tout zo s' = (A + rlen outs) mod 2 ^ 64
  /\ i_tin zo s' = (B + (rlen u + rlen (ifed ops) - rlen u')) mod 2 ^ 64.
Proof.
  intros f w iwb s0 [_ HC] Hw Hiwb Hi0.
  induction ops as [|o ops IH]; intros s u A B s' u' obs outs Hr Hu HA HB Hops Hrun Hok.
  - cbn in Hrun. inversion Hrun; subst. unfold ifed; cbn [map concat].
    assert (E0 : rlen (@nil Z) = 0) by reflexivity. rewrite E0.
    split; [exact Hr|]. split; [exact Hu|]. split; [constructor|]. split; [lia|].
    split; [rewrite HA; f_equal; lia | rewrite HB; f_equal; lia].
  - cbn [irun] in Hrun.
    destruct (i_call zo s (u ++ io_extra o) (io_ao o) (io_fl o)) as [[[rc s1] used] outb] eqn:Ec.
    destruct (irun zo s1 (skipn (Z.to_nat used) (u ++ io_extra o)) ops) as [[[s2 u2] obs2] outs2] eqn:Er.
    inversion Hrun; subst s' u' obs outs.
    cbn [map obs_code] in Hok. apply Forall_cons_iff in Hok. destruct Hok as [Hc0 Hok'].
    inversion Hops as [|o' ops' Ho Hops']; subst.
    destruct Ho as (Hx & Hao & Hfl).
    assert (Hinb : bytes (u ++ io_extra o)) by (apply bytes_app; assumption).
    destruct (HC f w iwb s0 s (u ++ io_extra o) (io_ao o) (io_fl o) rc s1 used outb Hw Hiwb Hi0 Hr Hinb Hao
                (in_iflush _ Hfl) Ec) as (Hused & Hbo & Hlo & Hcnt).
    destruct (Hcnt Hc0) as [Hti Hto].
    assert (Hr1 : ireach zo s0 s1) by (eapply IRs; [exact Hr | exact Hinb | exact Hao | apply in_iflush, Hfl | exact Ec]).
    assert (HA1 : i_tout zo s1 = (A + rlen outb) mod 2 ^ 64) by (rewrite Hto, HA, Z.add_mod_idemp_l; [reflexivity | lia]).
    assert (HB1 : i_tin zo s1 = (B + used) mod 2 ^ 64) by (rewrite Hti, HB, Z.add_mod_idemp_l; [reflexivity | lia]).
    destruct (IH s1 _ (A + rlen outb) (B + used) s2 u2 obs2 outs2 Hr1 (bytes_skipn _ _ Hinb) HA1 HB1 Hops' Er Hok')
      as (Hr2 & Hu2 & Hbo2 & Hl2 & Hto2 & Hti2).
    rewrite rlen_skipn in Hl2, Hti2 by exact Hused.
    unfold ifed in *. cbn [map concat]. rewrite !rlen_app in *.
    split; [exact Hr2|]. split; [exact Hu2|]. split; [apply bytes_app; assumption|].
    split; [lia|]. split; [rewrite Hto2; f_equal; lia|]. rewrite Hti2. f_equal. lia.
Qed.

(** IH3's conclusion at a state. *)
Definition PROG (s : IS zo) (u : list Z) (b : nat) : Prop :=
  forall more s' u' obs' outs', length more = S b -> Forall (fun o => io_extra o = [] /\ harness_iop o) more ->
    irun zo s u more = (s', u', obs', outs') -> existsb obs_moved obs' = true.

Lemma PROG_step : forall s u b ao fl rc s1 used outb,
  PROG s u (S b) -> harness_iop (mkIop [] ao fl) ->
  i_call zo s (u ++ []) ao fl = (rc, s1, used, outb) -> obs_moved (rc, used, rlen outb) = false ->
  PROG s1 (skipn (Z.to_nat used) (u ++ [])) b.
Proof.
  intros s u b ao fl rc s1 used outb HP Ho Hc Hm more s' u' obs' outs' Hl Hf Hr.
  specialize (HP (mkIop [] ao fl :: more)).
  cbn [irun io_extra io_ao io_fl] in HP. rewrite Hc, Hr in HP.
  specialize (HP s' u' ((rc, used, rlen outb) :: obs') (outb ++ outs')).
  cbn [length] in HP. rewrite Hl in HP.
  assert (Hm2 := HP eq_refl ltac:(constructor; [split; [reflexivity | exact Ho] | exact Hf]) eq_refl).
  cbn [existsb] in Hm2. rewrite Hm in Hm2. exact Hm2.
Qed.

Lemma irun_app_inv : forall ops1 ops2 s u s1 u1 obs1 outs1 s2 u2 obs outs,
  irun zo s u ops1 = (s1, u1, obs1, outs1) -> irun zo s u (ops1 ++ ops2) = (s2, u2, obs, outs) ->
  exists obs2 outs2, irun zo s1 u1 ops2 = (s2, u2, obs2, outs2) /\ obs = obs1 ++ obs2 /\ outs = outs1 ++ outs2.
Proof.
  intros ops1 ops2 s u s1 u1 obs1 outs1 s2 u2 obs outs H1 H2. rewrite irun_app, H1 in H2.
  destruct (irun zo s1 u1 ops2) as [[[s3 u3] obs3] outs3]. inversion H2; subst. exists obs3, outs3.
  split; [reflexivity | split; reflexivity].
Qed.

(** PROG stepped over one call given as a one-call session *)
Lemma PROG_step1 : forall s u b o s1 u1 ob outs1,
  PROG s u (S b) -> io_extra o = [] -> harness_iop o -> irun zo s u [o] = (s1, u1, [ob], outs1) ->
  obs_moved ob = false -> PROG s1 u1 b.
Proof.
  intros s u b o s1 u1 ob outs1 HP Hx Ho H1 Hm more s' u' obs' outs' Hl Hf Hr.
  specialize (HP (o :: more) s' u' ([ob] ++ obs') (outs1 ++ outs')).
  assert (E : irun zo s u (o :: more) = (s', u', [ob] ++ obs', outs1 ++ outs')).
  { change (o :: more) with ([o] ++ more). rewrite irun_app, H1, Hr. reflexivity. }
  assert (Hm2 := HP ltac:(cbn; rewrite Hl; reflexivity) ltac:(constructor; [split; assumption | exact Hf]) E).
  cbn [app existsb] in Hm2. rewrite Hm in Hm2. exact Hm2.
Qed.

Lemma PROG_zero1 : forall s u o s1 u1 ob outs1,
  PROG s u 0 -> io_extra o = [] -> harness_iop o -> irun zo s u [o] = (s1, u1, [ob], outs1) -> obs_moved ob = true.
Proof.
  intros s u o s1 u1 ob outs1 HP Hx Ho H1.
  assert (H := HP [o] s1 u1 [ob] outs1 eq_refl ltac:(constructor; [split; assumption | constructor]) H1).
  cbn [existsb] in H. rewrite Bool.orb_false_r in H. exact H.
Qed.

Lemma PROG_zero : forall s u ao fl rc s1 used outb,
  PROG s u 0 -> harness_iop (mkIop [] ao fl) ->
  i_call zo s (u ++ []) ao fl = (rc, s1, used, outb) -> obs_moved (rc, used, rlen outb) = true.
Proof.
  intros s u ao fl rc s1 used outb HP Ho Hc.
  specialize (HP [mkIop [] ao fl]). cbn [irun io_extra io_ao io_fl] in HP. rewrite Hc in HP.
  specialize (HP s1 (skipn (Z.to_nat used) (u ++ [])) [(rc, used, rlen outb)] (outb ++ [])).
  assert (H := HP eq_refl ltac:(constructor; [split; [reflexivity | exact Ho] | constructor]) eq_refl).
  cbn [existsb] in H. rewrite Bool.orb_false_r in H. exact H.
Qed.

End Irun.

(** expect leaves deflate's and inflate's parts alone *)
Section IKeep.
Variables (zo : zops) (fs : rt_fs).

Definition ikeep (r r' : rrun zo) : Prop :=
  r_ds zo r' = r_ds zo r /\ r_din zo r' = r_din zo r /\ r_is zo r' = r_is zo r /\ r_iin zo r' = r_iin zo r
  /\ r_ik zo r' = r_ik zo r /\ r_end zo r' = r_end zo r.

Lemma ikeep_refl : forall r, ikeep r r.
Proof. intros r. repeat split. Qed.

Lemma expect_file_ikeep : forall n r q, rpost (fun '(_, r') => ikeep r r') (expect_file zo fs n r q).
Proof.
  assert (G : forall n r0 r q, ikeep r0 r -> rpost (fun '(_, r') => ikeep r0 r') (expect_file zo fs n r q)).
  { induction n as [|n IH]; intros r0 r q K; cbn [expect_file]; [exact I|].
    destruct q as [|b q']; [exact K|].
    destruct (r_es zo r) as [exp off|off2 buf]; [exact K|].
    destruct buf as [|b0 buf'].
    - destruct (fs_read fs (r_k zo r) off2 (Z.min (rlen (b :: q')) RT_PIECE_MAX)) as [bs|].
      + dif; [exact I|]. apply IH. exact K.
      + exact K.
    - dif; [apply IH; exact K | exact I]. }
  intros n r q. apply G. apply ikeep_refl.
Qed.

Lemma expect_ikeep : forall n r q, rpost (fun '(_, r') => ikeep r r') (expect zo fs n r q).
Proof.
  intros n r q. unfold expect. destruct (r_es zo r) as [exp off|off2 buf].
  - dif; [exact I|]. dif; [exact (ikeep_refl r) | exact I].
  - apply expect_file_ikeep.
Qed.

End IKeep.
