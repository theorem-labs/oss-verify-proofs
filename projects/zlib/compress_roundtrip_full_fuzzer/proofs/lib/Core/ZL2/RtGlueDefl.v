(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtGlueDefl — G3: the harness's deflate loop is DH's [dstep_only], with inflate fed in between
      (          ,           ).  Depends on RtLoop, RtGlueIface's [dstep_only] (DH, co-signed by mmap-port       )
      and RtGlueFuel.

    - [inflate_feed] never touches deflate's state or deflate's unread input ([inflate_feed_keep]).
    - [dloop_sim]: if [dstep_only] ends a step with (x, s', o), then the interleaved loop [dloop], from a run whose
      deflate state is s, ends too: either with the same exit and deflate state s', inflate having been fed all of o
      chunk by chunk (an inflate-side invariant [IINV] carried across each feed), or with a STOP from inflate's side.
      It never aborts.  The inflate side enters only through one hypothesis, [FEED]: a feed of the next chunk of the
      final stream [ENC] keeps [IINV], or stops (G4 discharges it from IH). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.RtLoop
  Core.ZL2.RtGlueIface Core.ZL2.RtGlueFuel.
Import ListNotations.
Local Open Scope Z_scope.

Definition rpost {A : Type} (P : A -> Prop) (m : rres A) : Prop :=
  match m with ROk a => P a | _ => True end.

Lemma rpost_bind : forall {A B} (Q : A -> Prop) (P : B -> Prop) (m : rres A) (k : A -> rres B),
  rpost Q m -> (forall a, Q a -> rpost P (k a)) -> rpost P (rbind m k).
Proof. intros A B Q P m k Hm Hk. destruct m as [a|x|]; cbn in *; auto. Qed.

Lemma rpost_true : forall {A} (m : rres A), rpost (fun _ => True) m.
Proof. intros A m. destruct m; exact I. Qed.

Ltac dif := match goal with |- context [if ?b then _ else _] => destruct b end.

Section Keep.
Variables (zo : zops) (pl : rt_plan) (fs : rt_fs).

Definition dkeep (D : DS zo) (X : list Z) (r : rrun zo) : Prop := r_ds zo r = D /\ r_din zo r = X.

Lemma expect_file_keep : forall n D X r q, dkeep D X r ->
  rpost (fun '(_, r') => dkeep D X r') (expect_file zo fs n r q).
Proof.
  induction n as [|n IH]; intros D X r q K; cbn [expect_file]; [exact I|].
  destruct q as [|b q']; [exact K|].
  destruct (r_es zo r) as [exp off|off2 buf]; [exact K|].
  destruct buf as [|b0 buf'].
  - destruct (fs_read fs (r_k zo r) off2 (Z.min (rlen (b :: q')) RT_PIECE_MAX)) as [bs|].
    + dif; [exact I|]. apply IH. exact K.
    + exact K.
  - dif; [apply IH; exact K | exact I].
Qed.

Lemma expect_keep : forall n D X r q, dkeep D X r -> rpost (fun '(_, r') => dkeep D X r') (expect zo fs n r q).
Proof.
  intros n D X r q K. unfold expect. destruct (r_es zo r) as [exp off|off2 buf].
  - dif; [exact I|]. dif; [exact K | exact I].
  - apply expect_file_keep; exact K.
Qed.

Lemma inflate_call_keep : forall n D X r, dkeep D X r ->
  rpost (fun '(_, _, r') => dkeep D X r') (inflate_call zo pl fs n r).
Proof.
  intros n D X r K. unfold inflate_call. cbv zeta.
  destruct (i_call zo (r_is zo r) (r_iin zo r) (st_out (istep pl (r_ik zo r))) (st_flush (istep pl (r_ik zo r))))
    as [[[ret is1] used] outb].
  eapply rpost_bind; [apply rpost_true | intros _ _].
  eapply rpost_bind; [apply expect_keep; exact K | intros [go r2] K2; exact K2].
Qed.

Lemma inflate_feed_keep : forall n D X r rest st last, dkeep D X r ->
  rpost (fun '(_, r') => dkeep D X r') (inflate_feed zo pl fs n r rest st last).
Proof.
  induction n as [|n IH]; intros D X r rest st last K; cbn [inflate_feed]; [exact I|].
  assert (K' : forall r1 rest1, dkeep D X r1 ->
             rpost (fun '(_, r') => dkeep D X r')
               (if is_nil (r_iin zo r1) && is_nil rest1 && (negb last || r_end zo r1) then ROk (true, r1)
                else if r_end zo r1 then RAb A14_feed_end
                else rbind (inflate_call zo pl fs n r1) (fun '(go, moved, r') =>
                       if negb go then ROk (false, r')
                       else let stall' := if moved then 0 else st + 1 in
                            if RT_STALL_MAX <? stall' then RAb A15_feed_stall
                            else inflate_feed zo pl fs n r' rest1 stall' last))).
  { intros r1 rest1 K1. dif; [exact K1|]. dif; [exact I|].
    eapply rpost_bind; [apply inflate_call_keep; exact K1|].
    intros [[go moved] r'] Kr'. dif; [exact Kr'|]. cbv zeta. dif; [exact I|]. apply IH; exact Kr'. }
  destruct (r_iin zo r) as [|i0 iin']; destruct rest as [|b rest']; cbv beta iota zeta; apply K'; exact K.
Qed.

End Keep.

Section DSim.
Variables (zo : zops) (pl : rt_plan) (fs : rt_fs).

(** The inflate side's invariant, given deflate's output so far.  It may not depend on deflate's state or deflate's
    unread input. *)
Variable IINV : rrun zo -> list Z -> Prop.
Hypothesis IINV_ds : forall r out d x, IINV r out -> IINV (set_ds_din zo r d x) out.

(** The final stream. *)
Variable ENC : list Z.

(** Whether a STOP can happen at all (False in whole-file mode, where nothing reads a file), and what the last feed
    leaves behind ([ENDP]: inflate has answered Z_STREAM_END). *)
Variable STOPOK : rrun zo -> Prop.
Variable ENDP : rrun zo -> Prop.

(** A feed of the next chunk of ENC keeps IINV, or stops; it never aborts, and some fuel is enough. *)
Hypothesis FEED : forall r out made last,
  IINV r out -> (exists rest, out ++ made ++ rest = ENC) -> (last = true -> out ++ made = ENC) ->
  exists n go r', inflate_feed zo pl fs n r made 0 last = ROk (go, r') /\ (go = true -> IINV r' (out ++ made))
    /\ (go = false -> STOPOK r') /\ (go = true -> last = true -> ENDP r').

Lemma feed_more : forall n m r made last go r', (n <= m)%nat ->
  inflate_feed zo pl fs n r made 0 last = ROk (go, r') -> inflate_feed zo pl fs m r made 0 last = ROk (go, r').
Proof.
  intros n m r made last go r' Hle H. destruct (inflate_feed_mono zo pl fs n m r made 0 last Hle) as [E|E];
    rewrite H in E; [discriminate | symmetry; exact E].
Qed.

Lemma dloop_more : forall n m r fl room st res, (n <= m)%nat ->
  dloop zo pl fs n r fl room st = ROk res -> dloop zo pl fs m r fl room st = ROk res.
Proof.
  intros n m r fl room st res Hle H. destruct (dloop_mono zo pl fs n m r fl room st Hle) as [E|E];
    rewrite H in E; [discriminate | symmetry; exact E].
Qed.

Theorem dloop_sim : forall n s din fl room stall x s' o,
  dstep_only zo n s din fl room stall = ROk (x, s', o) ->
  forall r out, r_ds zo r = s -> r_din zo r = din -> IINV r out ->
  (exists rest, out ++ o ++ rest = ENC) -> (x = DXEnd -> out ++ o = ENC) ->
  exists F x' r', dloop zo pl fs F r fl room stall = ROk (x', r')
    /\ ((x' = x /\ r_ds zo r' = s' /\ IINV r' (out ++ o) /\ (x = DXBreak -> r_din zo r' = [])
         /\ (x = DXEnd -> ENDP r'))
        \/ (x' = DXStop /\ STOPOK r')).
Proof using zo pl fs IINV IINV_ds ENC STOPOK ENDP FEED.
  induction n as [|n IH]; intros s din fl room stall x s' o Hd r out Es Edin Hi Hpre Hend;
    cbn [dstep_only] in Hd; [discriminate|].
  destruct (d_call zo s din room fl) as [[[ret s1] used] made] eqn:Ec.
  unfold chk in Hd.
  destruct ((ret =? RZ_OK) || (ret =? RZ_BUF_ERROR)
            || (ret =? (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK))) eqn:Ek; cbn [rbind] in Hd;
    [|discriminate].
  set (din1 := skipn (Z.to_nat used) din) in Hd.
  (* the run after this call, before the feed *)
  set (r1 := set_ds_din zo r s1 din1).
  assert (Hi1 : IINV r1 out) by (apply IINV_ds; exact Hi).
  assert (K1 : dkeep zo s1 din1 r1) by (split; reflexivity).
  destruct (ret =? RZ_STREAM_END) eqn:Ee.
  - (* Z_STREAM_END: the last call *)
    inversion Hd; subst x s' o.
    destruct (FEED r1 out made true Hi1 ltac:(destruct Hpre as [rest Hr]; exists rest; exact Hr)
                (fun _ => Hend eq_refl)) as [nf [go [r2 [Hf [Hgo [Hst Hep]]]]]].
    pose proof (inflate_feed_keep zo pl fs nf s1 din1 r1 made 0 true K1) as Kf. rewrite Hf in Kf.
    exists (S nf), (if go then DXEnd else DXStop), r2. split.
    + cbn [dloop]. rewrite Es, Edin, Ec. unfold chk. rewrite Ek. cbn [rbind].
      fold din1. fold r1. rewrite Ee. rewrite Hf. cbn [rbind]. destruct go; reflexivity.
    + destruct go.
      * left. split; [reflexivity|]. split; [apply Kf|]. split; [apply Hgo; reflexivity|].
        split; [discriminate|]. intros _. apply Hep; reflexivity.
      * right. split; [reflexivity | apply Hst; reflexivity].
  - set (full := rlen made =? room) in Hd.
    destruct (negb (fl =? RZ_FINISH) && is_nil din1 && negb full) eqn:Eb.
    + (* the break *)
      inversion Hd; subst x s' o.
      destruct (FEED r1 out made false Hi1 Hpre (fun H => ltac:(discriminate H))) as [nf [go [r2 [Hf [Hgo [Hst _]]]]]].
      pose proof (inflate_feed_keep zo pl fs nf s1 din1 r1 made 0 false K1) as Kf. rewrite Hf in Kf.
      exists (S nf), (if go then DXBreak else DXStop), r2. split.
      * cbn [dloop]. rewrite Es, Edin, Ec. unfold chk. rewrite Ek. cbn [rbind].
        fold din1. fold r1. rewrite Ee. rewrite Hf. cbn [rbind].
        destruct go; [|reflexivity]. cbn [negb]. destruct Kf as [Kf1 Kf2]. rewrite Kf2. fold full. rewrite Eb.
        reflexivity.
      * destruct go.
        -- left. split; [reflexivity|]. split; [apply Kf|]. split; [apply Hgo; reflexivity|].
           split; [|intros C; discriminate C].
           intros _. destruct Kf as [_ Kf2]. rewrite Kf2. subst din1.
           apply Bool.andb_true_iff in Eb as [Eb _]. apply Bool.andb_true_iff in Eb as [_ Eb].
           destruct (skipn (Z.to_nat used) din); [reflexivity | discriminate].
        -- right. split; [reflexivity | apply Hst; reflexivity].
    + (* another call *)
      set (moved := negb (rlen made =? 0) || negb (used =? 0)) in Hd.
      set (stall' := if moved then 0 else stall + 1) in Hd.
      destruct (RT_STALL_MAX <? stall') eqn:Es'; [discriminate|].
      destruct (dstep_only zo n s1 din1 fl room stall') as [[[x2 s2] more]| |] eqn:Er; cbn [rbind] in Hd;
        [|discriminate|discriminate].
      inversion Hd; subst x s' o.
      destruct (FEED r1 out made false Hi1
                  ltac:(destruct Hpre as [rest Hr]; exists (more ++ rest); rewrite <- Hr, <- !app_assoc; reflexivity)
                  (fun H => ltac:(discriminate H))) as [nf [go [r2 [Hf [Hgo [Hst _]]]]]].
      pose proof (inflate_feed_keep zo pl fs nf s1 din1 r1 made 0 false K1) as Kf. rewrite Hf in Kf.
      destruct go.
      * destruct Kf as [Kf1 Kf2].
        destruct (IH s1 din1 fl room stall' x2 s2 more Er r2 (out ++ made) Kf1 Kf2 (Hgo eq_refl)
                    ltac:(destruct Hpre as [rest Hr]; exists rest; rewrite <- Hr, <- !app_assoc; reflexivity)
                    ltac:(intros Hx; rewrite <- app_assoc; apply Hend; exact Hx))
          as [Fr [x' [r' [Hr Hres]]]].
        exists (S (Nat.max nf Fr)), x', r'. split.
        -- cbn [dloop]. rewrite Es, Edin, Ec. unfold chk. rewrite Ek. cbn [rbind].
           fold din1. fold r1. rewrite Ee.
           rewrite (feed_more nf (Nat.max nf Fr) r1 made false true r2 ltac:(lia) Hf). cbn [rbind negb].
           rewrite Kf2. fold full. rewrite Eb. fold moved. fold stall'. rewrite Es'.
           apply (dloop_more Fr); [lia | exact Hr].
        -- destruct Hres as [[Hx [Hs [Hi' [Hb He]]]]|Hstop]; [left | right; exact Hstop].
           split; [exact Hx|]. split; [exact Hs|]. split; [rewrite app_assoc; exact Hi'|]. split; [exact Hb | exact He].
      * exists (S nf), DXStop, r2. split; [|right; split; [reflexivity | apply Hst; reflexivity]].
        cbn [dloop]. rewrite Es, Edin, Ec. unfold chk. rewrite Ek. cbn [rbind].
        fold din1. fold r1. rewrite Ee. rewrite Hf. cbn [rbind]. reflexivity.
Qed.

End DSim.
