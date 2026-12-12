(** * ZL2.D4dInitLoop —        D4d: a harness step from a START state that the loop invariant does not cover (the
      stream's first step, at deflateInit2's state) ends as D4dLoop's do.

    OWNER: g-residue (          ; mmap-port        ask, D4d's first step). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    Section [Init]: D4dLoop's [Loop] hypotheses for [Inv] / [Inv0], plus a start predicate [InvS] whose first call
    meets [CallFacts] with [Inv] at the state after it ([HCS]).  [init_ends]: the first call is taken by hand (its code
    passes; Z_STREAM_END ends the step; a break ends it; otherwise it filled the room, so it moved and the stall count
    is 0), and [loop_ends] finishes the step from the state after it.  The start takes the harness's piece condition
    (a non-finish step hands deflate at least one byte). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip plain_halts.ZL2.D4dStored ubsan_agrees.ZL2.D4dCall ubsan_agrees.ZL2.D4dCall2 plain_halts.ZL2.RtLoop ubsan_agrees.ZL2.D4dLoop.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Section Init.
Variable Inv Inv0 InvS : DSt -> Prop.
Variable fl R : Z.
Hypothesis HR : 1 <= R.
Hypothesis HRm : mbits fl < 8 * R.
Hypothesis Hfl : 0 <= fl <= 5.
Hypothesis HC : forall s extra c s1, Inv s -> Forall (fun b => 0 <= b < 256) extra ->
  (extra <> [] -> zs_in (d_strm s) = [] /\ Inv0 s) ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 -> CallFacts Inv fl R s extra c s1.
Hypothesis HCS : forall s extra c s1, InvS s -> Forall (fun b => 0 <= b < 256) extra -> zs_in (d_strm s) = [] ->
  (extra <> [] \/ fl = Z_FINISH) ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 -> CallFacts Inv fl R s extra c s1.

Theorem init_ends : forall s extra, InvS s -> Forall (fun b => 0 <= b < 256) extra -> zs_in (d_strm s) = [] ->
  (extra <> [] \/ fl = Z_FINISH) ->
  exists fuel x s' o, rt_dstep fuel s (zs_in (d_strm s) ++ extra) fl R 0 = ROk (x, s', o) /\ StepOut Inv fl s' x.
Proof using Inv Inv0 InvS fl R HR HRm Hfl HC HCS.
  intros s extra Is Hex Hin Hpc.
  set (din := zs_in (d_strm s) ++ extra) in *.
  set (t0 := next_call_rt s din R) in *.
  destruct (deflate_ret fl t0) as (c & s1 & Ed).
  destruct (HCS s extra c s1 Is Hex Hin Hpc Ed)
    as (I0 & G0 & St0 & F0 & La0 & Is1 & La1 & V1 & (k & Hk) & (m & Hm) & Ro & Ao & Fill & Fin).
  fold din in Hk. fold t0 in I0, G0, St0, F0, La0.
  destruct (call_rank fl t0 c s1 Hfl I0 G0 St0 F0 Ed) as (I1 & C1 & P1 & T1 & Hc).
  (* the call's numbers *)
  assert (Hused : zlen din - zlen (zs_in (d_strm s1)) = zlen k)
    by (rewrite Hk; unfold zlen; rewrite length_app; lia).
  assert (Hdin1 : skipn (Z.to_nat (zlen din - zlen (zs_in (d_strm s1)))) din = zs_in (d_strm s1)).
  { rewrite Hused, Hk. unfold zlen. rewrite Nat2Z.id. apply skipn_len_app. }
  assert (Hmade : skipn (length (zs_out (d_strm s))) (zs_out (d_strm s1)) = m)
    by (rewrite Hm; apply skipn_len_app).
  assert (Hmlen : rlen m = R - zs_availout (d_strm s1))
    by (unfold rlen; unfold zlen in Ro; rewrite Hm, length_app in Ro; lia).
  assert (Hchk : chk c RZ_OK RZ_BUF_ERROR (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK) A19_d_code = ROk tt)
    by (apply chk_ok; exact Hc).
  (* one call, unfolded *)
  assert (Hone : forall n, rt_dstep (S n) s din fl R 0 =
    (if c =? RZ_STREAM_END then ROk (DXEnd, s1, m)
     else if negb (fl =? RZ_FINISH) && is_nil (zs_in (d_strm s1)) && negb (rlen m =? R) then ROk (DXBreak, s1, m)
     else
       let moved := negb (rlen m =? 0) || negb (zlen din - zlen (zs_in (d_strm s1)) =? 0) in
       let stall' := if moved then 0 else 0 + 1 in
       if RT_STALL_MAX <? stall' then RAb A20_d_stall
       else rbind (rt_dstep n s1 (zs_in (d_strm s1)) fl R stall') (fun '(x, s2, more) => ROk (x, s2, m ++ more)))).
  { intros n. cbn [rt_dstep]. unfold rt_dcall. fold din. fold t0. rewrite Ed. cbv iota beta.
    rewrite Hchk. cbn [rbind]. rewrite Hdin1, Hmade. reflexivity. }
  destruct (Z.eqb_spec c Z_STREAM_END) as [EC|EC].
  { (* the stream ends *)
    exists 1%nat, DXEnd, s1, m. rewrite Hone. replace (c =? RZ_STREAM_END) with true
      by (symmetry; apply Z.eqb_eq; rewrite EC; reflexivity).
    split; [reflexivity|]. split; [exact Is1|]. split; [intros D; discriminate D|].
    split; [intros _ | intros D; discriminate D].
    destruct Hc as [H|[H|(_ & H)]]; [rewrite EC in H; discriminate H | rewrite EC in H; discriminate H | exact H]. }
  assert (EC' : (c =? RZ_STREAM_END) = false) by (apply Z.eqb_neq; exact EC).
  destruct (negb (fl =? RZ_FINISH) && is_nil (zs_in (d_strm s1)) && negb (rlen m =? R)) eqn:Bk.
  { (* the break: no input left, room left, not finish *)
    exists 1%nat, DXBreak, s1, m. rewrite Hone, EC'. rewrite ?Bk. cbv iota.
    apply andb_prop in Bk. destruct Bk as (Bk & B3). apply andb_prop in Bk. destruct Bk as (B1 & B2).
    apply negb_true_iff, Z.eqb_neq in B1, B3.
    split; [reflexivity|]. split; [exact Is1|].
    split; [intros _; split; [destruct (zs_in (d_strm s1)); [reflexivity | discriminate B2]|];
            split; [lia | exact B1] | ].
    split; [intros D; discriminate D | intros D; discriminate D]. }
  (* no exit: the room was filled, or at least 6 bytes were written (the stored-corner fix) *)
  assert (A0 : zs_availout (d_strm s1) = 0 \/ zs_availout (d_strm s1) + 6 <= R).
  { destruct (Z.eqb_spec fl Z_FINISH) as [EF|EF]; [exact (Fin EF EC)|].
    destruct (zs_in (d_strm s1)) as [|x r] eqn:Ein; [|exact (Fill EF ltac:(discriminate))].
    left. apply andb_false_iff in Bk. destruct Bk as [Bk|Bk].
    - apply andb_false_iff in Bk. destruct Bk as [Bk|Bk]; [|discriminate Bk].
      apply negb_false_iff, Z.eqb_eq in Bk. exfalso. exact (EF Bk).
    - apply negb_false_iff, Z.eqb_eq in Bk. lia. }
  assert (Hm1 : 1 <= rlen m) by (destruct A0 as [A0|A0]; lia).
  (* the rest of the step, from the state after the first call *)
  destruct (loop_ends Inv Inv0 fl R HR HRm Hfl HC _ _ _ s1 [] 0 Is1 (Forall_nil _)
              ltac:(intros N; exfalso; exact (N eq_refl)) ltac:(unfold RT_STALL_MAX; lia) eq_refl eq_refl eq_refl)
    as (n & x & s' & o & Er & Out).
  rewrite app_nil_r in Er.
  exists (S n), x, s', (m ++ o). rewrite Hone, EC'. rewrite ?Bk. cbv iota zeta.
  replace (negb (rlen m =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; lia).
  cbn [orb]. change (RT_STALL_MAX <? 0) with false. cbv iota.
  rewrite Er. cbn [rbind]. split; [reflexivity | exact Out].
Qed.

End Init.
